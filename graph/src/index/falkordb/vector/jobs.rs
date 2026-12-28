//! The background jobs of a vector index, on the index build pool ([`Builder`]).
//!
//! **The build.** A commit or a load that brings in a vector index under construction starts a
//! [`VectorBuildJob`] ([`Builder::enqueue`]). It reads one published version, builds main from it in
//! rounds that hold no lock ([`rounds::build`]), makes every record reachable
//! ([`reachability::connect`]), and publishes main once
//! ([`MvccGraph::commit_vector_build`]), which ends the build.
//!
//! **A build nobody wants** stops at its next round: the index was dropped, or dropped and created
//! again, the graph is gone, or the builder has stopped ([`VectorBuildJob::is_wanted`]).
//!
//! **A build that fails** publishes nothing. Whichever of its tasks panicked, what the rounds would
//! have run at their end is dropped, and the [`Attempt`] with it, while the index is still under
//! construction. The job then starts again from the published version, up to [`MAX_ATTEMPTS`] times
//! in all.
//!
//! [`Builder::enqueue`]: crate::index::falkordb::online_build::Builder::enqueue

use std::ops::ControlFlow;
use std::sync::{Arc, Weak, atomic::Ordering::Relaxed};

use roaring::RoaringTreemap;

use super::insert::GraphWriter;
use super::linker::WriteOptions;
use super::search_graph::VectorSearchGraph;
use super::version::{BuildProgress, VectorIndexVersion};
use super::{reachability, rounds};
use crate::entity_type::EntityType;
use crate::graph::attribute_store::AttributeStore;
use crate::graph::mvcc_graph::MvccGraph;
use crate::index::FAILED_STATUS;
use crate::index::falkordb::falkordb_index::{FalkorDbIndex, IndexKey};
use crate::index::falkordb::online_build::{self, Builder, Spawn};
use crate::index::falkordb::versioned::VersionedIndex;

/// How many times a job runs before it gives up.
pub const MAX_ATTEMPTS: u32 = 3;

/// The build of one generation of one vector index.
pub struct VectorBuildJob {
    builder: Arc<Builder>,
    /// Held weakly, so a deleted graph is freed while its index builds.
    graph: Weak<MvccGraph>,
    name: (EntityType, IndexKey),
    generation: u64,
    /// This run, from 1.
    attempt: u32,
}

/// What a build reads of the version it starts from. It holds no more of that version, so the rest
/// of it is freed while the build runs.
struct BuildRead {
    options: WriteOptions,
    /// The label's nodes, or the type's relationships.
    ids: RoaringTreemap,
    attributes: AttributeStore,
    progress: Arc<BuildProgress>,
}

impl VectorBuildJob {
    pub const fn new(
        builder: Arc<Builder>,
        graph: Weak<MvccGraph>,
        name: (EntityType, IndexKey),
        generation: u64,
    ) -> Self {
        Self {
            builder,
            graph,
            name,
            generation,
            attempt: 1,
        }
    }

    /// Runs the job on its builder's pool.
    pub fn start(self) {
        let builder = Arc::clone(&self.builder);
        let attempt = Attempt(Arc::new(self));
        builder.spawn_contained(move || attempt.run());
    }

    /// The job's index in `index`, if it still waits for this job's build and the builder runs.
    fn index_in<'a>(
        &self,
        index: &'a FalkorDbIndex,
    ) -> Option<&'a VectorIndexVersion> {
        let entry = VectorIndexVersion::entry(index, &self.name)?;
        let wanted = entry.awaits_build(self.generation) && !self.builder.stopped();
        wanted.then_some(&entry.index)
    }

    /// Whether the published version still waits for this build.
    fn is_wanted(&self) -> bool {
        let graph = self.graph.upgrade();
        graph.is_some_and(|mvcc| self.index_in(&mvcc.read().falkordb_index).is_some())
    }

    /// What the build needs of the published version, or `None` if the build is not wanted.
    fn read(&self) -> Option<BuildRead> {
        let version = self.graph.upgrade()?.read();
        let index = self.index_in(&version.falkordb_index)?;
        let (entity, (label, attribute)) = &self.name;
        let (ids, attributes) = match entity {
            EntityType::Node => (
                version
                    .get_label_matrix(label)
                    .map(|nodes| nodes.iter(0, u64::MAX).map(|(id, _)| id).collect()),
                version.node_attrs(),
            ),
            EntityType::Relationship => (
                version
                    .get_relationship_matrix(label)
                    .map(|edges| edges.iter_edges().map(|(_, _, id)| id).collect()),
                version.relationship_attrs(),
            ),
        };
        // An attribute the graph has never seen has no vectors: with no ids, main is empty.
        let (ids, attribute_id) = version
            .get_global_attribute_id(attribute)
            .and_then(|id| Some((ids?, id as u16)))
            .unwrap_or_default();
        Some(BuildRead {
            options: index.main_write_options(attribute_id),
            ids,
            attributes: attributes.clone(),
            progress: Arc::clone(&index.progress),
        })
    }

    /// Publishes `main` through the host, unless the build is no longer wanted.
    fn publish(
        &self,
        main: &Arc<VectorSearchGraph>,
    ) {
        let Some(mvcc) = self.graph.upgrade() else {
            return;
        };
        online_build::end_containment();
        // Held until the host's lock is released, so the version `main` replaces is freed after it.
        let mut replaced = None;
        self.builder.host.publish(&mut || {
            if self.builder.stopped() {
                return;
            }
            replaced = Some(mvcc.read());
            let main = Arc::clone(main);
            if let Err(refused) = mvcc.commit_vector_build(&self.name, self.generation, main) {
                self.warn(&format!("not published ({refused})"));
            }
        });
        drop(replaced);
    }

    /// Reports `what` happened to this build.
    fn warn(
        &self,
        what: &str,
    ) {
        let (entity, (label, attribute)) = &self.name;
        let graph = self.graph.upgrade();
        let graph = graph.map_or_else(String::new, |mvcc| mvcc.read().name().to_owned());
        self.builder.host.warn(&format!(
            "vector index build of {entity:?} {label}.{attribute} in graph '{graph}': {what}"
        ));
    }

    /// Starts the job again after a run that failed, or gives up.
    fn failed(&self) {
        if self.attempt == MAX_ATTEMPTS {
            if let Some(mvcc) = self.graph.upgrade()
                && let Some(index) = self.index_in(&mvcc.read().falkordb_index)
            {
                index.progress.failed.store(true, Relaxed);
            }
            self.warn(&format!(
                "failed {MAX_ATTEMPTS} times and has stopped: the index's status is \
                 {FAILED_STATUS}. Drop it and create it again to start another build."
            ));
            return;
        }
        let failed = self.attempt;
        self.warn(&format!(
            "attempt {failed} of {MAX_ATTEMPTS} failed, starting again"
        ));
        Self {
            builder: Arc::clone(&self.builder),
            graph: Weak::clone(&self.graph),
            name: self.name.clone(),
            generation: self.generation,
            attempt: self.attempt + 1,
        }
        .start();
    }
}

/// One run of a job, until whatever holds it is dropped: the end of the rounds, or a panic on the
/// way there. A run that ends with its index still waiting for the build has failed.
struct Attempt(Arc<VectorBuildJob>);

impl Attempt {
    /// Reads the published version and starts the rounds, whose last task publishes main.
    fn run(self) {
        let job = Arc::clone(&self.0);
        let Some(read) = job.read() else {
            return;
        };
        // The run before this one may have counted.
        read.progress.set(0, u64::MAX);
        let builder = Arc::clone(&job.builder);
        let spawn: Spawn = Arc::new(move |task| builder.spawn_contained(task));
        let on_round = move |inserted, total| {
            read.progress.set(inserted as u64, total as u64);
            if job.is_wanted() {
                ControlFlow::Continue(())
            } else {
                ControlFlow::Break(())
            }
        };
        let vectors = read.attributes.clone();
        let done = move |mut main: GraphWriter| {
            reachability::connect(&mut main, &vectors, false);
            let mut main = main.into_graph();
            main.shrink_to_fit();
            self.0.publish(&Arc::new(main));
        };
        rounds::build(
            read.options,
            &read.ids,
            read.attributes,
            spawn,
            Box::new(on_round),
            Box::new(done),
        );
    }
}

impl Drop for Attempt {
    fn drop(&mut self) {
        if self.0.is_wanted() {
            self.0.failed();
        }
    }
}
