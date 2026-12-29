import VectorIndex.Reachability
import VectorIndex.Rounds
import VectorIndex.Version

/-!
# The build job: from a version to its built index (#4321)

#4321's claim, copied unchanged, and a model of the build job
(`graph/src/index/falkordb/vector/jobs.rs`) and of its publish
(`graph/src/graph/mvcc_graph.rs`'s `commit_vector_build`) that proves it (`buildPublishes`).

| here | there |
| --- | --- |
| `built` | main as the job makes it: `rounds::build` over the label's entities, then `reachability::connect` |
| `build` | the publish: main goes in the index, which is no longer `Building` |

The rounds are `Rounds.rounds` and the walk is `Reachability.walk`, so the claim holds whatever links
they choose.

What the model leaves out:
- **Writes during the build.** The job reads one version and publishes over a later one. The model
  builds and publishes at one version, so the published index has no graph but main. The graphs of the
  writes committed meanwhile stay above it: `Write.build_keeps_writes`.
- **When a build runs.** The job publishes only into the generation it was started for, while that is
  still `Building`. The model's `build` says what a publish makes, on any version. Tested by
  a_vector_build_nobody_wants_publishes_nothing.
- **Runs that fail**, and the job's next run: tested by
  a_vector_build_that_panics_runs_again_up_to_three_times.
- The threads: `Rounds.gather_order`, and tested by
  a_vector_index_builds_in_one_publish_the_same_on_any_number_of_threads.
-/

namespace VectorIndex4030

/-- #4321, for L5 (and L1 from the build on): the build's publish ends the build, keeps
    the options and every entity, and holds. -/
def BuildPublishes (M : Model) : Prop :=
  ∀ v, M.building (M.build v) = false ∧ M.options (M.build v) = M.options v ∧
    M.ids (M.build v) = M.ids v ∧ M.prop (M.build v) = M.prop v ∧
    ∀ o, M.options v = some o → Holds M o (M.build v)

end VectorIndex4030

namespace VectorIndex.Build

open VectorIndex4030 VectorIndex.SearchGraph VectorIndex.Version

/-- What the rounds and the walk pick, which the claim holds for any of. -/
structure Choices where
  links : Stored → EntityId → List EntityId
  edits : Stored → List Insert.Edit
  walk : Reachability.Choice

/-- A graph with no tombstone, stored: the links of its records. -/
def store (g : Graph) : Stored :=
  { records := fun x => if g.entry x = some .record then some (g.links x) else none
    tombstones := fun _ => false
    entryPoint := g.entryPoint }

theorem store_entry {g : Graph} (ht : ∀ x, g.entry x ≠ some .tombstone) (x : EntityId) :
    (store g).toGraph.entry x = g.entry x := by
  have := ht x
  cases h : g.entry x with
  | none => simp [store, Stored.toGraph, Stored.entry, h]
  | some e => cases e <;> simp_all [store, Stored.toGraph, Stored.entry]

theorem store_reach {g : Graph} (ht : ∀ x, g.entry x ≠ some .tombstone) {x z : EntityId}
    (h : Reach g x z) : g.entry x = some .record → Reach (store g).toGraph x z := by
  induction h with
  | refl x => exact fun _ => .refl x
  | step x y z hy hrecord _ ih =>
    intro hx
    refine .step x y z ?_ (by rw [store_entry ht]; exact hrecord) (ih hrecord)
    simpa [store, Stored.toGraph, hx] using hy

theorem store_connected {g : Graph} (h : Connected g) : Connected (store g).toGraph := by
  refine ⟨fun x => by rw [store_entry h.1]; exact h.1 x, fun x hx => ?_⟩
  rw [store_entry h.1] at hx
  obtain ⟨e, he, hrecord, hreach⟩ := h.2 x hx
  exact ⟨e, he, by rw [store_entry h.1]; exact hrecord, store_reach h.1 hreach hrecord⟩

/-- Whether entity `x` has a vector of the index's dimension: `retain_valid_vectors`. -/
def hasVector (v : Version) (o : Options) (x : EntityId) : Bool := (valid o (v.prop x)).isSome

/-- The ids the rounds put in, in their order: any that holds the same ids would do. -/
def order (v : Version) (o : Options) : List EntityId := v.ids.filter (hasVector v o)

-- RUST graph/src/index/falkordb/vector/jobs.rs `Attempt::run` [CONDITIONAL] Build.built: built_entry (exactly the label's entities with a valid vector are records), built_connected; the rounds and the walk are Rounds.lean's and Reachability.lean's, for any links they choose; that a build no longer wanted stops is tested by a_vector_build_nobody_wants_publishes_nothing
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::read` [CONDITIONAL] Build.order: built_entry; the ids are the label matrix's rows or the type tensor's edges, GraphBLAS's; tested by a_vector_index_builds_in_one_publish_the_same_on_any_number_of_threads
def afterRounds (c : Choices) (v : Version) (o : Options) : Graph :=
  (Rounds.rounds c.links c.edits Stored.empty
    ((Rounds.schedule 0 (order v o)).map Prod.snd)).toGraph

def walked (c : Choices) (v : Version) (o : Options) : Graph :=
  Reachability.walk [] (List.range (2 ^ 64)) c.walk (afterRounds c v o)

theorem afterRounds_entry (c : Choices) (v : Version) (o : Options) (x : EntityId) :
    (afterRounds c v o).entry x
      = if x ∈ v.ids ∧ hasVector v o x = true then some .record else none :=
  Rounds.build_entry c.links c.edits (hasVector v o) v.ids (order v o)
    (fun y => by simp [order]) x

theorem walked_spec (c : Choices) (v : Version) (o : Options) :
    (∀ x, (walked c v o).entry x = (afterRounds c v o).entry x) ∧ Connected (walked c v o) := by
  refine Reachability.walk_connects c.walk _ (fun x hx => ?_) (fun x => ?_)
  · rw [afterRounds_entry, ite_eq_right]
    exact fun h => Nat.not_lt.2 hx (v.fits x h.1)
  · rw [afterRounds_entry]
    split <;> simp

theorem built_entry (c : Choices) (v : Version) (o : Options) (x : EntityId) :
    (store (walked c v o)).toGraph.entry x
      = if x ∈ v.ids ∧ hasVector v o x = true then some .record else none := by
  rw [store_entry (walked_spec c v o).2.1, (walked_spec c v o).1, afterRounds_entry]

def built (c : Choices) (v : Version) (o : Options) : Listed :=
  { graph := store (walked c v o)
    ids := (List.range (2 ^ 64)).filter fun x => decide (x ∈ order v o)
    once := List.nodup_range.filter _
    complete := fun x => by
      rw [built_entry]
      simp only [order, List.mem_filter, List.mem_range, decide_eq_true_eq]
      by_cases h : x ∈ v.ids ∧ hasVector v o x = true
      · simp [h, v.fits x h.1]
      · simp [h] }

-- RUST graph/src/graph/mvcc_graph.rs `MvccGraph::commit_vector_build` [CONDITIONAL] Build.build: buildPublishes; one new version of the published one, which changes no data; the index's other graphs, of the writes committed during the build, stay above main (Write.build_keeps_writes); that it refuses another generation is tested by a_vector_build_nobody_wants_publishes_nothing
-- RUST graph/src/index/falkordb/versioned.rs `IndexEntry::finish_build` [CONDITIONAL] buildPublishes (`building`); the count it raises is not modelled, tested by a_writer_from_before_a_vector_build_ended_keeps_the_built_index
def build (c : Choices) (v : Version) : Version :=
  { v with index := v.index.map fun i =>
      { i with building := false, main := built c v i.given.resolve, newer := [] } }

/-- #4321's claim, whatever the rounds and the walk pick and the later Tasks' operations are. -/
theorem buildPublishes (l : Later) (c : Choices) :
    BuildPublishes (model { l with build := build c }) := by
  intro v
  cases hi : v.index with
  | none => simp [model, build, hi]
  | some i =>
    refine ⟨by simp [model, build, hi], by simp [model, build, hi], rfl, rfl, fun o ho => ?_⟩
    have ho : i.given.resolve = o := by simpa [model, hi] using ho
    subst ho
    refine ⟨fun x => ?_, (built c v i.given.resolve).graph.toGraph, ?_, ?_⟩
    · have hentry := built_entry c v i.given.resolve x
      simp only [model, build, hi, stack, Index.searched, Option.map_some, List.filter_nil,
        List.nil_append, List.map_cons, List.map_nil, Live, newest, built, Engine.expected,
        List.mem_filter, hentry, hasVector]
      by_cases h : x ∈ v.ids ∧ (valid i.given.resolve (v.prop x)).isSome = true <;> simp [h]
    · simp [model, build, hi, stack, Index.searched]
    · exact store_connected (walked_spec c v i.given.resolve).2

/-! ## Not covered

Each row names the test that checks it.
-/

-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::new` [NOT COVERED] a constructor
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::start` [NOT COVERED] runs the job on the pool; tested by a_vector_build_that_panics_runs_again_up_to_three_times
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::index_in` [NOT COVERED] a map lookup and IndexEntry::awaits_build, none once the builder stopped; tested by a_vector_build_nobody_wants_publishes_nothing
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::is_wanted` [NOT COVERED] index_in on the published version, false once the graph is gone; tested by a_vector_build_nobody_wants_publishes_nothing
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::publish` [NOT COVERED] commit_vector_build under the host's lock; tested by a_vector_build_nobody_wants_publishes_nothing
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::warn` [NOT COVERED] a warning in the server's log; tested by a_vector_build_that_panics_runs_again_up_to_three_times
-- RUST graph/src/index/falkordb/vector/jobs.rs `VectorBuildJob::failed` [NOT COVERED] starts the next run, up to MAX_ATTEMPTS, then marks the build failed; tested by a_vector_build_that_panics_runs_again_up_to_three_times
-- RUST graph/src/index/falkordb/vector/jobs.rs `<Attempt as Drop>::drop` [NOT COVERED] a run that ended with its index still waiting has failed; tested by a_vector_build_that_panics_runs_again_up_to_three_times
-- RUST graph/src/index/falkordb/versioned.rs `IndexEntry::awaits_build` [NOT COVERED] `Building`, and the generation is the job's; tested by a_vector_build_nobody_wants_publishes_nothing
-- RUST graph/src/index/falkordb/versioned.rs `Graph::vector_build_progress` [NOT COVERED] a map lookup, whose count and failure proofs/graph_queries' add_native_build takes as `NbIn.counted` and `NbIn.failed`; tested by a_building_vector_index_counts_in_its_labels_build
-- RUST graph/src/index/falkordb/online_build.rs `Builder::spawn_contained` [NOT COVERED] Builder::spawn, a panic ending only the task; tested by a_vector_build_that_panics_runs_again_up_to_three_times
-- RUST graph/src/index/falkordb/online_build.rs `in_contained_job` [NOT COVERED] a thread-local read; tested by a_vector_build_that_panics_runs_again_up_to_three_times and containment_ends_with_its_task; no test runs the module's panic hook, which reads it
-- RUST graph/src/index/falkordb/online_build.rs `end_containment` [NOT COVERED] a thread-local write; tested by a_vector_build_that_panics_runs_again_up_to_three_times
-- RUST graph/src/index/falkordb/online_build.rs `Builder::spawn` [NOT COVERED] runs a task on the pool: threads are outside the model; tested by a_vector_index_builds_in_one_publish_the_same_on_any_number_of_threads
-- RUST graph/src/index/falkordb/vector/version.rs `BuildProgress::set` [NOT COVERED] two atomic stores; tested by a_vector_index_builds_in_one_publish_the_same_on_any_number_of_threads
-- RUST graph/src/index/falkordb/vector/version.rs `BuildProgress::get` [NOT COVERED] two atomic loads, the count at most the total; tested by a_vector_index_builds_in_one_publish_the_same_on_any_number_of_threads
-- RUST graph/src/index/falkordb/vector/version.rs `VectorIndexVersion::main_write_options` [NOT COVERED] the options as WriteOptions, a 0 being the default; tested by options_are_the_given_ones_or_the_defaults
-- RUST graph/src/graph/graph.rs `Graph::node_attrs` [NOT COVERED] a field read
end VectorIndex.Build
