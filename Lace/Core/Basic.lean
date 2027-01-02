module

public import Lace.Core.System
public import Batteries.Lean.HashMap
public meta import Lace.Util.Tactics

@[expose] public section

namespace Lace

/-- A function that maps a full state to a view of the state. -/
class StateView (FullState View : Type) where
  view : FullState → View

/-- A state view with lawful equality and hashing on the view type. Lean can synthesize the
instance from its component instances.

To use the full state as its fingerprint, supply a
`StateView σ σ` with `view := id` when the equality and hashing instances are already available.

If another fingerprint instance takes precedence, use `StateFingerprint.mk` to assemble the
component instances explicitly. -/
class abbrev StateFingerprint (FullState View : Type)
  := BEq View, LawfulBEq View, Hashable View, LawfulHashable View, StateView FullState View

-- NOTE: Without setting these, Lean might get stuck when synthesizing
-- `BEq` or `Hashable` instances in scenarios that are completely irrelevant
-- to `StateFingerprint`
attribute [instance low] StateFingerprint.toBEq StateFingerprint.toLawfulBEq StateFingerprint.toHashable StateFingerprint.toLawfulHashable StateFingerprint.toStateView

instance StateFingerprint.ofHash (σ : Type) [Hashable σ] : StateFingerprint σ UInt64 where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view := hash

/-- The hash as a 63-bit natural number. On 64-bit platforms a `Nat` below 2⁶³ is a tagged scalar,
so storing it in a polymorphic container (the log, the seen set, a queue item) allocates nothing,
whereas a `UInt64` there is a separate heap object. Clearing the top bit keeps the value below 2⁶³,
above which `UInt64.toNat` allocates. It must be the top bit: some types have an unmixed hash (an enum
constructor's index, the value of a `Nat` or a `Fin`), whose information is in the low bits, so
shifting out the lowest bit would give distinct states the same fingerprint.
(On 32-bit platforms only values below 2³¹ are scalars.) -/
instance StateFingerprint.ofHashNat (σ : Type) [Hashable σ] : StateFingerprint σ Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := (hash s &&& 0x7fffffffffffffff).toNat

/-- How the search first reached a state, recorded against the state's fingerprint. Trace
recovery re-executes the system along these entries, so they hold positions in `sys.initStates`
and in `Expansion.succs` rather than fingerprints of post-states: the position does not depend on
fingerprints being injective. Replaying a step recovers both its label and its post-state. -/
inductive LogEntry (σₕ : Type) where
  /-- The state is `sys.initStates[idx]`. -/
  | init (idx : Nat)
  /-- The state is the `idx`-th successor of the state with fingerprint `parent`. -/
  | step (parent : σₕ) (idx : Nat)
deriving Repr, Inhabited

/-- What the search has found with one action label. -/
structure ActionStat where
  /-- The transitions with the label from the states that the search has expanded, one
  per post-state, whether the search had seen it or not. Summed over the labels, this is
  `BaseSearchContext.statesFound` minus the number of initial states. -/
  statesGenerated : Nat
  /-- The states that the search reached first by a transition with the label.
  Each state in the log but the initial ones counts under exactly one label,
  so the sum over the labels is the size of the log minus the number of initial states in it.

  A state reachable by several transitions counts under the label of the one that the order of
  exploration takes first, so the split among the labels differs between the sequential and the
  parallel search, and with the number of workers, though each state still counts once. The
  sequential search counts a state when it logs it; the parallel search counts it in the reduce phase,
  since a worker cannot tell whether another one has found the same state. -/
  distinctStates : Nat
deriving BEq, DecidableEq, Repr, Inhabited

/-- Count a transition with the label, and its post-state as distinct if `distinct?` is set. -/
@[inline]
def ActionStat.increment (distinct? : Bool) (stat : ActionStat) : ActionStat :=
  let ⟨sg, ds⟩ := stat
  if distinct? then ⟨sg.succ, ds.succ⟩ else ⟨sg.succ, ds⟩

/-- The statistics of a search. `SearchStats.Sound` says what is proved of them. -/
structure SearchStats (κ : Type) where
  /-- The depth that the search has got to. The initial states are at depth `0`. -/
  depth : Nat
  /-- The initial states and all post-states generated, before deduplication. -/
  statesFound : Nat
  /-- The states seen, one for each fingerprint. -/
  distinctStates : Nat
  /-- The states seen but not yet expanded. Those at the depth bound leave the queue once they are checked. -/
  queue : Nat
  /-- The statistics of each label. Labels without transitions can be missing. -/
  actionStats : List (κ × ActionStat)
deriving Inhabited, Repr

/-- A table from the labels of `κ` to values, that is, a total function `κ → α`, stored as a `T α`.
The sequential search keeps its statistics in a table of `ActionStat`s; the parallel search keeps
each of the two counts in a table of `Nat`s, since its workers and its merge count them apart. -/
class LabelTable (κ : Type u) (T : outParam (Type → Type)) where
  /-- The table that maps every label to `a`. -/
  replicate : α → T α
  /-- Apply `f` to the value of `label`. -/
  modify (label : κ) (f : α → α) : T α → T α
  /-- Combine two tables label by label. -/
  zipWith (f : α → β → γ) : T α → T β → T γ
  /-- The labels with their values. A table may leave out the labels that still have the value it
  was replicated from. -/
  toList : T α → List (κ × α)

/-- A table with entries for the labels whose values have been modified, and the value of the
others. -/
structure LabelHashMap (κ : Type u) [BEq κ] [Hashable κ] (α : Type) where
  -- CHECK Do we actually need this `default`?
  default : α
  map : Std.HashMap κ α

/-- The fallback for label types without another instance. -/
instance (priority := low) [BEq κ] [Hashable κ] : LabelTable κ (LabelHashMap κ) where
  replicate a := ⟨a, {}⟩
  -- Use `.alter` to ensure linear usage
  modify label f t := ⟨t.default, t.map.alter label fun a? => some (f (a?.getD t.default))⟩
  zipWith f t1 t2 :=
    let map := t1.map.fold (init := {}) fun map label a =>
      map.insert label (f a (t2.map.getD label t2.default))
    let map := t2.map.fold (init := map) fun map label b =>
      if t1.map.contains label then map else map.insert label (f t1.default b)
    ⟨f t1.default t2.default, map⟩
  toList t := t.map.toList

structure ParallelConfig where
  /-- Number of sub-tasks to split the worklist into. -/
  numSubTasks : Nat := 4
  /-- Threshold of worklist size to start parallel processing.
  If the worklist size is below this threshold, sequential processing
  is used. -/
  thresholdToParallel : Nat := 20
  -- /-- Number of states processed in a batch by each worker. -/
  -- batchSize : Nat := 512
deriving Inhabited, Repr

structure SearchOptions where
  /-- The greatest depth to look at. The initial states are at depth `0`, and the successors of a
  state are one deeper. A search does not go on from the states at depth `maxDepth`, and checks in
  them what `System.checkAtBound` says. `none` means no bound. -/
  maxDepth : Option Nat := none
deriving Repr, Inhabited

/-- Whether a search does not go on from the states at `depth`. -/
@[inline]
def SearchOptions.atBound (opts : SearchOptions) (depth : Nat) : Bool :=
  opts.maxDepth.any (· ≤ depth)

theorem SearchOptions.atBound_eq_false_iff {opts : SearchOptions} {depth : Nat} :
    opts.atBound depth = false ↔ ∀ bound, opts.maxDepth = some bound → depth < bound := by
  unfold atBound ; cases opts.maxDepth <;> simp

/-- What a search with the options `opts` sees of the state `s` at `depth`. -/
noncomputable abbrev System.visitAt [Enumerable ρ (κ × σ)] (sys : System σ κ ν ρ) (opts : SearchOptions) (depth : Nat)
    (s : σ) : Expansion κ σ ν (List (κ × σ)) :=
  sys.visit (opts.atBound depth) s

/-- Why a search ended. -/
inductive TerminationReason (σₕ ν : Type) where
  /-- Nothing is left to explore. Fingerprint collisions may have hidden some reachable states. -/
  | normal
  | foundViolation (fp : σₕ) (violation : ν)
  | reachedDepthBound (depth : Nat)
  | cancelled
deriving Inhabited, Hashable, BEq, Repr

/-- Why a search ends that has nothing left to do, if the last states it has checked are at `depth`. -/
def SearchOptions.endReason (opts : SearchOptions) (depth : Nat) : TerminationReason σₕ ν :=
  match opts.maxDepth with
  | some bound => if bound ≤ depth then .reachedDepthBound bound else .normal
  | none => .normal

/-- What the sequential search and the parallel search both keep track of. -/
structure BaseSearchContext (σₕ ν : Type) where
  /-- Have we finished the search? If so, why? -/
  finished           : Option (TerminationReason σₕ ν)
  /-- The depth of the current BFS frontier being processed -/
  currentFrontierDepth : Nat
  /-- Total number of post-states generated (before deduplication) -/
  statesFound : Nat

namespace BaseSearchContext

variable {σ κ σₕ ν ρ : Type}

@[inline]
def hasFinished (ctx : BaseSearchContext σₕ ν) : Bool := ctx.finished.isSome

/-- The depth up to which all states have been processed: the one before the frontier's, and `0` while
the frontier is at depth `0`. -/
@[inline]
def completedDepth (ctx : BaseSearchContext σₕ ν) : Nat := ctx.currentFrontierDepth - 1

/-- The context of a search before any state is processed: the `numInitialStates` initial states
are all it has found. -/
@[inline]
def initial (numInitialStates : Nat) : BaseSearchContext σₕ ν :=
  { finished := none,
    currentFrontierDepth := 0,
    statesFound := numInitialStates }

/-- The statistics of a search with the context `ctx`. -/
@[inline]
def stats {T : Type → Type} [LabelTable κ T] (ctx : BaseSearchContext σₕ ν) (actionStats : T ActionStat)
    (queue distinctStates : Nat) : SearchStats κ :=
  { depth := ctx.currentFrontierDepth, statesFound := ctx.statesFound, distinctStates, queue,
    actionStats := LabelTable.toList actionStats }

/-- Process the state with fingerprint `fpSt`, given its expansion: finish at its first violation if
there is any, and otherwise return its successors. -/
def processState (fpSt : σₕ) (ex : Expansion κ σ ν ρ) (ctx : BaseSearchContext σₕ ν) :
    BaseSearchContext σₕ ν × Option ρ :=
  match ex.violations with
  | v :: _ => ({ ctx with finished := some (.foundViolation fpSt v) }, none)
  | [] => (ctx, some ex.succs)

end BaseSearchContext

end Lace
