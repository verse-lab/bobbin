module

public import Lace.Core.Log
public import Lace.Util.ShardedMapUInt

public section

namespace Lace

/-- A queue item for the MapReduce checker, without the depth field.
    In MapReduce BFS, all items in the frontier share the same depth,
    tracked externally via `currentFrontierDepth`. The item carries the log entry of its state, so
    that the merge of a BFS round keeps, for each fingerprint, the entry of the very state it
    keeps in the frontier. -/
inductive MapReduceQueueItem (σₕ σ κ : Type) where
  /-- An initial state. -/
  | init (fingerprint : σₕ) (state : σ) (entry : LogEntry σₕ)
    (h : ∃ i, entry = .init i := by exact ⟨_, rfl⟩)
  /-- A state that a transition leads to, with the label of the transition. The merge counts the
  first item it keeps for a fingerprint under it. -/
  | step (fingerprint : σₕ) (state : σ) (entry : LogEntry σₕ) (label : κ)
    (h : ∃ p i, entry = .step p i := by exact ⟨_, _, rfl⟩)
deriving Repr

namespace MapReduceQueueItem

variable {σₕ σ κ : Type}

@[expose, inline] def fingerprint : MapReduceQueueItem σₕ σ κ → σₕ
  | .init x .. | .step x .. => x

@[expose, inline] def state : MapReduceQueueItem σₕ σ κ → σ
  | .init _ s .. | .step _ s .. => s

/-- How the search reached the state, for the log. -/
@[expose, inline] def entry : MapReduceQueueItem σₕ σ κ → LogEntry σₕ
  | .init _ _ e _ | .step _ _ e .. => e

section

variable (x : σₕ) (s : σ) (e : LogEntry σₕ) (l : κ)

theorem fingerprint_init (h) : (init x s e h : MapReduceQueueItem σₕ σ κ).fingerprint = x := rfl
theorem fingerprint_step (h) : (step x s e l h).fingerprint = x := rfl
theorem state_init (h) : (init x s e h : MapReduceQueueItem σₕ σ κ).state = s := rfl
theorem state_step (h) : (step x s e l h).state = s := rfl
theorem entry_init (h) : (init x s e h : MapReduceQueueItem σₕ σ κ).entry = e := rfl
theorem entry_step (h) : (step x s e l h).entry = e := rfl

end

end MapReduceQueueItem

attribute [scoped simp, scoped grind =] MapReduceQueueItem.fingerprint_init MapReduceQueueItem.fingerprint_step
  MapReduceQueueItem.state_init MapReduceQueueItem.state_step MapReduceQueueItem.entry_init
  MapReduceQueueItem.entry_step

/-- The seen set of the parallel search, which is also its log: for each fingerprint it has seen,
how the search first reached a state of that fingerprint, in `numShards` shards of type `Shard`. -/
abbrev MapReduceGlobalSeen (σₕ Shard : Type) [Hashable σₕ] [Membership σₕ Shard] (numShards : PosUSize) : Type :=
  ShardedMapUSize σₕ (LogEntry σₕ) Shard numShards

structure MapReduceSearchContextMain (σ κ σₕ ν : Type) (T : Type → Type) (Shard : Type) [fp : StateFingerprint σ σₕ] [LabelTable κ T]
    [Membership σₕ Shard] (numShards : PosUSize) where
  base : BaseSearchContext σₕ ν
  /-- The `statesGenerated` of each label, which the workers count. -/
  statesGenerated : T Nat
  /-- The `distinctStates` of each label, which the merge of each round counts, since only the merge
  knows which states of the round are new. -/
  distinctStates : T Nat
  tovisitLen : Nat
  tovisit : List (MapReduceQueueItem σₕ σ κ)
  /-- The seen set, which is also the log: how the search first reached each state it has seen,
  by fingerprint; `recoverTrace` rebuilds a counterexample trace from it. -/
  globalSeen : MapReduceGlobalSeen σₕ Shard numShards

/-- The state of a worker of the parallel search. -/
structure MapReduceSearchContextLocal (σ κ σₕ ν : Type) (T : Type → Type) [fp : StateFingerprint σ σₕ] [LabelTable κ T] where
  base : BaseSearchContext σₕ ν
  /-- The `statesGenerated` of each label, over the states the worker has processed. -/
  statesGenerated : T Nat
  /-- The fingerprints of the states in `queue`, to deduplicate within the worker. -/
  seen : Std.HashSet σₕ
  /-- The states the worker found new, each with its log entry. -/
  queue : List (MapReduceQueueItem σₕ σ κ)

/-! ### Merging the base contexts of the workers -/

namespace BaseSearchContext

variable {σₕ ν : Type}

/-- Merge the outcome and the found states of `ctx2` into `ctx1`, keeping the depth of `ctx1`. -/
@[expose] def merge (ctx1 ctx2 : BaseSearchContext σₕ ν) : BaseSearchContext σₕ ν :=
  { finished := ctx1.finished.or ctx2.finished,
    currentFrontierDepth := ctx1.currentFrontierDepth,
    statesFound := ctx1.statesFound + ctx2.statesFound }

theorem merge_foldl_description
  (acc : BaseSearchContext σₕ ν) (ctxs : List (BaseSearchContext σₕ ν)) :
  let res := ctxs.foldl (init := acc) merge
  res.finished = acc.finished.or ((ctxs.find? (·.hasFinished)).bind (fun x => x.finished)) ∧
  res.currentFrontierDepth = acc.currentFrontierDepth := by
  dsimp only
  induction ctxs generalizing acc with
  | nil => simp [List.foldl]
  | cons ctx ctxs ih =>
    dsimp [List.foldl, List.find?, hasFinished]
    refine ⟨?_, (ih _).2⟩
    rw [(ih _).1] ; clear ih
    unfold merge ; dsimp
    rcases acc.finished with _ | _
    on_goal 2=> rfl
    dsimp ; rcases h : ctx.finished with _ | _
    on_goal 2=> grind
    dsimp ; rfl

end BaseSearchContext

/-! ### The invariants -/

variable {σ κ σₕ ν : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] {numShards : PosUSize}
  (sys : System σ κ ν) (opts : SearchOptions)

/-- The frontier holds representatives from the log at the current depth. While the search runs,
every representative outside the frontier is closed. -/
structure MapReduceSearchContextMain.Invariants [MapShard σₕ (LogEntry σₕ) Shard]
    (mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards)
    (rep : σₕ → Option σ) (dep : σₕ → Nat) : Prop where
  log_invs : LogInvariants sys (ShardedMapUSize.get? mctx.globalSeen) rep dep
  tovisit_rep : ∀ item ∈ mctx.tovisit, rep item.fingerprint = some item.state
  tovisit_dep : ∀ item ∈ mctx.tovisit, dep item.fingerprint = mctx.base.currentFrontierDepth
  tovisit_nodup : (mctx.tovisit.map (·.fingerprint)).Nodup
  tovisit_len : mctx.tovisitLen = mctx.tovisit.length
  dep_le : ∀ x, (rep x).isSome → dep x ≤ mctx.base.currentFrontierDepth
  /-- What is as deep as the frontier is on it. -/
  deepest_tovisit : ∀ x, (rep x).isSome → dep x = mctx.base.currentFrontierDepth →
    ∃ item ∈ mctx.tovisit, item.fingerprint = x
  /-- Some state is as deep as the layer before the frontier. -/
  depth_reached : mctx.base.completedDepth ≠ 0 →
    ∃ x, (rep x).isSome ∧ dep x = mctx.base.completedDepth
  /-- The search does not go beyond the depth bound. -/
  dep_le_bound : ∀ bound, opts.maxDepth = some bound →
    mctx.base.completedDepth ≤ bound ∧ ∀ x, (rep x).isSome → dep x ≤ bound
  stable_closed : StableClosed sys opts rep dep
    (fun x => ∃ item ∈ mctx.tovisit, item.fingerprint = x) mctx.base.completedDepth mctx.base.finished
  termination_sound : TerminationSound sys rep mctx.base.finished
  terminate_empty_queue : mctx.base.finished = some .normal → mctx.tovisit.isEmpty

abbrev LawfulMapReduceSearchContextMain [MapShard σₕ (LogEntry σₕ) Shard] : Type :=
  Subtype (α := MapReduceSearchContextMain σ κ σₕ ν T Shard numShards) fun mctx =>
    ∃ rep dep, mctx.Invariants sys opts rep dep

/-- A worker queues the successors of the items it has processed (`visited`), and finishes only with a
violation of one of them. While it runs, it has collected the successors of all of them, except for the
one being processed (`inTransit`). -/
structure MapReduceSearchContextLocal.Invariants
    (globalSeen : MapReduceGlobalSeen σₕ Shard numShards)
    (inTransit : Option (MapReduceQueueItem σₕ σ κ))
    (visited : MapReduceQueueItem σₕ σ κ → Prop)
    (lctx : MapReduceSearchContextLocal σ κ σₕ ν T) : Prop where
  /-- The label and state of a queued item come from the transition that its entry records. -/
  entries_sound : ∀ item ∈ lctx.queue, ∃ src l i, visited src ∧
    (sys.expand src.state).succs[i]? = some (l, item.state) ∧
    item = .step (fp.view item.state) item.state (.step src.fingerprint i) l
  tovisit_globalSeen_disjoint : ∀ item ∈ lctx.queue, item.fingerprint ∉ globalSeen
  -- NOTE: This might be eventually removed
  tovisit_seen_same_domain : ∀ fpSt, fpSt ∈ lctx.seen ↔ ∃ item ∈ lctx.queue, item.fingerprint = fpSt
  /-- If the worker has found no violation, every visited state passed its violation check
  and all its successors were collected. -/
  successor_collected : lctx.base.finished = none → ∀ item, visited item → item ∉ inTransit →
    (sys.expand item.state).violations = [] ∧
    ∀ (l : κ) (v : σ), (l, v) ∈ (sys.expand item.state).succs →
      ((fp.view v) ∈ globalSeen ∨
        fp.view v ∈ lctx.seen)
  /-- A worker finishes only with a violation of a visited state. -/
  termination_sound : lctx.base.finished = none ∨ ∃ item v, visited item ∧
    lctx.base.finished = some (.foundViolation item.fingerprint v) ∧ v ∈ (sys.expand item.state).violations

/-- The context of a worker that has processed the items `visited`, with its invariants. -/
abbrev LawfulMapReduceSearchContextLocal
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards)
  (visited : MapReduceQueueItem σₕ σ κ → Prop) : Type :=
  Subtype (α := MapReduceSearchContextLocal σ κ σₕ ν T) fun lctx =>
    lctx.Invariants sys globalSeen none visited

end Lace
