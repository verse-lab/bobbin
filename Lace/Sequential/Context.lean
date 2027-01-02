module

public import Lace.Core.Log
public import Std.Data.HashMap

public section

namespace Lace

structure QueueItem (σₕ σ : Type) where
  fingerprint : σₕ
  state : σ
deriving BEq, DecidableEq, Repr

/-- The state of a sequential search. Its log doubles as its seen set. -/
structure SequentialSearchContext (σ κ σₕ ν : Type) (T : Type → Type) [fp : StateFingerprint σ σₕ] [LabelTable κ T] where
  base : BaseSearchContext σₕ ν
  /-- The statistics of each label. -/
  actionStats : T ActionStat
  /-- The seen set, with how each seen state was first reached; `recoverTrace` rebuilds a
  counterexample trace from it. -/
  log : Std.HashMap σₕ (LogEntry σₕ)
  /-- What is left of the current frontier. The search goes on with its head. -/
  frontier : List (QueueItem σₕ σ)
  /-- The length of `frontier`. -/
  frontierSize : Nat
  /-- What the search has found of the next frontier. -/
  nextFrontier : Array (QueueItem σₕ σ)

/-! ### A log held in a hash map -/

section Log

variable {σ κ σₕ ν : Type}

/-- The log held in a hash map. -/
@[expose] def logLookup [BEq σₕ] [Hashable σₕ] (m : Std.HashMap σₕ (LogEntry σₕ)) : LogLookup σₕ :=
  fun y => m[y]?

theorem logLookup_apply [BEq σₕ] [Hashable σₕ]
    {m : Std.HashMap σₕ (LogEntry σₕ)} {y : σₕ} : logLookup m y = m[y]? := rfl

attribute [scoped simp, scoped grind =] logLookup_apply

theorem logLookup_insert [BEq σₕ] [Hashable σₕ] [LawfulBEq σₕ] [LawfulHashable σₕ]
    {m : Std.HashMap σₕ (LogEntry σₕ)} {x : σₕ} {e : LogEntry σₕ} :
    logLookup (m.insert x e) = lookUpdate (logLookup m) x e := by
  funext y ; simp [logLookup, lookUpdate, Std.HashMap.getElem?_insert]

/-- Every fingerprint with a representative is in the map. -/
theorem LogInvariants.mem_of_rep_isSome {ρ : Type} [Enumerable ρ (κ × σ)] [fp : StateFingerprint σ σₕ] (sys : System σ κ ν ρ)
    {m : Std.HashMap σₕ (LogEntry σₕ)} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys (logLookup m) rep dep) : ∀ x, (rep x).isSome → x ∈ m := by
  intro x hx ; exact Std.HashMap.mem_iff_isSome_getElem?.mpr (h.rep_mem x hx)

end Log

/-! ### The invariants -/

variable {σ κ σₕ ν ρ : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  [Enumerable ρ (κ × σ)]
  (sys : System σ κ ν ρ) (opts : SearchOptions)

/-- The states yet to be expanded, in order. -/
@[expose] noncomputable def SequentialSearchContext.queue (sctx : SequentialSearchContext σ κ σₕ ν T) :
    List (QueueItem σₕ σ) :=
  sctx.frontier ++ sctx.nextFrontier.toList

/-- The queue holds representatives from the log. While the search runs, every representative outside the
queue is closed, except for the one being processed (`inTransit`). -/
structure SequentialSearchContext.Invariants
    (inTransit : Option σₕ)
    (sctx : SequentialSearchContext σ κ σₕ ν T)
    (rep : σₕ → Option σ) (dep : σₕ → Nat) : Prop where
  log_invs : LogInvariants sys (logLookup sctx.log) rep dep
  queue_rep : ∀ item ∈ sctx.queue, rep item.fingerprint = some item.state
  frontier_size : sctx.frontierSize = sctx.frontier.length
  frontier_dep : ∀ item ∈ sctx.frontier, dep item.fingerprint = sctx.base.currentFrontierDepth
  nextFrontier_dep : ∀ item ∈ sctx.nextFrontier, dep item.fingerprint = sctx.base.currentFrontierDepth + 1
  queue_nodup : (sctx.queue.map (·.fingerprint)).Nodup
  dep_le : ∀ x, (rep x).isSome → dep x ≤ sctx.base.currentFrontierDepth + 1
  /-- What is deeper than the current frontier is still in the queue. -/
  deeper_queued : ∀ x, (rep x).isSome → sctx.base.currentFrontierDepth < dep x →
    ∃ item ∈ sctx.queue, item.fingerprint = x
  /-- Some state is as deep as the current frontier. -/
  depth_reached : sctx.base.currentFrontierDepth ≠ 0 →
    ∃ x, (rep x).isSome ∧ dep x = sctx.base.currentFrontierDepth
  /-- The search does not go beyond the depth bound. -/
  dep_le_bound : ∀ bound, opts.maxDepth = some bound →
    sctx.base.currentFrontierDepth ≤ bound ∧ ∀ x, (rep x).isSome → dep x ≤ bound
  stable_closed : StableClosed sys opts rep dep
    (fun x => x ∈ inTransit ∨ ∃ item ∈ sctx.queue, item.fingerprint = x) sctx.base.currentFrontierDepth sctx.base.finished
  terminate_empty_queue : sctx.base.finished = some .normal → sctx.queue = []

abbrev LawfulSequentialSearchContext : Type :=
  Subtype (α := SequentialSearchContext σ κ σₕ ν T) fun sctx =>
    ∃ rep dep, sctx.Invariants sys opts none rep dep

end Lace
