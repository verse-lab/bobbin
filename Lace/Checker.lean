module

public import Lace.Core.Result
public import Lace.Sequential.Search
public import Lace.MapReduce.Search

public section

namespace Lace

/-! ## Model Checker

This module provides the main entry point for model checking, dispatching to
either the sequential or parallel implementation based on configuration. -/

-- NOTE: In `IO`, `Runtime.hold keep` after `act` would do the same. But it is a `BaseIO` action, so
-- `findReachableThen` would need `MonadLiftT BaseIO m`, and there is no such instance for `Option`.
/-- Run `act`, and only then let go of `keep`, which is part of the result. If inlined, the caller
would take the pair apart right away and release `keep` before `act` runs; a function that just
ignored `keep` would not work either, since the compiler drops unused parameters. -/
@[noinline] private def keepingThen {m : Type → Type} [Monad m] {α β : Type} (keep : β) (act : m α) :
    m (α × β) := do
  let a ← act
  pure (a, keep)

variable {σ κ σₕ ν ρ α : Type} {m : Type → Type}
  [Monad m] [MonadTaskSpawn m]
  -- The search loops are defined by `partial_fixpoint`, which needs these; `IO` and `Option`
  -- have them, `Id` does not
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  {T : Type → Type} [LabelTable κ T]
  [Enumerable ρ (κ × σ)]
  (sys : System σ κ ν ρ)
  [fp : StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (LogEntry σₕ))]
  [MapShard σₕ (LogEntry σₕ) (ShardOf (LogEntry σₕ))]
  (parallelCfg : Option ParallelConfig)

/-- Search `sys`, then call `finish` with the result and its proof while the search's seen set and
trace log are still referenced. They are released only after `finish` returns.
The caller picks the fingerprint type `σₕ` and its `StateFingerprint` instance, and the
map type of the shards of the parallel search's seen set, which also holds its log, as a function
`ShardOf` of the type of the values. Traces are recovered in `sys`, from the log of the search.

In the monad `Option` the search is a pure function, whose value is `none` if it never ends. It
should not be a constant of a compiled program, which would compute it before `main`, on one
thread. -/
def findReachableThen {opts : SearchOptions} [monitor : Monitor κ m (ReportSound σₕ sys opts)] (finish : (result : Result σ κ σₕ ν) → ResultSound sys result opts → m α) : m α := do
  match parallelCfg with
  | some cfg => do
    let ⟨mctx, h_fin⟩ ← breadthFirstSearchParallel (σₕ := σₕ) (Shard := ShardOf (LogEntry σₕ)) sys cfg opts
    have h_log : (∃ rep dep, LogInvariants sys mctx.val.globalSeen.get? rep dep) ∧
        ∀ x v, mctx.val.base.finished = some (.foundViolation x v) → (mctx.val.globalSeen.get? x).isSome := by
      obtain ⟨rep, dep, h⟩ := mctx.property
      exact ⟨⟨rep, dep, h.log_invs⟩, h.stable_closed.isSome_of_foundViolation sys h.log_invs⟩
    let result := searchResult sys mctx.val.base mctx.val.globalSeen.get? mctx.val.stats h_log h_fin
    have h_result : ResultSound sys result opts := by
      have h_stats := MapReduceSearchContextMain.stats_sound mctx.property
      obtain ⟨rep, dep, h⟩ := mctx.property
      exact searchResult_sound sys _ _ _ h_log h_fin h.log_invs h.stable_closed
        (fun bound hb => (h.dep_le_bound bound hb).1) h_stats
    monitor.onFinished fun _ => mctx.val.globalSeen.shards.val.toList.filterMap (MapShard.tableStats (α := σₕ))
    return (← keepingThen mctx (finish result h_result)).1
  | none => do
    let ⟨sctx, h_fin⟩ ← breadthFirstSearchSequential (σₕ := σₕ) sys 60000 opts
    have h_log : (∃ rep dep, LogInvariants sys (logLookup sctx.val.log) rep dep) ∧
        ∀ x v, sctx.val.base.finished = some (.foundViolation x v) → (logLookup sctx.val.log x).isSome := by
      obtain ⟨rep, dep, h⟩ := sctx.property
      exact ⟨⟨rep, dep, h.log_invs⟩, h.stable_closed.isSome_of_foundViolation sys h.log_invs⟩
    let result := searchResult sys sctx.val.base (logLookup sctx.val.log) sctx.val.stats h_log h_fin
    have h_result : ResultSound sys result opts := by
      have h_stats := SequentialSearchContext.stats_sound sys sctx.property
      obtain ⟨rep, dep, h⟩ := sctx.property
      exact searchResult_sound sys _ _ _ h_log h_fin h.log_invs h.stable_closed
        (fun bound hb => (h.dep_le_bound bound hb).1) h_stats
    monitor.onFinished fun _ => [.ofHashMap sctx.val.log]
    return (← keepingThen sctx (finish result h_result)).1

end Lace
