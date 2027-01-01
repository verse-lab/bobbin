module

public import Lace.Core.Monitor
public import Lace.Sequential.Lemmas

public section

namespace Lace
open SizedQueue

variable {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]

-- CHECK inline this later? seems a good target to inline
/-- Process a single neighbor node during BFS traversal: the `idx`-th successor of the state with
fingerprint `fpSt`, at depth `nextDepth`. If the neighbor has been seen, return the current
context unchanged. Otherwise, add it to the log and enqueue it. -/
-- @[inline, specialize]
def SequentialSearchContext.tryExploreNeighbor
  (fpSt : σₕ)         -- fingerprint of state we're coming from (pre-state), for logging
  (nextDepth : Nat)   -- depth of the current state + 1
  (idx : Nat)         -- position of the transition among the successors of the pre-state
  (sctx : SequentialSearchContext σ κ σₕ ν T)
  (label : κ)
  (succ : σ)
  : SequentialSearchContext σ κ σₕ ν T :=
  let ⟨ctx, stats, log, sq⟩ := sctx
  let fingerprint := fp.view succ
  if log.contains fingerprint then
    ⟨ctx, LabelTable.modify label (ActionStat.increment false) stats, log, sq⟩
  else
    ⟨ctx, LabelTable.modify label (ActionStat.increment true) stats,
      log.insert fingerprint (.step fpSt idx), sq.enqueue ⟨fingerprint, succ, nextDepth⟩⟩

-- CHECK inline this later? seems a good target to inline
-- @[inline, specialize]
def SequentialSearchContext.processSuccessors
  (fpSt : σₕ)     -- fingerprint of curr
  (depth : Nat)   -- depth of curr
  (start : Nat)     -- usually 0
  (successors : List (κ × σ))
  (sctx : SequentialSearchContext σ κ σₕ ν T) : SequentialSearchContext σ κ σₕ ν T :=
  let nextDepth := depth + 1
  successors.foldlIdx (start := start) (init := sctx) fun i current_sctx (tr, postState) =>
    SequentialSearchContext.tryExploreNeighbor fpSt nextDepth i current_sctx tr postState

def SequentialSearchContext.processState
  (fpSt : σₕ)
  (depth : Nat)  -- depth of the current state
  (ex : Expansion κ σ ν)
  (sctx : SequentialSearchContext σ κ σₕ ν T)
  -- Depth tracking information computed by caller
  (newFrontierDepth : Nat) :
  SequentialSearchContext σ κ σₕ ν T :=
  let ⟨ctx, stats, log, sq⟩ := sctx
  let (ctx', outcomesOpt) := ctx.processState fpSt ex
  match outcomesOpt with
  | none =>
    -- Early termination case: processState returned none, meaning we're terminating early
    -- CHECK What does this update mean?
    ⟨{ ctx' with
      currentFrontierDepth := newFrontierDepth
    }, stats, log, sq⟩
  | some successfulTransitions =>
    -- CHECK Is it useful/possible to remove the call to `successfulTransitions.length`?
    let newStatesFound := ctx'.statesFound + successfulTransitions.length
    let ctx'' := { ctx' with
      currentFrontierDepth := newFrontierDepth
      statesFound := newStatesFound
    }
    SequentialSearchContext.processSuccessors fpSt depth 0 successfulTransitions ⟨ctx'', stats, log, sq⟩

/-- Perform one step of BFS. -/
-- @[inline, specialize]
def SequentialSearchContext.bfsStep
  (sys : System σ κ ν)
  (opts : SearchOptions)
  (sctx : SequentialSearchContext σ κ σₕ ν T) : SequentialSearchContext σ κ σₕ ν T :=
  let ⟨ctx, stats, log, sq⟩ := sctx
  match sq.dequeue? with
  | none =>
    -- Queue is empty: finished searching
    ⟨{ ctx with finished := some (opts.endReason ctx.currentFrontierDepth) }, stats, log, sq⟩
  | some (⟨fpSt, curr, depth⟩, q_tail) =>
    -- Update the frontier depth when we move to a new frontier level
    let newFrontierDepth :=
      if depth > ctx.currentFrontierDepth then
        depth  -- All states at previous depth are now fully explored
      else
        ctx.currentFrontierDepth
    -- Process curr: add successors to seen, enqueue them, and dequeue curr
    -- processState handles the complete lifecycle of processing a state
    SequentialSearchContext.processState fpSt depth (sys.visitAt opts newFrontierDepth curr)
      ⟨ctx, stats, log, q_tail⟩ newFrontierDepth

/-! ### The search invariants -/

theorem SequentialSearchContext.processSuccessors_add_to_seen
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  {fpSt depth start succs} :
  letI res := sctx.processSuccessors fpSt depth start succs
  ∀ l v, (l, v) ∈ succs ∨ fp.view v ∈ sctx.log → (fp.view v) ∈ res.log := by
  unfold processSuccessors ; dsimp
  induction succs generalizing sctx start with
  | nil => simp
  | cons x succs ih =>
    rcases x with ⟨label, postState⟩
    dsimp [processSuccessors, List.foldlIdx]
    intro l v hv
    apply ih l v
    fun_cases tryExploreNeighbor <;> dsimp only at * <;> grind

section Invariants

variable {sys : System σ κ ν} {opts : SearchOptions}

/-- Exploring the successors of the state in transit finishes with it, provided that it has no
violations and is as deep as the frontier. -/
theorem SequentialSearchContext.processSuccessors_preserves_invs
  {sctx : SequentialSearchContext σ κ σₕ ν T} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  {fpSt : σₕ} {curr : σ} {depth : Nat}
  (h_not_finished : sctx.base.finished = none) (h_depth : sctx.base.currentFrontierDepth = depth)
  (hinv : sctx.Invariants sys opts (some fpSt) rep dep)
  (hrep : rep fpSt = some curr) (hdep : dep fpSt = depth)
  (h_no_violations : (sys.visitAt opts depth curr).violations = []) :
  ∃ rep' dep', (sctx.processSuccessors fpSt depth 0
    (sys.visitAt opts depth curr).succs).Invariants sys opts none rep' dep' := by
  have h_seen := fun l v h => processSuccessors_add_to_seen (sctx := sctx) (fpSt := fpSt)
    (depth := depth) (start := 0) (succs := (sys.visitAt opts depth curr).succs) l v (.inl h)
  suffices h : letI res := sctx.processSuccessors fpSt depth 0 (sys.visitAt opts depth curr).succs
      ∃ rep' dep', res.Invariants sys opts (some fpSt) rep' dep' ∧ res.base.finished = none ∧
        rep' fpSt = some curr ∧ dep' fpSt = depth ∧ res.base.currentFrontierDepth = depth by
    obtain ⟨rep', dep', hinv, hf, hrep, hdep, hd⟩ := h
    exact ⟨rep', dep', hinv.finish_stateInTransit sys hf hrep (hdep.trans hd.symm)
      (hdep ▸ h_no_violations) (hdep ▸ h_seen)⟩
  clear h_seen h_no_violations
  unfold processSuccessors ; dsimp
  rw [List.foldlIdx_eq_foldl_zipIdx, ← List.foldl_attach]
  generalize (sys.visitAt opts depth curr).succs.zipIdx.attach = succs
  induction succs generalizing sctx rep dep with
  | nil => exact ⟨rep, dep, hinv, h_not_finished, hrep, hdep, h_depth⟩
  | cons x succs ih =>
    rcases x with ⟨⟨⟨label, succ⟩, idx⟩, hmem⟩
    dsimp [List.foldl]
    fun_cases tryExploreNeighbor
    · exact ih h_not_finished h_depth { hinv with } hrep hdep
    · rename_i ctx stats log sq fingerprint hnotseen ; subst fingerprint
      rcases hinv with ⟨hlog, hq, hqd, hqn, hqs, hle, hdq, -, hbd, hcl, hf, -⟩
      dsimp only at *
      simp at hnotseen
      obtain ⟨h_bound, hmem⟩ := sys.getElem?_visit_succs (List.mem_zipIdx_iff_getElem?.mp hmem)
      rw [SearchOptions.atBound_eq_false_iff] at h_bound
      -- the new fingerprint does not have a representative yet
      have hnew : ∀ x, (rep x).isSome → x ≠ fp.view succ := by grind [LogInvariants.mem_of_rep_isSome]
      have hext : ∀ x s, rep x = some s → repUpdate rep (fp.view succ) succ x = some s ∧
          depUpdate dep (fp.view succ) (dep fpSt + 1) x = dep x := by
        unfold repUpdate depUpdate ; grind
      apply ih (rep := repUpdate rep (fp.view succ) succ)
        (dep := depUpdate dep (fp.view succ) (dep fpSt + 1)) h_not_finished h_depth
      on_goal 2=> exact (hext _ _ hrep).1
      on_goal 2=> exact (hext _ _ hrep).2.trans hdep
      constructor
      · rw [logLookup_insert] ; apply hlog.update_step (l := label) <;> try trivial
        all_goals grind [List.mem_zipIdx_iff_getElem?]
      · intro item hi ; rw [SizedQueue.mem_enqueue_iff] at hi ; unfold repUpdate ; grind
      · intro item hi ; rw [SizedQueue.mem_enqueue_iff] at hi ; unfold depUpdate ; grind
      · simpa [List.nodup_append, hqn, ← SizedQueue.mem_toList] using fun item hi =>
          hnew _ (by simp [hq item hi])
      · rw [SizedQueue.toList_enqueue, List.map_append, ← List.cons_append, List.pairwise_append]
        simp [SizedQueue.mem_toList] at * ; grind
      · unfold repUpdate depUpdate ; grind
      · simp only [SizedQueue.mem_enqueue_iff] ; unfold repUpdate depUpdate ; grind
      · exact fun _ => ⟨fpSt, by grind⟩
      · unfold repUpdate depUpdate ; grind
      · rw [h_not_finished] at hcl ⊢
        refine hcl.extend sys hext fun x s hx hnp => ?_
        simp only [SizedQueue.mem_enqueue_iff, or_and_right, exists_or, exists_eq_left, not_or] at hnp ⊢
        unfold repUpdate at hx ; grind
      · exact hf.mono sys fun x s h => (hext x s h).1
      · simp [h_not_finished]

theorem SequentialSearchContext.bfsStep_preserves_invs
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  (h_not_finished : sctx.base.finished = none)
  (h : ∃ rep dep, sctx.Invariants sys opts none rep dep) :
  ∃ rep dep, (sctx.bfsStep sys opts).Invariants sys opts none rep dep := by
  rcases sctx with ⟨ctx, stats, log, sq⟩
  obtain ⟨rep, dep, hlog, hq, hqd, hqn, hqs, hle, hdq, hdr, hbd, hcl, hf, -⟩ := h
  dsimp only at * ; rw [h_not_finished] at hcl
  have hspec := SizedQueue.dequeue?_spec sq
  unfold bfsStep ; dsimp only
  generalize sq.dequeue? = front at hspec ⊢
  rcases front with _ | ⟨⟨fpSt, curr, depth⟩, q_tail⟩ <;> dsimp only at hspec ⊢ <;>
    simp only [SizedQueue.mem_toList, hspec, List.map_cons, List.nodup_cons, List.pairwise_cons,
      List.forall_mem_cons, List.forall_mem_map] at hq hqd hqn hqs hdq hcl
  · -- the queue is empty, so nothing is pending, and nothing is deeper than the frontier
    refine ⟨rep, dep, hlog, ?_, ?_, ?_, ?_, hle, ?_, hdr, hbd, hcl.stableClosed_endReason sys ?_ ?_, .endReason sys, ?_⟩ <;>
      simp_all [SizedQueue.not_mem_iff_isEmpty, SizedQueue.mem_toList]
  clear hdr
  -- the queue goes by depth, so the frontier is now as deep as its first state
  rw [show (if depth > ctx.currentFrontierDepth then depth else ctx.currentFrontierDepth) = depth by grind]
  have h_reached : ∃ x, (rep x).isSome ∧ dep x = depth := ⟨fpSt, by simp [hq.1], hqd.1⟩
  dsimp only [processState]
  fun_cases BaseSearchContext.processState fpSt (sys.visitAt opts depth curr) ctx
  · -- a violation ends the search, and all states less deep have left the queue
    refine ⟨rep, dep, hlog, ?_, ?_, hqn.2, ?_, by grind, ?_, fun _ => h_reached, ?_,
      ⟨hqd.1, ⟨curr, hq.1, by simp [*]⟩, hcl.extend sys (fun _ _ h => ⟨h, rfl⟩) ?_⟩,
      ⟨curr, hq.1, sys.visit_violations_subset (atBound := opts.atBound depth) _ (by simp [*])⟩, by simp⟩
    all_goals simp only [SizedQueue.mem_toList, List.pairwise_cons, List.forall_mem_map]
    exacts [hq.2, hqd.2, hqs.2, by grind, by grind, by grind [SearchOptions.atBound_eq_false_iff]]
  · refine processSuccessors_preserves_invs h_not_finished rfl
      ⟨hlog, ?_, ?_, hqn.2, ?_, by grind, ?_, fun _ => h_reached, ?_, ?_, hf, by simp [h_not_finished]⟩ hq.1 hqd.1 ‹_›
    all_goals simp only [h_not_finished, SizedQueue.mem_toList, List.pairwise_cons, List.forall_mem_map]
    exacts [hq.2, hqd.2, hqs.2, by grind, by grind, hcl.extend sys (fun _ _ h => ⟨h, rfl⟩) (by grind)]

end Invariants

/-- `sctx` marked as cancelled, unless it has finished already. -/
def LawfulSequentialSearchContext.setCancelled
  {sys : System σ κ ν} {opts : SearchOptions}
  (sctx : LawfulSequentialSearchContext (fp := fp) sys opts) :
  { sctx : LawfulSequentialSearchContext (fp := fp) sys opts // sctx.val.base.finished.isSome } :=
  if h_finished : sctx.val.base.finished.isSome then ⟨sctx, h_finished⟩ else
  let ⟨⟨ctx, stats, log, sq⟩, h_sctx⟩ := sctx
  ⟨⟨⟨{ ctx with finished := some .cancelled }, stats, log, sq⟩,
    h_sctx.imp fun _ h => h.imp fun _ h => h.setCancelled sys (by simpa using h_finished)⟩,
    rfl⟩

/-- The search loop of `breadthFirstSearchSequential`, from `sctx`. It returns only once the search
has finished, so the context it returns records why. -/
def breadthFirstSearchSequential.loop {m : Type → Type}
  [Monad m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (sys : System σ κ ν)
  (opts : SearchOptions)
  (updateTimeInterval : Nat)
  [monitor : Monitor κ m (ReportSound σₕ sys opts)]
  (sctx : LawfulSequentialSearchContext (fp := fp) sys opts)
  (lastUpdateTime : Nat) :
  m { sctx : LawfulSequentialSearchContext (fp := fp) sys opts // sctx.val.base.finished.isSome } := do
  if h_finished : sctx.val.base.finished.isSome then
    return ⟨sctx, h_finished⟩
  else
    let sctx_val := sctx.val
    let oldFrontierDepth := sctx_val.base.currentFrontierDepth
    let sctx' := sctx_val.bfsStep sys opts
    have h_sctx' := SequentialSearchContext.bfsStep_preserves_invs (by simpa using h_finished) sctx.property
    match heq : sctx' with
    | ⟨ctx', stats', log', sq'⟩ =>
      have h_sctx' := heq.symm ▸ h_sctx'
      have h_stats := (SequentialSearchContext.stats_sound sys h_sctx').1
      -- If we found a violation, tell the monitor
      trySetViolationFound (monitor := monitor) ctx'
      tryUpdateProgressWithNewFrontierDepth (κ := κ) oldFrontierDepth ctx' stats' sq'.size log'.size h_stats
      let newtime? ← checkCancellationWithPeriodicUpdate (κ := κ) lastUpdateTime updateTimeInterval ctx' stats' sq'.size log'.size h_stats
      let sctx : LawfulSequentialSearchContext (fp := fp) sys opts := Subtype.mk ⟨ctx', stats', log', sq'⟩ h_sctx'
      match newtime? with
      | .updateTime t => breadthFirstSearchSequential.loop sys opts updateTimeInterval sctx t
      | .searchCancelled => return sctx.setCancelled
      | .noUpdate => breadthFirstSearchSequential.loop sys opts updateTimeInterval sctx lastUpdateTime
partial_fixpoint

-- @[specialize]
def breadthFirstSearchSequential {m : Type → Type}
  [Monad m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (sys : System σ κ ν)
  (updateTimeInterval : Nat)
  (opts : SearchOptions)
  [monitor : Monitor κ m (ReportSound σₕ sys opts)] :
  m { sctx : LawfulSequentialSearchContext (fp := fp) sys opts // sctx.val.base.finished.isSome } := do
  let res ← breadthFirstSearchSequential.loop (fp := fp) sys opts updateTimeInterval
    (Subtype.mk (SequentialSearchContext.initial sys) (SequentialSearchContext.initial_invs sys)) 0
  monitor.onProgress res.val.val.stats (SequentialSearchContext.stats_sound sys res.val.property).1
  return res

end Lace
