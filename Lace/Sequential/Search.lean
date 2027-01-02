module

public import Lace.Core.Monitor
public import Lace.Sequential.Lemmas

public section

namespace Lace

variable {σ κ σₕ ν ρ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  [Enumerable ρ (κ × σ)]

-- CHECK inline this later? seems a good target to inline
/-- Process a single neighbor node during BFS traversal: the `idx`-th successor of the state with
fingerprint `fpSt`. If the neighbor has been seen, return the current
context unchanged. Otherwise, add it to the log and enqueue it. -/
-- @[inline, specialize]
def SequentialSearchContext.tryExploreNeighbor
  (fpSt : σₕ)         -- fingerprint of state we're coming from (pre-state), for logging
  (idx : Nat)         -- position of the transition among the successors of the pre-state
  (sctx : SequentialSearchContext σ κ σₕ ν T)
  (label : κ)
  (succ : σ)
  : SequentialSearchContext σ κ σₕ ν T :=
  let ⟨ctx, stats, log, frontier, size, next⟩ := sctx
  let fingerprint := fp.view succ
  if log.contains fingerprint then
    ⟨ctx, LabelTable.modify label (ActionStat.increment false) stats, log, frontier, size, next⟩
  else
    ⟨ctx, LabelTable.modify label (ActionStat.increment true) stats,
      log.insert fingerprint (.step fpSt idx), frontier, size, next.push ⟨fingerprint, succ⟩⟩

-- CHECK inline this later? seems a good target to inline
-- @[inline, specialize]
def SequentialSearchContext.processSuccessors
  (fpSt : σₕ)     -- fingerprint of curr
  (successors : ρ)
  (sctx : SequentialSearchContext σ κ σₕ ν T) : SequentialSearchContext σ κ σₕ ν T :=
  successors |> Enumerable.foldlIdx (init := sctx)
    (f := fun i current_sctx (tr, postState) =>
      SequentialSearchContext.tryExploreNeighbor fpSt i current_sctx tr postState)
    -- No need to recompute `numSuccessors` below
    (finish := fun numSuccessors ⟨ctx, stats, log, frontier, size, next⟩ =>
      ⟨{ ctx with statesFound := ctx.statesFound + numSuccessors }, stats, log, frontier, size, next⟩)

def SequentialSearchContext.processState
  (fpSt : σₕ)
  (ex : Expansion κ σ ν ρ)
  (sctx : SequentialSearchContext σ κ σₕ ν T)
  -- Depth tracking information computed by caller
  (newFrontierDepth : Nat) :
  SequentialSearchContext σ κ σₕ ν T :=
  let ⟨ctx, stats, log, frontier, size, next⟩ := sctx
  let (ctx', outcomesOpt) := ctx.processState fpSt ex
  match outcomesOpt with
  | none =>
    -- Early termination case: processState returned none, meaning we're terminating early
    -- CHECK What does this update mean?
    ⟨{ ctx' with
      currentFrontierDepth := newFrontierDepth
    }, stats, log, frontier, size, next⟩
  | some successfulTransitions =>
    let ctx'' := { ctx' with currentFrontierDepth := newFrontierDepth }
    SequentialSearchContext.processSuccessors fpSt successfulTransitions ⟨ctx'', stats, log, frontier, size, next⟩

/-- Perform one step of BFS. -/
-- @[inline, specialize]
def SequentialSearchContext.bfsStep
  (sys : System σ κ ν ρ)
  (opts : SearchOptions)
  (sctx : SequentialSearchContext σ κ σₕ ν T) : SequentialSearchContext σ κ σₕ ν T :=
  let ⟨ctx, stats, log, frontier, size, next⟩ := sctx
  -- Once the frontier is used up, the next layer starts
  -- NOTE: The tuple is never allocated: in the IR, its components are the parameters of a join point.
  let (frontier, size, next, depth) := match frontier with
    | [] => (next.toList, next.size, #[], ctx.currentFrontierDepth + 1)
    | _ => (frontier, size, next, ctx.currentFrontierDepth)
  match frontier with
  | [] =>
    -- Queue is empty: finished searching
    ⟨{ ctx with finished := some (opts.endReason ctx.currentFrontierDepth) }, stats, log, frontier, size, next⟩
  | ⟨fpSt, curr⟩ :: frontier =>
    -- Process curr: add successors to seen, enqueue them, and dequeue curr
    -- processState handles the complete lifecycle of processing a state
    let sctx := ⟨ctx, stats, log, frontier, size - 1, next⟩
    if opts.atBound depth then
      SequentialSearchContext.processState fpSt (sys.expandAtBound curr) sctx depth
    else
      SequentialSearchContext.processState fpSt (sys.expand curr) sctx depth

/-! ### The search invariants -/

/-- The search processes a state as `System.visit` gives it, that is, with the transitions as a list. -/
theorem SequentialSearchContext.processState_visit {sys : System σ κ ν ρ} {atBound : Bool}
  {sctx : SequentialSearchContext σ κ σₕ ν T} {fpSt : σₕ} {curr : σ} {newFrontierDepth : Nat} :
  (if atBound then sctx.processState fpSt (sys.expandAtBound curr) newFrontierDepth
    else sctx.processState fpSt (sys.expand curr) newFrontierDepth) =
    sctx.processState fpSt (sys.visit atBound curr) newFrontierDepth := by
  cases atBound
  · simp only [processState, BaseSearchContext.processState, processSuccessors, Enumerable.foldlIdx_eq,
      System.visit, Bool.false_eq_true, ite_false]
    cases (sys.expand curr).violations <;> rfl
  · rfl

theorem SequentialSearchContext.processSuccessors_add_to_seen
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  {fpSt} {succs : List (κ × σ)} :
  letI res := sctx.processSuccessors fpSt succs
  ∀ l v, (l, v) ∈ succs ∨ fp.view v ∈ sctx.log → (fp.view v) ∈ res.log := by
  unfold processSuccessors ; dsimp only ; rw [Enumerable.foldlIdx_eq] ; dsimp only [Enumerable.toList]
  generalize 0 = start
  induction succs generalizing sctx start with
  | nil => simp
  | cons x succs ih =>
    rcases x with ⟨label, postState⟩
    dsimp [processSuccessors, List.foldlIdx]
    intro l v hv
    apply ih _ l v
    fun_cases tryExploreNeighbor <;> dsimp only at * <;> grind

section Invariants

variable {sys : System σ κ ν ρ} {opts : SearchOptions}

/-- Exploring the successors of the state in transit finishes with it, provided that it has no
violations and is as deep as the frontier. -/
theorem SequentialSearchContext.processSuccessors_preserves_invs
  {sctx : SequentialSearchContext σ κ σₕ ν T} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  {fpSt : σₕ} {curr : σ} {depth : Nat}
  (h_not_finished : sctx.base.finished = none) (h_depth : sctx.base.currentFrontierDepth = depth)
  (hinv : sctx.Invariants sys opts (some fpSt) rep dep)
  (hrep : rep fpSt = some curr) (hdep : dep fpSt = depth)
  (h_no_violations : (sys.visitAt opts depth curr).violations = []) :
  ∃ rep' dep', (sctx.processSuccessors fpSt
    (sys.visitAt opts depth curr).succs).Invariants sys opts none rep' dep' := by
  have h_seen := fun l v h => processSuccessors_add_to_seen (sctx := sctx) (fpSt := fpSt)
    (succs := (sys.visitAt opts depth curr).succs) l v (.inl h)
  suffices h : letI res := sctx.processSuccessors fpSt (sys.visitAt opts depth curr).succs
      ∃ rep' dep', res.Invariants sys opts (some fpSt) rep' dep' ∧ res.base.finished = none ∧
        rep' fpSt = some curr ∧ dep' fpSt = depth ∧ res.base.currentFrontierDepth = depth by
    obtain ⟨rep', dep', hinv, hf, hrep, hdep, hd⟩ := h
    exact ⟨rep', dep', hinv.finish_stateInTransit sys hf hrep (hdep.trans hd.symm)
      (hdep ▸ h_no_violations) (hdep ▸ h_seen)⟩
  clear h_seen h_no_violations
  unfold processSuccessors ; dsimp only
  rw [Enumerable.foldlIdx_eq, List.foldlIdx_eq_foldl_zipIdx, ← List.foldl_attach]
  generalize (sys.visitAt opts depth curr).succs.zipIdx.attach = succs
  induction succs generalizing sctx rep dep with
  | nil => exact ⟨rep, dep, { hinv with }, h_not_finished, hrep, hdep, h_depth⟩
  | cons x succs ih =>
    rcases x with ⟨⟨⟨label, succ⟩, idx⟩, hmem⟩
    dsimp [List.foldl]
    fun_cases tryExploreNeighbor
    · exact ih h_not_finished h_depth { hinv with } hrep hdep
    · rename_i ctx stats log frontier size next fingerprint hnotseen ; subst fingerprint
      rcases hinv with ⟨hlog, hq, hsz, hfd, hnx, hqn, hle, hdq, -, hbd, hcl, -⟩
      dsimp only [queue] at *
      simp at hnotseen
      obtain ⟨h_bound, hmem⟩ := sys.getElem?_visit_succs (List.mem_zipIdx_iff_getElem?.mp hmem)
      rw [SearchOptions.atBound_eq_false_iff] at h_bound
      -- the new fingerprint does not have a representative yet
      have hnew : ∀ x, (rep x).isSome → x ≠ fp.view succ := by grind [LogInvariants.mem_of_rep_isSome]
      have hext : ∀ x s, rep x = some s → repUpdate rep (fp.view succ) succ x = some s ∧
          depUpdate dep (fp.view succ) (dep fpSt + 1) x = dep x := by
        unfold repUpdate depUpdate ; grind
      have h_push {item} : item ∈ frontier ++ (next.push ⟨fp.view succ, succ⟩).toList ↔
          item ∈ frontier ++ next.toList ∨ item = ⟨fp.view succ, succ⟩ := by simp [or_assoc]
      apply ih (rep := repUpdate rep (fp.view succ) succ)
        (dep := depUpdate dep (fp.view succ) (dep fpSt + 1)) h_not_finished h_depth
      on_goal 2=> exact (hext _ _ hrep).1
      on_goal 2=> exact (hext _ _ hrep).2.trans hdep
      constructor
      · rw [logLookup_insert] ; apply hlog.update_step (l := label) <;> try trivial
        all_goals grind [List.mem_zipIdx_iff_getElem?]
      · intro item hi ; rw [queue, h_push] at hi ; unfold repUpdate ; grind
      · exact hsz
      · intro item hi ; rw [(hext _ _ (hq item (by simp [hi]))).2] ; exact hfd item hi
      · intro item hi ; rcases Array.mem_push.mp hi with hi | rfl
        · rw [(hext _ _ (hq item (by simp [hi]))).2] ; exact hnx item hi
        · simp [depUpdate, hdep, h_depth]
      · rw [queue, Array.toList_push, ← List.append_assoc, List.map_append, List.nodup_append]
        refine ⟨hqn, by simp, fun x hx y hy => ?_⟩
        obtain ⟨item, hi, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_singleton.mp hy] ; exact hnew _ (by simp [hq item hi])
      · unfold repUpdate depUpdate ; grind
      · simp only [queue, h_push] ; unfold repUpdate depUpdate ; grind
      · exact fun _ => ⟨fpSt, by grind⟩
      · unfold repUpdate depUpdate ; grind
      · rw [h_not_finished] at hcl ⊢
        refine hcl.extend sys hext fun x s hx hnp => ?_
        simp only [queue, h_push, or_and_right, exists_or, exists_eq_left, not_or] at hnp ⊢
        unfold repUpdate at hx ; grind
      · simp [h_not_finished]

theorem SequentialSearchContext.bfsStep_preserves_invs
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  (h_not_finished : sctx.base.finished = none)
  (h : ∃ rep dep, sctx.Invariants sys opts none rep dep) :
  ∃ rep dep, (sctx.bfsStep sys opts).Invariants sys opts none rep dep := by
  rcases sctx with ⟨ctx, stats, log, frontier, size, next⟩
  obtain ⟨rep, dep, hlog, hq, hsz, hfd, hnx, hqn, hle, hdq, hdr, hbd, hcl, -⟩ := h
  dsimp only [queue] at * ; rw [h_not_finished] at hcl
  -- the step takes `curr` from the queue, and what is left of the frontier is as deep as `curr`
  have h_process (fpSt curr frontier' size') (next' : Array (QueueItem σₕ σ)) (depth)
      (h_queue : frontier ++ next.toList = ⟨fpSt, curr⟩ :: (frontier' ++ next'.toList))
      (hsz' : size' = frontier'.length) (hge : ctx.currentFrontierDepth ≤ depth) (hd : dep fpSt = depth)
      (hfd' : ∀ item ∈ frontier', dep item.fingerprint = depth)
      (hnx' : ∀ item ∈ next', dep item.fingerprint = depth + 1) :
      ∃ rep dep, (processState fpSt (sys.visitAt opts depth curr)
        ⟨ctx, stats, log, frontier', size', next'⟩ depth).Invariants sys opts none rep dep := by
    clear hdr hsz
    simp only [h_queue, List.map_cons, List.nodup_cons, List.forall_mem_cons] at hq hqn hdq hcl
    have h_reached : ∃ x, (rep x).isSome ∧ dep x = depth := ⟨fpSt, by simp [hq.1], hd⟩
    have h_tail : ∀ item ∈ frontier' ++ next'.toList, depth ≤ dep item.fingerprint := by
      intro item hi ; rcases List.mem_append.mp hi with hi | hi <;> grind
    dsimp only [processState]
    fun_cases BaseSearchContext.processState fpSt (sys.visitAt opts depth curr) ctx
    · -- a violation ends the search, and all states less deep have left the queue
      refine ⟨rep, dep, hlog, hq.2, hsz', hfd', hnx', hqn.2, by grind, ?_, fun _ => h_reached, ?_,
        ⟨hd, ⟨curr, hq.1, by simp [*]⟩, hcl.extend sys (fun _ _ h => ⟨h, rfl⟩) ?_⟩, by simp⟩
      all_goals dsimp only [queue]
      exacts [by grind, by grind, by grind [SearchOptions.atBound_eq_false_iff]]
    · refine processSuccessors_preserves_invs h_not_finished rfl
        ⟨hlog, hq.2, hsz', hfd', hnx', hqn.2, by grind, ?_, fun _ => h_reached, ?_, ?_,
          by simp [h_not_finished]⟩ hq.1 hd ‹_›
      all_goals dsimp only [queue] ; try simp only [h_not_finished]
      exacts [by grind, by grind, hcl.extend sys (fun _ _ h => ⟨h, rfl⟩) (by grind)]
  simp only [bfsStep, processState_visit]
  rcases frontier with _ | ⟨⟨fpSt, curr⟩, frontier⟩
  · rcases next with ⟨_ | ⟨⟨fpSt, curr⟩, next⟩⟩
    · -- the queue is empty, so nothing is pending, and nothing is deeper than the frontier
      refine ⟨rep, dep, hlog, ?_, ?_, ?_, ?_, ?_, hle, ?_, hdr, hbd, hcl.stableClosed_endReason sys ?_ ?_, ?_⟩ <;>
        simp_all [queue]
    · exact h_process fpSt curr next _ #[] _ (by simp) (by simp) (by simp) (by simp_all) (by simp_all) (by simp)
  · exact h_process fpSt curr frontier _ next _ rfl (by simp_all) (Nat.le_refl _) (by simp_all) (by simp_all) hnx

/-- `sctx` marked as cancelled, unless it has finished already. -/
def LawfulSequentialSearchContext.setCancelled
  (sctx : LawfulSequentialSearchContext (fp := fp) sys opts) :
  { sctx : LawfulSequentialSearchContext (fp := fp) sys opts // sctx.val.base.finished.isSome } :=
  if h_finished : sctx.val.base.finished.isSome then ⟨sctx, h_finished⟩ else
  let ⟨⟨ctx, stats, log, frontier, size, next⟩, h_sctx⟩ := sctx
  ⟨⟨⟨{ ctx with finished := some .cancelled }, stats, log, frontier, size, next⟩,
    h_sctx.imp fun _ h => h.imp fun _ h => h.setCancelled sys (by simpa using h_finished)⟩,
    rfl⟩

end Invariants

/-- The search loop of `breadthFirstSearchSequential`, from `sctx`. It returns only once the search
has finished, so the context it returns records why. -/
def breadthFirstSearchSequential.loop {m : Type → Type}
  [Monad m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (sys : System σ κ ν ρ)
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
    | ⟨ctx', stats', log', frontier', size', next'⟩ =>
      have h_sctx' := heq.symm ▸ h_sctx'
      have h_stats := (SequentialSearchContext.stats_sound sys h_sctx').1
      -- If we found a violation, tell the monitor
      trySetViolationFound (monitor := monitor) ctx'
      let queueSize := size' + next'.size
      tryUpdateProgressWithNewFrontierDepth (κ := κ) oldFrontierDepth ctx' stats' queueSize log'.size h_stats
      let newtime? ← checkCancellationWithPeriodicUpdate (κ := κ) lastUpdateTime updateTimeInterval ctx' stats' queueSize log'.size h_stats
      let sctx : LawfulSequentialSearchContext (fp := fp) sys opts :=
        Subtype.mk ⟨ctx', stats', log', frontier', size', next'⟩ h_sctx'
      match newtime? with
      | .updateTime t => breadthFirstSearchSequential.loop sys opts updateTimeInterval sctx t
      | .searchCancelled => return sctx.setCancelled
      | .noUpdate => breadthFirstSearchSequential.loop sys opts updateTimeInterval sctx lastUpdateTime
partial_fixpoint

-- @[specialize]
def breadthFirstSearchSequential {m : Type → Type}
  [Monad m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (sys : System σ κ ν ρ)
  (updateTimeInterval : Nat)
  (opts : SearchOptions)
  [monitor : Monitor κ m (ReportSound σₕ sys opts)] :
  m { sctx : LawfulSequentialSearchContext (fp := fp) sys opts // sctx.val.base.finished.isSome } := do
  let res ← breadthFirstSearchSequential.loop (fp := fp) sys opts updateTimeInterval
    (Subtype.mk (SequentialSearchContext.initial sys) (SequentialSearchContext.initial_invs sys)) 0
  monitor.onProgress res.val.val.stats (SequentialSearchContext.stats_sound sys res.val.property).1
  return res

end Lace
