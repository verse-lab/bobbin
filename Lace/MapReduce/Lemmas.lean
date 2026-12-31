module

public import Lace.Core.Completeness
public import Lace.MapReduce.Context

public section

namespace Lace

variable {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] {numShards : PosUSize}

/-! ### Recording a layer in the log -/

section Log

variable (sys : System σ κ ν)

/-- Recording a layer of fresh fingerprints at once, as the parallel search does: `items` have
pairwise distinct fingerprints that the log does not know, each reached from a representative
the log knows at depth `d`, and `look'` is the log with their entries on top. -/
theorem LogInvariants.update_layer {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat} {d : Nat}
    (h : LogInvariants sys look rep dep) (items : List (MapReduceQueueItem σₕ σ κ))
    (hnodup : (items.map MapReduceQueueItem.fingerprint).Nodup)
    (hfresh : ∀ item ∈ items, look item.fingerprint = none)
    (hfp : ∀ item ∈ items, fp.view item.state = item.fingerprint)
    (hstep : ∀ item ∈ items, ∃ p l i sp, item.entry = .step p i ∧ rep p = some sp ∧ dep p = d ∧
      (sys.expand sp).succs[i]? = some (l, item.state))
    {look' : LogLookup σₕ}    -- The updated log after recording the new items
    (hl1 : ∀ item ∈ items, look' item.fingerprint = some item.entry)
    (hl2 : ∀ x, (∀ item ∈ items, item.fingerprint ≠ x) → look' x = look x) :
    ∃ rep' dep', LogInvariants sys look' rep' dep' ∧
      (∀ item ∈ items, rep' item.fingerprint = some item.state ∧ dep' item.fingerprint = d + 1) ∧
      (∀ x s, rep x = some s → rep' x = some s ∧ dep' x = dep x) := by
  induction items generalizing look rep dep with
  | nil =>
    exists rep, dep
    obtain rfl : look' = look := funext fun x => hl2 x (by simp)
    grind
  | cons item rest ih =>
    obtain ⟨p, l, i, sp, hentry, hrp, hdp, hi⟩ := hstep item (List.mem_cons_self ..)
    have hx : look item.fingerprint = none := hfresh item (List.mem_cons_self ..)
    -- a fingerprint the log knows is not the one being recorded
    have hknown : ∀ y, (rep y).isSome → y ≠ item.fingerprint := by
      intro y ; rw [← h.rep_isSome_iff] ; grind
    rw [List.map_cons, List.nodup_cons] at hnodup
    have h' := h.update_step sys hx hrp hi (hfp item (List.mem_cons_self ..))
    rw [← hentry] at h'
    obtain ⟨rep', dep', hinv, hitems, hmono⟩ := ih h' hnodup.2
      (fun it hit => by unfold lookUpdate ; grind)
      (fun it hit => by grind)
      (fun it hit => by unfold repUpdate depUpdate ; grind)
      (fun it hit => by grind)
      (fun x hx' => by unfold lookUpdate ; grind)
    refine ⟨rep', dep', hinv, ?_, ?_⟩
    · have := hmono item.fingerprint item.state (by simp [repUpdate])
      simp [depUpdate, hdp] at this ⊢ ; exact ⟨this, hitems⟩
    · intro x s hs ; have hne := hknown x (by simp [hs])
      simpa [depUpdate, hne] using hmono x s (by simp [repUpdate, hne, hs])

omit fp in
/-- Merging base contexts keeps what holds of the way each of them has ended. -/
theorem BaseSearchContext.merge_foldl_finished {P : Option (TerminationReason σₕ ν) → Prop}
    {acc : BaseSearchContext σₕ ν} {ctxs : List (BaseSearchContext σₕ ν)}
    (h_acc : P acc.finished) (h_ctxs : ∀ ctx ∈ ctxs, P ctx.finished) :
    P (ctxs.foldl (init := acc) BaseSearchContext.merge).finished := by
  induction ctxs generalizing acc with
  | nil => exact h_acc
  | cons ctx ctxs ih =>
    apply ih _ fun ctx' h => h_ctxs ctx' (List.mem_cons_of_mem _ h)
    have hf := h_ctxs ctx List.mem_cons_self
    simp only [BaseSearchContext.merge]
    rcases h : acc.finished with _ | r <;> simp only [h, Option.none_or, Option.some_or] at h_acc ⊢ <;> assumption

end Log

/-! ### The invariants -/

/-- Create an empty local context with the given `completedDepth`. -/
@[expose] def MapReduceSearchContextLocal.initial (completedDepth : Nat) : MapReduceSearchContextLocal σ κ σₕ ν T :=
  ⟨{ finished := none,
     currentFrontierDepth := completedDepth + 1,
     statesFound := 0 }, LabelTable.replicate (κ := κ) 0, Std.HashSet.emptyWithCapacity, []⟩

theorem MapReduceSearchContextLocalInvariants.initial
  (sys : System σ κ ν)
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards) (completedDepth : Nat) :
  MapReduceSearchContextLocalInvariants sys globalSeen (fun _ => False)
    (MapReduceSearchContextLocal.initial (fp := fp) completedDepth) := by
  simp [MapReduceSearchContextLocal.initial]
  constructor ; on_goal 1=> constructor
  all_goals (try solve | intros ; grind)

theorem MapReduceSearchContextLocal.LogSound.initial
  (sys : System σ κ ν)
  (completedDepth : Nat) (rep : σₕ → Option σ) :
  (MapReduceSearchContextLocal.initial (fp := fp) (κ := κ) (T := T) completedDepth).LogSound sys rep := by
  constructor
  all_goals simp [MapReduceSearchContextLocal.initial, TerminationSound]

variable {sys : System σ κ ν}

theorem MapReduceSearchContextMain.Invariants.setExploredAll [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h_not_finished : mctx.base.finished = none)
  (h_empty : mctx.tovisit.isEmpty)
  (h : mctx.Invariants sys rep dep) :
  MapReduceSearchContextMain.Invariants sys
    { mctx with base := { mctx.base with finished := some .normal } } rep dep := by
  have h_closed := h.stable_closed ; rw [h_not_finished] at h_closed
  refine { h with
    stable_closed := h_closed.extend sys (fun _ _ h => ⟨h, rfl⟩) ?_
    termination_sound := trivial
    terminate_empty_queue := fun _ => h_empty }
  simp_all

theorem MapReduceSearchContextMain.Invariants.setCancelled [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : mctx.Invariants sys rep dep) :
  MapReduceSearchContextMain.Invariants sys
    { mctx with base := { mctx.base with finished := some .cancelled } } rep dep :=
  { h with stable_closed := trivial, termination_sound := trivial, terminate_empty_queue := by simp }

/-- After a normal end, the search has seen all reachable states. -/
theorem MapReduceSearchContextMain.bfs_completeness [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (h : ∃ rep dep, mctx.Invariants sys rep dep)
  (h_explore_all : mctx.base.finished = some .normal)
  (h_view : sys.ViewCongruent σₕ) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ mctx.globalSeen := by
  intro s hs ; obtain ⟨rep, dep, h⟩ := h
  have h_closed := h.stable_closed ; rw [h_explore_all] at h_closed
  exact ShardedMapUSize.mem_iff_isSome_get?.mpr (h_closed.isSome_of_reachable h.log_invs h_view hs)

theorem MapReduceSearchContextLocalInvariants.finished_change_visited_pred_in_invs
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}
  {p q : MapReduceQueueItem σₕ σ κ → Prop}
  {lctx : MapReduceSearchContextLocal σ κ σₕ ν T}
  (h_finished : lctx.base.hasFinished = true)
  (lctx_invs : MapReduceSearchContextLocalInvariants sys globalSeen p lctx) :
  MapReduceSearchContextLocalInvariants sys globalSeen q lctx := by
  rcases lctx with ⟨ctx, gen, seen, q⟩ ; rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_finished_violation, h_dj, h_same_dom, h_succ_coll⟩ ; dsimp only at *
  simp [BaseSearchContext.hasFinished] at h_finished
  constructor ; on_goal 1=> constructor
  all_goals dsimp only ; try solve | assumption | grind

theorem MapReduceSearchContextLocalInvariants.progress_by_one_state
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}
  {p q : MapReduceQueueItem σₕ σ κ → Prop}
  {lctx : MapReduceSearchContextLocal σ κ σₕ ν T} {curr : MapReduceQueueItem σₕ σ κ}
  (lctx_invs : MapReduceSearchContextLocalInvariants sys globalSeen p lctx)
  (h_no_violations : (sys.expand curr.state).violations = [])
  (h : ∀ l v, (l, v) ∈ (sys.expand curr.state).succs → ((fp.view v) ∈ globalSeen ∨ (fp.view v) ∈ lctx.seen))
  (hpq : ∀ item, q item ↔ p item ∨ item = curr) :
  MapReduceSearchContextLocalInvariants sys globalSeen q lctx := by
  rcases lctx with ⟨ctx, gen, seen, q⟩ ; rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_finished_violation, h_dj, h_same_dom, h_succ_coll⟩ ; dsimp only at *
  constructor ; on_goal 1=> constructor
  all_goals dsimp only ; try solve | assumption | grind

end Lace
