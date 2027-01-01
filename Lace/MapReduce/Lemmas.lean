module

public import Lace.Core.SearchStats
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

theorem MapReduceSearchContextLocal.initial_invs
  (sys : System σ κ ν)
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards) (completedDepth : Nat) :
  (MapReduceSearchContextLocal.initial (fp := fp) completedDepth).Invariants
    sys globalSeen none (fun _ => False) := by
  constructor <;> simp [MapReduceSearchContextLocal.initial]

variable {sys : System σ κ ν} {opts : SearchOptions}

theorem MapReduceSearchContextMain.Invariants.setExploredAll [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h_not_finished : mctx.base.finished = none)
  (h_empty : mctx.tovisit.isEmpty)
  (h : mctx.Invariants sys opts rep dep) :
  MapReduceSearchContextMain.Invariants sys opts
    { mctx with base := { mctx.base with finished := some (opts.endReason mctx.base.completedDepth) } } rep dep := by
  have h_closed := h.stable_closed ; rw [h_not_finished] at h_closed
  refine { h with
    stable_closed := h_closed.stableClosed_endReason sys (by simp_all) fun x hx => ?_
    termination_sound := .endReason sys
    terminate_empty_queue := fun _ => h_empty }
  -- nothing is on the frontier, so nothing is as deep as it
  have := h.dep_le x hx ; have := h.deepest_tovisit x hx
  simp_all [BaseSearchContext.completedDepth] ; omega

theorem MapReduceSearchContextMain.Invariants.setCancelled [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h_not_finished : mctx.base.finished = none)
  (h : mctx.Invariants sys opts rep dep) :
  MapReduceSearchContextMain.Invariants sys opts
    { mctx with base := { mctx.base with finished := some .cancelled } } rep dep :=
  { h with
    stable_closed := by simpa [StableClosed, h_not_finished] using h.stable_closed
    termination_sound := trivial
    terminate_empty_queue := by simp }

/-- The statistics of the search so far, with the given `depth`. -/
abbrev MapReduceSearchContextMain.stats [MapShard σₕ (LogEntry σₕ) Shard]
    (mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards) (depth : Nat) : SearchStats κ :=
  { mctx.base.stats (LabelTable.zipWith (κ := κ) ActionStat.mk mctx.statesGenerated mctx.distinctStates)
      mctx.tovisitLen mctx.globalSeen.size with depth }

/-- The statistics are sound at any moment. At a normal end nothing is pending, and at the depth bound the
queue is empty. -/
theorem MapReduceSearchContextMain.stats_sound [MapShard σₕ (LogEntry σₕ) Shard]
    {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
    (h : ∃ rep dep, mctx.Invariants sys opts rep dep)
    {depth : Nat} (h_depth : depth = mctx.base.completedDepth ∨
      (mctx.base.finished = none ∧ opts.atBound mctx.base.completedDepth = false) ∧
        depth = mctx.base.currentFrontierDepth) :
    ReportSound σₕ sys opts (mctx.stats depth) ∧
      (mctx.base.finished = some .normal → ∃ reps, (mctx.stats depth).Sound σₕ sys reps []) ∧
      ∀ bound, mctx.base.finished = some (.reachedDepthBound bound) →
        (mctx.stats depth).depth = bound ∧ (mctx.stats depth).queue = 0 := by
  obtain ⟨rep, dep, h⟩ := h
  have h_closed : StableClosed sys opts rep dep (fun x => ∃ item ∈ mctx.tovisit, item.fingerprint = x) depth
      mctx.base.finished := by
    have h_closed := h.stable_closed
    rcases h_depth with rfl | ⟨⟨hf, -⟩, -⟩
    · exact h_closed
    · rw [hf] at h_closed ⊢ ; exact h_closed
  have h_le : depth ≤ mctx.base.currentFrontierDepth ∧ mctx.base.currentFrontierDepth ≤ depth + 1 := by
    unfold BaseSearchContext.completedDepth at h_depth ; omega
  refine StableClosed.stats_sound h_closed h.termination_sound h.log_invs
    (fun _ => ShardedUSize.mem_toList.trans ShardedMapUSize.mem_iff_isSome_get?) ShardedUSize.nodup_toList
    ShardedUSize.length_toList (queue := mctx.tovisit.map (·.fingerprint)) ?_ h.tovisit_nodup ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [BaseSearchContext.stats, h.tovisit_len]
  · exact List.forall_mem_map.mpr fun item hi =>
      ⟨by simp [h.tovisit_rep item hi], h.tovisit_dep item hi ▸ h_le.1⟩
  · intro x hx (hlt : depth < dep x) ; have := h.dep_le x hx
    simpa using h.deepest_tovisit x hx (by omega)
  · intro bound hb ; refine ⟨?_, (h.dep_le_bound bound hb).2⟩ ; rcases h_depth with rfl | ⟨⟨-, h_bound⟩, rfl⟩
    · exact (h.dep_le_bound bound hb).1
    · have := SearchOptions.atBound_eq_false_iff.mp h_bound bound hb
      dsimp only [BaseSearchContext.completedDepth] at this ⊢ ; omega
  · intro hf ; simpa using h.terminate_empty_queue hf

/-- After a normal end, the search has seen all reachable states. -/
theorem MapReduceSearchContextMain.bfs_completeness [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (h : ∃ rep dep, mctx.Invariants sys opts rep dep)
  (h_explore_all : mctx.base.finished = some .normal)
  (h_view : sys.ViewCongruent σₕ) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ mctx.globalSeen := by
  intro s hs ; obtain ⟨rep, dep, h⟩ := h
  have h_closed := h.stable_closed ; rw [h_explore_all] at h_closed
  exact ShardedMapUSize.mem_iff_isSome_get?.mpr (h_closed.isSome_of_reachable h.log_invs h_view hs)

/-- The invariants of a worker also hold for more visited items, provided that it has finished or that
the new items are in transit. -/
theorem MapReduceSearchContextLocal.Invariants.extend
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}
  {inTransit : Option (MapReduceQueueItem σₕ σ κ)}
  {p q : MapReduceQueueItem σₕ σ κ → Prop}
  {lctx : MapReduceSearchContextLocal σ κ σₕ ν T}
  (h : lctx.Invariants sys globalSeen none p)
  (h_le : ∀ item, p item → q item)
  (h_new : lctx.base.finished = none → ∀ item, q item → p item ∨ item ∈ inTransit) :
  lctx.Invariants sys globalSeen inTransit q :=
  { h with
    entries_sound := fun item hi => (h.entries_sound item hi).imp fun src h =>
      h.imp fun _ h => h.imp fun _ h => h.imp_left (h_le src)
    successor_collected := fun hf item hq hne =>
      h.successor_collected hf item ((h_new hf item hq).resolve_right hne) (by simp)
    termination_sound := h.termination_sound.imp_right fun h => h.imp fun item h =>
      h.imp fun _ h => h.imp_left (h_le item) }

end Lace
