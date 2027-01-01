module

public import Lace.Core.Monitor
public import Lace.MapReduce.Merge
public import Lace.MapReduce.Worker
public import Lace.Util.IteratedProd

public section

namespace Lace

-- NOTE: Before the section variables, since `numShards` cannot name a declaration while it names one.
private theorem not_too_small_not_too_large (n : Nat) :
  let t := max 1 (min n 4294967295)
  0 < USize.ofNat t ∧ t < USize.size := by
  apply (fun (p : _ → _) q => And.intro (p q) q)
  · intro h ; simp [USize.lt_ofNat_iff h]; omega
  · cases USize.size_eq <;> rename_i h <;> rw [h] <;> omega

/-- The number of shards of the parallel search's seen set: the number of sub-tasks, between 1 and
`2³² - 1`. -/
def ParallelConfig.numShards (cfg : ParallelConfig) : PosUSize :=
  ⟨USize.ofNat (max 1 (min cfg.numSubTasks 4294967295)), (not_too_small_not_too_large cfg.numSubTasks).1⟩

variable {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ) Shard] {numShards : PosUSize}

/-- Merge a worker's outcome and found states into the main context's. -/
@[inline]
def BaseSearchContext.mergeWorker (acc : BaseSearchContext σₕ ν) (lctx : MapReduceSearchContextLocal σ κ σₕ ν T) :
    BaseSearchContext σₕ ν :=
  acc.merge lctx.base

/-- Merge the workers' results into the main context: their outcomes and found states into the
base context, the transitions they generated into its `statesGenerated`, and their new states into
the frontier, the seen set and the log (`mergeLayer`), which counts the distinct states. -/
def MapReduceSearchContextMain.mergeWithLocalOnes
  (mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards)
  {preds : List (MapReduceQueueItem σₕ σ κ → Prop)}
  {p : (MapReduceQueueItem σₕ σ κ → Prop) → MapReduceSearchContextLocal σ κ σₕ ν T → Prop}
  (lctxs : IteratedProd (preds.map fun P => Subtype (p P))) :
  MapReduceSearchContextMain σ κ σₕ ν T Shard numShards :=
  let workers := IteratedProd.subtypesToList lctxs
  -- CHECK Will unzipping `workers` first be better?
  let mbase := workers.foldl (init := mctx.base) BaseSearchContext.mergeWorker
  let statesGenerated := workers.foldl (init := mctx.statesGenerated) (addLabelCountsOf (κ := κ) (·.statesGenerated))
  MapReduceSearchContextMain.mergeLayer { mctx with base := mbase, statesGenerated } (workers.map (·.queue))

/-- Count the initial states while building their items in input order. Each item carries its
fingerprint and an `init` entry recording its position in `initStates`. -/
@[expose] def initialMapReduceQueueItems (initStates : List σ) : Nat × List (MapReduceQueueItem σₕ σ κ) :=
  Lace.List.foldlIdxWithLengthReturned
    (f := fun i items s => items.push (.init (fp.view s) s (.init i)))
    (init := #[]) (final := fun len items => (len, items.toList)) initStates

theorem initialMapReduceQueueItems_eq_mapIdx (initStates : List σ) :
    initialMapReduceQueueItems (κ := κ) initStates =
      (initStates.length, initStates.mapIdx fun i s => .init (fp.view s) s (.init i)) := by
  rw [initialMapReduceQueueItems, Lace.List.foldlIdxWithLengthReturned_eq_foldlIdx,
    List.foldlIdx_eq_foldl_zipIdx]
  simp [List.foldl_push_eq_append, List.mapIdx_eq_zipIdx_map]

/-- The main context before any state is processed: the initial states merged as round 0, into an
empty seen set, so that each kept item and the seen set share its entry. -/
@[expose] def MapReduceSearchContextMain.initial (initStates : List σ) :
    MapReduceSearchContextMain σ κ σₕ ν T Shard numShards :=
  let (len, items) := initialMapReduceQueueItems (κ := κ) initStates
  MapReduceSearchContextMain.mergeLayer
    ⟨BaseSearchContext.initial len, LabelTable.replicate (κ := κ) 0, LabelTable.replicate (κ := κ) 0,
      0, [], ShardedUSize.empty⟩ [items]

/-- Merging the initial items into an empty context puts one representative of each initial
fingerprint on the frontier at depth zero. -/
theorem MapReduceSearchContextMain.Invariants.of_mergeLayer_initialMapReduceQueueItems
    {sys : System σ κ ν} {opts : SearchOptions}
    (m0 : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards)
    (h_tv : m0.tovisit = []) (h_len : m0.tovisitLen = 0)
    (h_gs : ∀ x, x ∉ m0.globalSeen) (h_fin : m0.base.finished = none) (h_depth : m0.base.currentFrontierDepth = 0) :
    ∃ rep dep, (m0.mergeLayer [(initialMapReduceQueueItems sys.initStates).2]).Invariants sys opts rep dep := by
  obtain ⟨h_base, h_tvl, hd⟩ := m0.mergeLayer_description [(initialMapReduceQueueItems sys.initStates).2]
  replace hd := DedupFoldDescription.ofDedupFoldDescriptionWithAcc hd h_tv
    (fun x => ShardedMapUSize.not_mem_iff_get?_none.mp (h_gs x))
  have h_seen := hd.isSome_iff (key' := MapReduceQueueItem.fingerprint) (fun _ _ => rfl)
  generalize m0.mergeLayer [(initialMapReduceQueueItems sys.initStates).2] = res at *
  rcases res with ⟨base, generated, dist, len, tovisit, seen⟩
  obtain ⟨pfx, h_pfx, h_nodup, h_cov, h_inQ, h_content⟩ := hd
  simp [initialMapReduceQueueItems_eq_mapIdx] at h_pfx h_cov h_inQ h_content
  simp only [h_tv, h_len, List.length_nil, Nat.add_zero, Nat.zero_add] at h_tvl
  dsimp only at h_base h_seen ; subst_vars
  let rep (a : σₕ) := (seen.get? a).bind fun
    | .init j => sys.initStates[j]?
    | .step .. => none
  exists rep, fun _ => 0 ; dsimp [rep]
  constructor
  on_goal 1=> constructor
  all_goals (try simp [h_fin, h_depth, BaseSearchContext.completedDepth, TerminationSound, StableClosed,
    Option.bind_eq_some_iff]) ; try grind
  · intro x ; cases ShardedMapUSize.get? seen x <;> simp
  · intro x i hx
    obtain ⟨a, ha, -, he⟩ := (h_content _ _).mp hx ; obtain ⟨j, hj, rfl⟩ := h_inQ a ha
    cases he ; simp [hx, hj]
  · intro s hs ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact (h_seen _).mpr (List.mem_map.mpr (h_cov _ i hi rfl))
  · intro item hitem ; obtain ⟨j, hj, rfl⟩ := h_inQ item hitem
    exact ⟨_, (h_content _ _).mpr ⟨_, hitem, rfl, rfl⟩, by simp [hj]⟩
  · intro x hx ; exact List.mem_map.mp ((h_seen x).mp (Option.isSome_of_isSome_bind hx))
  · intro x s hx hnp ; simp [Option.bind_eq_some_iff, h_content] at hx ; grind    -- all are still in the frontier

theorem MapReduceSearchContextMain.initial_invs
    (sys : System σ κ ν) {opts : SearchOptions} :
    ∃ rep dep, (MapReduceSearchContextMain.initial (fp := fp) (Shard := Shard) (T := T)
      (numShards := numShards) sys.initStates).Invariants sys opts rep dep := by
  unfold MapReduceSearchContextMain.initial
  apply MapReduceSearchContextMain.Invariants.of_mergeLayer_initialMapReduceQueueItems <;> try rfl
  intro x ; exact ShardedUSize.not_mem_empty

-- FIXME: Later make this update of `depth` a reusable definition

/-- The merge of a round finishes the search only with a violation of a state that a worker has processed. -/
theorem MapReduceSearchContextMain.mergeWithLocalOnes_finished_violation
  {sys : System σ κ ν}
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (h_not_finished : mctx.base.finished = none)
  {preds : List (MapReduceQueueItem σₕ σ κ → Prop)}
  (lctxs : IteratedProd (preds.map fun P => LawfulMapReduceSearchContextLocal (κ := κ) sys mctx.globalSeen P)) :
  let mctx' := MapReduceSearchContextMain.mergeWithLocalOnes
    ⟨{ mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 }, mctx.statesGenerated,
      mctx.distinctStates, 0, [], mctx.globalSeen⟩ lctxs
  mctx'.base.finished = none ∨ ∃ P ∈ preds, ∃ item v, P item ∧
    mctx'.base.finished = some (.foundViolation item.fingerprint v) ∧ v ∈ (sys.expand item.state).violations := by
  dsimp only [mergeWithLocalOnes] ; rw [(mergeLayer_description _ _).1]
  have h := BaseSearchContext.merge_foldl_finished (P := fun f => f = none ∨ ∃ P ∈ preds, ∃ item v, P item ∧
      f = some (.foundViolation item.fingerprint v) ∧ v ∈ (sys.expand item.state).violations)
    (acc := { mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 })
    (ctxs := (IteratedProd.subtypesToList lctxs).map (·.base)) (.inl h_not_finished) (by
      obtain ⟨h_length, h_local⟩ := IteratedProd.externalize_proofs lctxs
      rw [← List.map_snd_zip (Nat.le_of_eq h_length)]
      simp only [List.mem_map] ; rintro _ ⟨_, ⟨⟨P, lctx⟩, h_zip, rfl⟩, rfl⟩
      exact (h_local _ _ h_zip).termination_sound.imp_right fun h => ⟨P, (List.of_mem_zip h_zip).1, h⟩)
  rw [List.foldl_map] at h ; exact h

/-- Merging the workers' results preserves the main context's invariants. Each new representative
comes from a transition of a state on the old frontier. -/
theorem MapReduceSearchContextMain.mergeWithLocalOnes_preserves_invs
  {sys : System σ κ ν} {opts : SearchOptions}
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (h_not_finished : mctx.base.finished = none) (h_nonempty : ¬ mctx.tovisit.isEmpty)
  (h_mctx : ∃ rep dep, mctx.Invariants sys opts rep dep)
  {numSplits chunkSize numLarge : Nat}
  (lctxs :
    let preds := (ListSplit.splitList numSplits chunkSize numLarge mctx.tovisit).map fun a item => item ∈ a
    IteratedProd (preds.map fun P => LawfulMapReduceSearchContextLocal (κ := κ)
      (sys.layer (opts.atBound mctx.base.currentFrontierDepth))
      mctx.globalSeen P)) :
  let mctx' := MapReduceSearchContextMain.mergeWithLocalOnes
    ⟨{ mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 }, mctx.statesGenerated,
      mctx.distinctStates, 0, [], mctx.globalSeen⟩ lctxs
  ∃ rep dep, mctx'.Invariants sys opts rep dep := by
  have h_violation := mergeWithLocalOnes_finished_violation h_not_finished lctxs
  obtain ⟨rep, dep, hctx⟩ := h_mctx
  have h_closed := hctx.stable_closed ; rw [h_not_finished] at h_closed
  let workers := IteratedProd.subtypesToList lctxs
  let ctx' : BaseSearchContext σₕ ν :=
    { mctx.base with currentFrontierDepth := mctx.base.currentFrontierDepth + 1 }
  obtain ⟨h_length, h_local⟩ : workers.length = _ ∧ _ := IteratedProd.externalize_proofs lctxs
  -- the workers have processed items of the old frontier only
  have h_chunk : ∀ P ∈ (ListSplit.splitList numSplits chunkSize numLarge mctx.tovisit).map (fun a item => item ∈ a),
      ∀ item, P item → item ∈ mctx.tovisit := by
    intro P hP item hi ; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hP
    exact (ListSplit.splitList_mem_iff numSplits chunkSize numLarge mctx.tovisit item).mp ⟨a, ha, hi⟩
  have h_workers : ∀ lctx ∈ workers, ∃ P, (∀ item, P item → item ∈ mctx.tovisit) ∧
      lctx.Invariants (sys.layer (opts.atBound mctx.base.currentFrontierDepth)) mctx.globalSeen none P := by
    intro lctx h_in
    rw [← List.map_snd_zip (Nat.le_of_eq h_length)] at h_in
    obtain ⟨⟨P, lctx⟩, h_zip, rfl⟩ := List.mem_map.mp h_in
    exact ⟨P, h_chunk P (List.of_mem_zip h_zip).1, h_local _ _ h_zip⟩
  -- if no worker has found a violation, the workers have closed the old frontier
  have h_frontier : (∀ lctx ∈ workers, lctx.base.finished = none) → ∀ item ∈ mctx.tovisit,
      (sys.visitAt opts mctx.base.currentFrontierDepth item.state).violations = [] ∧
      ∀ l v, (l, v) ∈ (sys.visitAt opts mctx.base.currentFrontierDepth item.state).succs →
        fp.view v ∈ mctx.globalSeen ∨ ∃ lctx ∈ workers, ∃ it ∈ lctx.queue, it.fingerprint = fp.view v := by
    intro h_unfinished item hitem
    obtain ⟨a, ha, hia⟩ := ListSplit.splitList_mem numSplits chunkSize numLarge mctx.tovisit item hitem
    replace ha := List.mem_map_of_mem (f := fun a item => item ∈ a) ha
    rw [← List.map_fst_zip (Nat.le_of_eq h_length.symm)] at ha
    obtain ⟨⟨P, lctx⟩, h_zip, hP⟩ := List.mem_map.mp ha ; dsimp only at hP ; subst hP
    have h_inv := h_local _ _ h_zip ; have h_in := (List.of_mem_zip h_zip).2
    obtain ⟨hv, hs⟩ := h_inv.successor_collected (h_unfinished lctx h_in) item hia (by simp)
    exact ⟨hv, fun l v h => (hs l v h).imp_right fun h => ⟨lctx, h_in, (h_inv.tovisit_seen_same_domain _).mp h⟩⟩
  obtain ⟨h_finished, h_depth⟩ := BaseSearchContext.merge_foldl_description ctx' (workers.map (·.base))
  rw [List.foldl_map] at h_finished h_depth
  have h_completed : (workers.foldl BaseSearchContext.mergeWorker ctx').completedDepth =
      mctx.base.currentFrontierDepth := congrArg (· - 1) h_depth
  obtain ⟨h_base', h_tvl, ⟨pfx, h_pfx, h_nodup, h_cov, h_inQ, h_content⟩⟩ :=
    mergeLayer_description ⟨workers.foldl BaseSearchContext.mergeWorker ctx',
      workers.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) mctx.statesGenerated, mctx.distinctStates, 0, [], mctx.globalSeen⟩
      (workers.map (·.queue))
  dsimp only [mergeWithLocalOnes] at h_violation ⊢
  generalize mergeLayer ⟨workers.foldl BaseSearchContext.mergeWorker ctx',
    workers.foldl (addLabelCountsOf (κ := κ) (·.statesGenerated)) mctx.statesGenerated, mctx.distinctStates, 0, [], mctx.globalSeen⟩
    (workers.map (·.queue)) = res at *
  rcases res with ⟨base', generated', dist', len', tovisit', seen'⟩
  dsimp only at h_base' h_pfx h_content h_inQ h_cov
  simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at h_tvl
  subst h_base' ; simp only [List.map_id, List.append_nil] at h_pfx ; subst tovisit'
  simp only [List.mem_flatten, List.mem_map] at h_inQ h_cov
  -- the log now has what the workers have found, beside what it had
  have h_seen : ∀ x, x ∈ mctx.globalSeen ∨ (∃ lctx ∈ workers, ∃ it ∈ lctx.queue, it.fingerprint = x) →
      (seen'.get? x).isSome := by
    intro x hx ; rw [Option.isSome_iff_exists]
    cases h : mctx.globalSeen.get? x with
    | some e => exact ⟨e, (h_content _ _).mpr (.inl h)⟩
    | none =>
      obtain ⟨lctx, h_in, it, hit, rfl⟩ := hx.resolve_left (ShardedMapUSize.not_mem_iff_get?_none.mpr h)
      obtain ⟨item, hi, heq⟩ := h_cov it ⟨_, ⟨lctx, h_in, rfl⟩, hit⟩ h
      exact ⟨_, (h_content _ _).mpr (.inr (List.mem_map.mpr ⟨item, hi, by rw [heq]⟩))⟩
  -- each kept item is new, is a transition from the old frontier, and has its fingerprint
  have h_items : ∀ item ∈ pfx, mctx.globalSeen.get? item.fingerprint = none ∧
      fp.view item.state = item.fingerprint ∧ opts.atBound mctx.base.currentFrontierDepth = false ∧ ∃ p l i sp,
      item.entry = .step p i ∧ rep p = some sp ∧ dep p = mctx.base.currentFrontierDepth ∧
      (sys.expand sp).succs[i]? = some (l, item.state) := by
    intro item hitem
    obtain ⟨⟨_, ⟨lctx, h_in, rfl⟩, h_q⟩, h_new⟩ := h_inQ item hitem
    obtain ⟨P, h_P, h_inv⟩ := h_workers lctx h_in
    obtain ⟨src, l, i, h_src, hi, he⟩ := h_inv.entries_sound item h_q ; replace h_src := h_P src h_src
    obtain ⟨h_bound, hi⟩ := sys.getElem?_visit_succs hi
    exact ⟨h_new, (congrArg (·.fingerprint) he).symm, h_bound, src.fingerprint, l, i, src.state, congrArg (·.entry) he,
      hctx.tovisit_rep src h_src, hctx.tovisit_dep src h_src, hi⟩
  have h_look : ∀ x, (∀ item ∈ pfx, item.fingerprint ≠ x) → seen'.get? x = mctx.globalSeen.get? x := by
    intro x hx ; apply Option.ext ; intro v
    rw [h_content] ; simp only [List.mem_map, Prod.mk.injEq, or_iff_left_iff_imp]
    rintro ⟨item, hitem, rfl, -⟩ ; exact absurd rfl (hx item hitem)
  obtain ⟨rep', dep', hinv, hitems, hmono⟩ := hctx.log_invs.update_layer sys pfx h_nodup
    (fun item hi => (h_items item hi).1) (fun item hi => (h_items item hi).2.1)
    (fun item hi => (h_items item hi).2.2.2)
    (look' := ShardedMapUSize.get? seen')
    (fun item hi => (h_content _ _).mpr (.inr (List.mem_map_of_mem hi))) h_look
  -- the representatives beside those of the new frontier are the old ones
  have h_old : ∀ x s, rep' x = some s → (∀ item ∈ pfx, item.fingerprint ≠ x) → rep x = some s := by
    intro x s hs hx
    have h : (rep x).isSome := by
      rw [← hctx.log_invs.rep_isSome_iff, ← h_look x hx, hinv.rep_isSome_iff, hs] ; rfl
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp h
    rw [hs', ← (hmono x s' hs').1, hs]
  have h_dep_le : ∀ x, (rep' x).isSome → dep' x ≤ mctx.base.currentFrontierDepth + 1 ∧
      (dep' x = mctx.base.currentFrontierDepth + 1 → ∃ item ∈ pfx, item.fingerprint = x) := by
    intro x hx ; obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hx
    have := h_old x s hs ; have := hmono x s ; have := hctx.dep_le x ; grind
  have h_bound : ∀ bound, opts.maxDepth = some bound → mctx.base.currentFrontierDepth ≤ bound ∧
      ∀ x, (rep' x).isSome → dep' x ≤ bound := by
    intro bound hb ; have h_dep_bound := (hctx.dep_le_bound bound hb).2
    obtain ⟨item, hi⟩ := List.exists_mem_of_ne_nil _ (by simpa using h_nonempty)
    refine ⟨hctx.tovisit_dep item hi ▸ h_dep_bound _ (by simp [hctx.tovisit_rep item hi]), fun x hx => ?_⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hx
    have := h_old x s hs ; have := hmono x s ; have := h_dep_bound x
    grind [SearchOptions.atBound_eq_false_iff]
  refine ⟨rep', dep', {
    log_invs := hinv
    tovisit_rep := fun item hi => (hitems item hi).1
    tovisit_dep := fun item hi => (hitems item hi).2.trans h_depth.symm
    tovisit_nodup := h_nodup
    tovisit_len := h_tvl
    dep_le := fun x hx => Nat.le_trans (h_dep_le x hx).1 (Nat.le_of_eq h_depth.symm)
    deepest_tovisit := fun x hx hd => (h_dep_le x hx).2 (hd.trans h_depth)
    dep_le_bound := fun bound hb => h_completed.symm ▸ h_bound bound hb
    stable_closed := ?_
    termination_sound := by
      rcases h_violation with hf | ⟨P, hP, item, v, hi, hf, hv⟩ <;> dsimp only <;> rw [hf]
      · trivial
      · exact ⟨_, (hmono _ _ (hctx.tovisit_rep item (h_chunk P hP item hi))).1, sys.visit_violations_subset _ hv⟩
    terminate_empty_queue := by
      intro h
      rcases h_violation with hf | ⟨_, _, _, _, _, hf, _⟩ <;> cases hf.symm.trans h }⟩
  -- what was closed before the round stays so
  replace h_closed := h_closed.extend sys (P' := fun x => (∀ item ∈ pfx, item.fingerprint ≠ x) ∧
    ¬ ∃ item ∈ mctx.tovisit, item.fingerprint = x) (opts' := opts) hmono fun x s hs hx =>
      ⟨h_old x s hs hx.1, hx.2, rfl⟩
  dsimp only ; rcases h_violation with h_fin | ⟨P, hP, src, v, h_src, h_fin, -⟩ <;> rw [h_fin, h_completed]
  · -- the round is complete, and has closed the old frontier too
    have h_unfinished : ∀ lctx ∈ workers, lctx.base.finished = none := by
      have h := h_finished.symm.trans h_fin
      simp only [ctx', h_not_finished, Option.none_or, List.find?_map, Option.bind_map, Function.comp_def] at h
      cases h_find : workers.find? (fun lctx => lctx.base.hasFinished) <;>
        grind only [Option.bind_none, Option.bind_some, List.find?_eq_none, List.find?_some,
          BaseSearchContext.hasFinished, Option.isSome_iff_ne_none]
    intro x s hs hx
    replace hx : ∀ item ∈ pfx, item.fingerprint ≠ x := fun item hi heq => hx ⟨item, hi, heq⟩
    by_cases h : ∃ item ∈ mctx.tovisit, item.fingerprint = x
    · obtain ⟨item, hitem, rfl⟩ := h
      have h_rep := hctx.tovisit_rep item hitem
      obtain rfl := Option.some.inj (h_rep.symm.trans (h_old _ s hs hx))
      obtain ⟨hv, hsucc⟩ := h_frontier h_unfinished item hitem
      rw [(hmono _ _ h_rep).2, hctx.tovisit_dep item hitem]
      refine ⟨hv, fun l v hlv => ?_⟩
      have h1 : (rep' (fp.view v)).isSome := by
        rw [← hinv.rep_isSome_iff] ; exact h_seen _ (hsucc l v hlv)
      exact ⟨h1, (h_dep_le _ h1).1⟩
    · exact h_closed x s hs ⟨hx, h⟩
  · -- a worker has found a violation in the old frontier, and all states less deep were closed before
    replace h_src := h_chunk P hP src h_src
    refine ⟨(hmono _ _ (hctx.tovisit_rep src h_src)).2.trans (hctx.tovisit_dep src h_src),
      h_closed.extend sys (fun _ _ h => ⟨h, rfl⟩) fun y t hy hlt => ⟨hy, ⟨fun item hi heq => ?_,
        fun ⟨item, hi, heq⟩ => ?_⟩, (SearchOptions.atBound_eq_false_iff.mpr fun bound hb => ?_).symm⟩⟩
    · subst heq ; have := (hitems item hi).2 ; omega
    · subst heq ; have := (hmono _ _ (hctx.tovisit_rep item hi)).2 ; have := hctx.tovisit_dep item hi ; omega
    · exact Nat.lt_of_lt_of_le hlt (h_bound bound hb).1

/-- `mctx` marked as cancelled, unless it has finished already. -/
def LawfulMapReduceSearchContextMain.setCancelled
  {sys : System σ κ ν} {opts : SearchOptions}
  (mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := numShards) sys opts) :
  { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := numShards) sys opts //
    mctx.val.base.finished.isSome } :=
  if h_finished : mctx.val.base.finished.isSome then ⟨mctx, h_finished⟩ else
  ⟨⟨{ mctx.val with base := { mctx.val.base with finished := some .cancelled } },
    mctx.property.imp fun _ h => h.imp fun _ h => h.setCancelled (by simpa using h_finished)⟩,
    rfl⟩

/-- The search loop of `breadthFirstSearchParallel`, from `mctx`. It returns only once the search
has finished, so the context it returns records why. -/
def breadthFirstSearchParallel.loop {m : Type → Type}
  [Monad m] [MonadTaskSpawn m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (sys : System σ κ ν)
  (opts : SearchOptions)
  (parallelCfg : ParallelConfig)
  [monitor : Monitor κ m (ReportSound σₕ sys opts)]
  (mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards) sys opts)
  (lastUpdateTime : Nat) :
  m { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards)
        sys opts // mctx.val.base.finished.isSome } := do
  if h_finished : mctx.val.base.finished.isSome then
    return ⟨mctx, h_finished⟩
  else
    let mctxVal := mctx.val
    have h_not_finished : mctxVal.base.finished = none := by simpa using h_finished
    let base := mctxVal.base
    let tovisitLen := mctxVal.tovisitLen
    let tovisit := mctxVal.tovisit
    let globalSeen := mctxVal.globalSeen
    let statesGenerated := mctxVal.statesGenerated
    let distinctStates := mctxVal.distinctStates
    -- Check if the frontier is empty
    if h_empty : tovisit.isEmpty then
      return ⟨Subtype.mk ⟨{ base with finished := some (opts.endReason base.completedDepth) }, statesGenerated,
          distinctStates, tovisitLen, tovisit, globalSeen⟩
        (mctx.property.imp fun _ h => h.imp fun _ h => h.setExploredAll h_not_finished h_empty), rfl⟩
    else
      -- FIXME: Need to add a proper sequential fallback if the frontier is too small
      -- Split the queue into sub-lists; fall back to 1 split (sequential) if frontier is too small
      let numSplits := if tovisitLen < parallelCfg.thresholdToParallel then 1
                       else max 1 parallelCfg.numSubTasks
      let chunkSize := tovisitLen / numSplits
      let numLarge := tovisitLen % numSplits
      let splitLists := ListSplit.splitList numSplits chunkSize numLarge tovisit
      let completedDepth := base.completedDepth
      let atBound := opts.atBound base.currentFrontierDepth
      -- Map step: spawn parallel tasks
      -- **CAVEAT**: The call to `IO.asTask` **SHOULD NOT** be put in this procedure,
      -- as that might cause parallelism to vanish!!! Instead, the call should be defined
      -- in some other file.
      let tasks ← IteratedProd.taskSplit splitLists fun subList _ =>
        LawfulMapReduceSearchContextLocal.bfsBigStep sys atBound globalSeen completedDepth subList
      -- Functions on an `IteratedProd` walk its index list at run time, passing each element to
      -- their callback. Indexed by `splitLists`, the tasks would make the main thread keep the
      -- whole frontier alive until the merge below, and free it there. Index them by the
      -- predicates `(· ∈ chunk)` instead, which are erased: then each task holds the last
      -- reference to its chunk and frees it. The cast does nothing at run time.
      let preds := splitLists.map fun a item => item ∈ a
      let tasks : IteratedProd (preds.map fun P =>
          MonadTaskSpawn.Handle m (LawfulMapReduceSearchContextLocal (sys.layer atBound) globalSeen P)) := by
        simp only [preds, List.map_map] ; exact tasks
      let results ← IteratedProd.mapM (as := preds)
        (T₂ := (fun P => LawfulMapReduceSearchContextLocal (sys.layer atBound) globalSeen P))
        MonadTaskSpawn.await tasks
      -- CHECK Ideally, `tovisit` should not be involved in any computational part from this point on
      -- Reduce step
      let mctxValForMerge : MapReduceSearchContextMain σ κ σₕ ν T Shard parallelCfg.numShards :=
        { base := { base with currentFrontierDepth := base.currentFrontierDepth + 1 },
          statesGenerated, distinctStates,
          tovisitLen := 0, tovisit := [], globalSeen := globalSeen }
      let mctxVal' := mctxValForMerge.mergeWithLocalOnes (preds := preds) results
      have h_mctx' := MapReduceSearchContextMain.mergeWithLocalOnes_preserves_invs h_not_finished h_empty mctx.property results
      match heq : mctxVal' with
      | ⟨base', statesGenerated', distinctStates', tovisitLen', tovisit', globalSeen'⟩ =>
        trySetViolationFound (monitor := monitor) base'
        -- The merge preserves the invariants (`h_mctx'`)
        let mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards)
            sys opts := Subtype.mk ⟨base', statesGenerated', distinctStates', tovisitLen', tovisit', globalSeen'⟩ (heq.symm ▸ h_mctx')
        -- Update progress on every diameter change, unless the search has ended or is at its depth bound
        if h_running : base'.finished.isNone ∧ opts.atBound base'.completedDepth = false then
          monitor.onProgress (mctx.val.stats base'.currentFrontierDepth)
            (MapReduceSearchContextMain.stats_sound mctx.property (.inr ⟨by simpa using h_running, rfl⟩)).1
        -- Check for cancellation at most once per second
        let newtime? ← checkCancellationWithoutPeriodicUpdate (monitor := monitor) lastUpdateTime 1000
        match newtime? with
        | .updateTime t => breadthFirstSearchParallel.loop sys opts parallelCfg mctx t
        | .searchCancelled => return mctx.setCancelled
        | .noUpdate => breadthFirstSearchParallel.loop sys opts parallelCfg mctx lastUpdateTime
partial_fixpoint

def breadthFirstSearchParallel {m : Type → Type}
  [Monad m] [MonadTaskSpawn m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (sys : System σ κ ν)
  (parallelCfg : ParallelConfig)
  (opts : SearchOptions)
  [monitor : Monitor κ m (ReportSound σₕ sys opts)] :
  m { mctx : LawfulMapReduceSearchContextMain (fp := fp) (Shard := Shard) (numShards := parallelCfg.numShards)
        sys opts // mctx.val.base.finished.isSome } := do
  let res ← breadthFirstSearchParallel.loop (fp := fp) sys opts parallelCfg
    (Subtype.mk (MapReduceSearchContextMain.initial sys.initStates)
      (MapReduceSearchContextMain.initial_invs sys)) 0
  -- Final update to ensure stats reflect finished state, with the depth of the last frontier
  -- explored rather than of the next one.
  monitor.onProgress (res.val.val.stats res.val.val.base.completedDepth)
    (MapReduceSearchContextMain.stats_sound res.val.property (.inl rfl)).1
  return res

end Lace
