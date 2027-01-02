module

public import Lace.MapReduce.Lemmas

public section

namespace Lace

attribute [local grind =] ShardedUSize.contains_iff_mem

variable {σ κ σₕ ν ρ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ) Shard] {numShards : PosUSize}
  [Enumerable ρ (κ × σ)]

@[inline]
def MapReduceSearchContextLocal.hasFinished (lctx : MapReduceSearchContextLocal σ κ σₕ ν T) : Bool :=
  lctx.base.hasFinished

section

variable (globalSeen : MapReduceGlobalSeen σₕ Shard numShards)

-- FIXME: The logic of `tryExploreNeighbor`, `processSuccessors`, and `processState`
-- seems very similar to the sequential processing logic. We should try to unify them

/-- Process a single neighbor in the local context: the `idx`-th successor of the state with
fingerprint `fpSt`. `globalSeen` is the main context's seen set, used to check if a state is
already globally seen. The new item carries its log entry, so that the merge of the round keeps
the entry together with the state. The worker counts the transition only, not the neighbor as a
distinct state even when it is new to the worker: other workers may find it in the same round, so
the merge counts it (`mergeShard`). -/
@[inline]
def MapReduceSearchContextLocal.tryExploreNeighbor
  (fpSt : σₕ) (idx : Nat)
  (lctx : MapReduceSearchContextLocal σ κ σₕ ν T)
  (label : κ) (succ : σ) : MapReduceSearchContextLocal σ κ σₕ ν T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let generated := LabelTable.modify label (· + 1) generated
  let fingerprint := fp.view succ
  if globalSeen.contains fingerprint || seen.contains fingerprint then
    ⟨ctx, generated, seen, q⟩
  else
    ⟨ctx, generated, seen.insert fingerprint, .step fingerprint succ (.step fpSt idx) label :: q⟩

/-- Process all successors of a state in the local context, recording their indices, and count them. -/
@[inline]
def MapReduceSearchContextLocal.processSuccessors
  (fpSt : σₕ)
  (successors : ρ)
  (lctx : MapReduceSearchContextLocal σ κ σₕ ν T) : MapReduceSearchContextLocal σ κ σₕ ν T :=
  successors |> Enumerable.foldlIdx (init := lctx)
    (f := fun i current_lctx (label, postState) =>
      MapReduceSearchContextLocal.tryExploreNeighbor globalSeen fpSt i current_lctx label postState)
    (finish := fun numSuccessors ⟨ctx, generated, seen, q⟩ =>
      ⟨{ ctx with statesFound := ctx.statesFound + numSuccessors }, generated, seen, q⟩)

/-- Process a single state: check violations via BaseSearchContext.processState,
    then process successors if no early termination. -/
def MapReduceSearchContextLocal.processState
  (fpSt : σₕ)
  (ex : Expansion κ σ ν ρ)
  (lctx : MapReduceSearchContextLocal σ κ σₕ ν T) : MapReduceSearchContextLocal σ κ σₕ ν T :=
  let ⟨ctx, generated, seen, q⟩ := lctx
  let (ctx', outcomesOpt) := ctx.processState fpSt ex
  match outcomesOpt with
  | none => ⟨ctx', generated, seen, q⟩
  | some successfulTransitions =>
    MapReduceSearchContextLocal.processSuccessors globalSeen fpSt successfulTransitions
      ⟨ctx', generated, seen, q⟩

end

section

-- FIXME: The proofs are also very similar to the sequential one

-- In the proofs about the workers `sys` is a `System.layer`, so its successors are a list.
variable {sys : System σ κ ν}
  {lctx : MapReduceSearchContextLocal σ κ σₕ ν T}
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}

/-- A worker processes a state as `System.visit` gives it, that is, with the transitions as a list. -/
theorem MapReduceSearchContextLocal.processState_visit {sys : System σ κ ν ρ} {atBound : Bool}
  {fpSt : σₕ} {curr : σ} :
  (if atBound then lctx.processState globalSeen fpSt (sys.expandAtBound curr)
    else lctx.processState globalSeen fpSt (sys.expand curr)) =
    lctx.processState globalSeen fpSt (sys.visit atBound curr) := by
  cases atBound
  · simp only [processState, BaseSearchContext.processState, processSuccessors, Enumerable.foldlIdx_eq,
      System.visit, Bool.false_eq_true, ite_false]
    cases (sys.expand curr).violations <;> rfl
  · rfl

omit sys in
theorem MapReduceSearchContextLocal.processSuccessors_successors_collected
  {fpSt} {succs : List (κ × σ)} :
  letI res := lctx.processSuccessors globalSeen fpSt succs
  ∀ l v, (l, v) ∈ succs ∨ fp.view v ∈ globalSeen ∨ fp.view v ∈ lctx.seen →
    fp.view v ∈ globalSeen ∨ fp.view v ∈ res.seen := by
  unfold MapReduceSearchContextLocal.processSuccessors ; dsimp only ; rw [Enumerable.foldlIdx_eq]
  dsimp only [Enumerable.toList]
  generalize 0 = start
  induction succs generalizing lctx start with
  | nil => simp
  | cons x succs ih =>
    rcases x with ⟨label, postState⟩ ; dsimp [List.foldlIdx]
    intro l v hv
    apply ih _ l v
    fun_cases MapReduceSearchContextLocal.tryExploreNeighbor <;> dsimp only at * <;> grind

/-- Exploring the successors of the item in transit finishes with it, provided that its state has no violations. -/
theorem MapReduceSearchContextLocal.processSuccessors_preserves_invs
  {visited : MapReduceQueueItem σₕ σ κ → Prop} {item : MapReduceQueueItem σₕ σ κ}
  (h_visited : visited item)
  (h_no_violations : (sys.expand item.state).violations = [])
  (h : lctx.Invariants sys globalSeen (some item) visited) :
  (lctx.processSuccessors globalSeen item.fingerprint (sys.expand item.state).succs).Invariants
    sys globalSeen none visited := by
  suffices h : (lctx.processSuccessors globalSeen item.fingerprint (sys.expand item.state).succs).Invariants
      sys globalSeen (some item) visited by
    refine { h with successor_collected := fun hf it hit _ => ?_ }
    by_cases heq : it = item
    · subst it ; exact ⟨h_no_violations, fun l v h => processSuccessors_successors_collected l v (.inl h)⟩
    · exact h.successor_collected hf it hit (by simpa using Ne.symm heq)
  unfold processSuccessors ; dsimp only
  rw [Enumerable.foldlIdx_eq, List.foldlIdx_eq_foldl_zipIdx, ← List.foldl_attach]
  generalize (sys.expand item.state).succs.zipIdx.attach = succs
  induction succs generalizing lctx with
  | nil => exact { h with }
  | cons x succs ih =>
    rcases x with ⟨⟨⟨label, succ⟩, idx⟩, hmem⟩
    dsimp [List.foldl] ; apply ih
    fun_cases tryExploreNeighbor
    · exact { h with }    -- `h` is not affected by the changed field
    · rename_i ctx generated seen q generated' fingerprint h_not_seen ; subst fingerprint
      rcases h with ⟨h_entries, h_dj, h_same_dom, h_succ_coll, h_term⟩ ; dsimp only at *
      simp at h_not_seen
      refine ⟨fun it hi => ?_, ?_, ?_, ?_, h_term⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨item, label, idx, h_visited, by grind [List.mem_zipIdx_iff_getElem?], rfl⟩
        · exact h_entries it hi
      all_goals clear h_entries ih ; (try simp) ; grind

/-- Processing the state of `item` makes it a visited one. -/
theorem MapReduceSearchContextLocal.processState_preserves_invs
  {visited : MapReduceQueueItem σₕ σ κ → Prop}
  (item : MapReduceQueueItem σₕ σ κ)
  (h : lctx.Invariants sys globalSeen none visited) :
  (lctx.processState globalSeen item.fingerprint (sys.expand item.state)).Invariants
    sys globalSeen none (fun x => visited x ∨ x = item) := by
  replace h := h.extend (q := fun x => visited x ∨ x = item) (inTransit := some item) (fun _ => .inl)
    (fun _ x hx => by simpa [eq_comm] using hx)
  rcases lctx with ⟨ctx, generated, seen, q⟩
  dsimp only [processState]
  fun_cases BaseSearchContext.processState item.fingerprint (sys.expand item.state) ctx
  · -- a violation ends the search
    exact { h with
      successor_collected := nofun
      termination_sound := .inr ⟨item, _, .inr rfl, rfl, by simp [*]⟩ }
  · exact processSuccessors_preserves_invs (.inr rfl) ‹_› { h with }

end

/-- What the workers see of `sys` in a layer: its `expand` is `sys.visit atBound`. This is a spec only. -/
@[expose] noncomputable def System.layer (sys : System σ κ ν ρ) (atBound : Bool) : System σ κ ν :=
  { sys with
    expand := sys.visit atBound
    checkAtBound_subset := by cases atBound ; exacts [sys.checkAtBound_subset, fun _ _ h => h] }

namespace LawfulMapReduceSearchContextLocal

-- CHECK For now, separate proofs out to reduce the risk of having weird performance
private theorem processWorkQueue.subproof1 {α : Type u}
  -- (p : α → Prop) : p = (fun x => p x ∨ x ∈ ([] : List α)) := by simp
  {p q : α → Prop} (h : ∀ x, q x ↔ p x ∨ x ∈ ([] : List α)) : p = q := by simp at h ; grind

private theorem processWorkQueue.subproof2 {α : Type u}
  {p q : α → Prop} {a : α} {l : List α}
  (h : ∀ x, q x ↔ p x ∨ x ∈ a :: l) : ∀ x, q x ↔ (p x ∨ x = a) ∨ x ∈ l := by grind

private theorem processWorkQueue.subproof3 {α : Type u} {l : List α} :
  ∀ x, x ∈ l ↔ False ∨ x ∈ l := by grind

-- NOTE: A different way to reason about this is to use a subtype like
-- `{ a // a = f b }`, where `f` is like "applying `processState` for multiple iterations".
-- Then the proof about the invariant can be extrinsic.

def processWorkQueue
  {sys : System σ κ ν ρ}
  (atBound : Bool)
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}
  (queue : List (MapReduceQueueItem σₕ σ κ))
  {p q : MapReduceQueueItem σₕ σ κ → Prop} (h : ∀ x, q x ↔ p x ∨ x ∈ queue)
  (lctx : LawfulMapReduceSearchContextLocal (κ := κ) (sys.layer atBound) globalSeen p) :
    LawfulMapReduceSearchContextLocal (κ := κ) (sys.layer atBound) globalSeen q :=
  let ⟨v, hl⟩ := lctx
  match queue with
  | [] => ⟨v, by simpa [← processWorkQueue.subproof1 h] using hl⟩
  | item :: rest =>
    if h_finished : v.hasFinished
    then ⟨v, hl.extend (fun x hx => (h x).mpr (.inl hx)) fun hf => by
      simp [MapReduceSearchContextLocal.hasFinished, BaseSearchContext.hasFinished, hf] at h_finished⟩
    else
      let v' := if atBound then v.processState globalSeen item.fingerprint (sys.expandAtBound item.state)
        else v.processState globalSeen item.fingerprint (sys.expand item.state)
      -- CHECK Is this proper tail-recursive?
      processWorkQueue atBound rest
        (by exact processWorkQueue.subproof2 h)
        <| Subtype.mk v' (by
          unfold v' ; rw [MapReduceSearchContextLocal.processState_visit]
          exact MapReduceSearchContextLocal.processState_preserves_invs item hl)

/-- Main worker entry point. Creates a neutral context and processes the work queue.
    This function is called by each parallel task. -/
def bfsBigStep
  [Monad m]
  (sys : System σ κ ν ρ)
  (atBound : Bool)
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards)
  (depth : Nat)
  (queue : List (MapReduceQueueItem σₕ σ κ)) :
  m (LawfulMapReduceSearchContextLocal (κ := κ) (sys.layer atBound) globalSeen (· ∈ queue)) :=
  let lctx : LawfulMapReduceSearchContextLocal (sys.layer atBound) globalSeen (fun _ => False) :=
    ⟨MapReduceSearchContextLocal.initial depth,
      MapReduceSearchContextLocal.initial_invs (sys.layer atBound) globalSeen depth⟩
  let res := lctx.processWorkQueue atBound queue (by exact processWorkQueue.subproof3)
  pure res

end LawfulMapReduceSearchContextLocal

end Lace
