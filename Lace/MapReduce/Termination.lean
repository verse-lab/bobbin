module

public import Lace.Core.Termination
public import Lace.MapReduce.Search
import all Lace.MapReduce.Merge
import all Lace.MapReduce.Search
import all Lace.MapReduce.Worker

public section

namespace Lace

/-! ## Termination of the parallel search

The main theorem is `breadthFirstSearchParallel.loop_eq_repeat`. It bounds the recursion of the loop, in any
monad, if the states that the search can see have finitely many fingerprints.

Under the same condition, `breadthFirstSearchParallel_eq_some` says that the search with the default monitor
returns a result in `Option`, and `breadthFirstSearchParallel_order_irrel` that the search has the same value
whatever order `partial_fixpoint` works with. -/

variable {σ κ σₕ ν ρ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ) Shard]
  [Enumerable ρ (κ × σ)] {sys : System σ κ ν ρ} {opts : SearchOptions}

/-! ### Progress in one round -/

/-- Bounds the rounds that the search can still take, if `L` covers the fingerprints of the states in
scope. -/
private noncomputable def LawfulMapReduceSearchContextMain.rank {numShards : PosUSize} (L : List σₕ)
    (mctx : LawfulMapReduceSearchContextMain (T := T) (Shard := Shard) (numShards := numShards) sys opts) : Nat :=
  if mctx.val.tovisitLen = 0 then 0 else L.length + 1 - mctx.val.globalSeen.size

private theorem LawfulMapReduceSearchContextMain.rank_lt {numShards : PosUSize} {L : List σₕ}
    (hL : ∀ s, sys.inSearchScope opts s → fp.view s ∈ L)
    {next mctx : LawfulMapReduceSearchContextMain (T := T) (Shard := Shard) (numShards := numShards) sys opts}
    (h : mctx.val.tovisit ≠ [] ∧ next.val.tovisitLen = next.val.globalSeen.size - mctx.val.globalSeen.size) :
    next.rank L < mctx.rank L := by
  obtain ⟨_, _, hinv⟩ := mctx.property
  have h_le := hinv.log_invs.length_le (fun bound hb => (hinv.dep_le_bound bound hb).2) ShardedUSize.nodup_toList
    (fun _ hx => ShardedMapUSize.mem_iff_isSome_get?.mp (ShardedUSize.mem_toList.mp hx)) hL
  have := hinv.tovisit_len
  have := List.length_pos_iff.mpr h.1
  rw [← ShardedUSize.length_toList] at h_le
  unfold rank ; split <;> split <;> omega

/-- The search cannot go on round after round for ever if there are finitely many fingerprints to
see: a round starts with a frontier, and leaves one of the states it has added to the seen set. -/
theorem LawfulMapReduceSearchContextMain.wellFounded {numShards : PosUSize}
    (h_finite : sys.HasFiniteReachableFingerprints σₕ opts) :
    WellFounded fun next mctx : LawfulMapReduceSearchContextMain (T := T) (Shard := Shard) (numShards := numShards) sys opts =>
      mctx.val.tovisit ≠ [] ∧ next.val.tovisitLen = next.val.globalSeen.size - mctx.val.globalSeen.size :=
  h_finite.elim fun L hL => Subrelation.wf (rank_lt hL) (measure (rank L)).wf

/-! ### Bounding the recursion of the loop -/

section Recursion

variable {m : Type → Type} [Monad m] [MonadTaskSpawn m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  {cfg : ParallelConfig} [monitor : Monitor κ m (ReportSound σₕ sys opts)]

variable (sys opts cfg) in
/-- The body of `loop`, with the recursive call as a parameter. -/
noncomputable def breadthFirstSearchParallel.loop.body :=
  bodyOf (loop (T := T) (fp := fp) (Shard := Shard) (m := m) sys opts cfg) (by delta loop ; rfl)

/-- The loop is its body nested `L.length + 2` times around any function `g`: the recursion ends before it
gets to `g`. One layer is one round of the search. -/
theorem breadthFirstSearchParallel.loop_eq_repeat {L : List σₕ} (hL : ∀ s, sys.inSearchScope opts s → fp.view s ∈ L)
    (g) (mctx : LawfulMapReduceSearchContextMain (T := T) (Shard := Shard) (numShards := cfg.numShards) sys opts)
    (t : Nat) :
    loop (m := m) sys opts cfg mctx t = Nat.repeat (loop.body sys opts cfg) (L.length + 2) g mctx t := by
  refine congrFun (eq_repeat_of_decreasing (rank := LawfulMapReduceSearchContextMain.rank L)
    (fun f g mctx h => funext fun t => ?_) (eq_bodyOf _) g ?_) t
  · unfold bodyOf ; dsimp only
    split
    · rfl
    · split
      · rfl
      · rename_i h_ne
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
        split
        on_goal 1=> refine congrArg _ (funext fun _ => ?_)    -- a round that is reported
        all_goals
          refine congrArg _ (funext fun newtime? => ?_)
          cases newtime? with
          | searchCancelled => rfl
          | noUpdate | updateTime =>
            exact congrFun (h _ (LawfulMapReduceSearchContextMain.rank_lt hL
              ⟨by simpa using h_ne, Nat.zero_add _⟩)) _
  · unfold LawfulMapReduceSearchContextMain.rank ; split <;> omega

end Recursion

/-! ### The result in `Option` -/

variable (h_finite : sys.HasFiniteReachableFingerprints σₕ opts) {cfg : ParallelConfig}
include h_finite

theorem breadthFirstSearchParallel.loop_eq_some
    (mctx : LawfulMapReduceSearchContextMain (T := T) (Shard := Shard) (numShards := cfg.numShards) sys opts)
    (h : mctx.val.base.finished.all (·.isConclusive opts)) (t : Nat) :
    ∃ res, breadthFirstSearchParallel.loop (monitor := {}) sys opts cfg mctx t = some res ∧
      res.val.val.base.finished.all (·.isConclusive opts) := by
  induction mctx using (LawfulMapReduceSearchContextMain.wellFounded h_finite).induction generalizing t with
  | _ mctx ih =>
    rw [breadthFirstSearchParallel.loop]
    split
    · exact ⟨_, rfl, h⟩
    · rename_i h_nf ; dsimp only
      split
      · exact ⟨_, rfl, opts.endReason_isConclusive _⟩
      · rename_i h_ne
        refine exists_bind_eq_some (IteratedProd.taskSplit_await_eq_some (g := fun a item => item ∈ a) _) ?_
        rintro _ ⟨results, h_results⟩
        simp only [h_results, trySetViolationFound_default, Option.pure_def, ite_self,
          Option.bind_eq_bind, Option.bind_some]
        refine exists_bind_eq_some checkCancellationWithoutPeriodicUpdate_default fun newtime? h_nc => ?_
        have h_next := isConclusive_of_foundViolation (opts := opts)
          ((MapReduceSearchContextMain.mergeWithLocalOnes_finished_violation (by simpa using h_nf) results).imp_right
            fun ⟨_, _, _, _, _, h, _⟩ => ⟨_, _, h⟩)
        cases newtime? with
        | searchCancelled => exact absurd rfl h_nc
        | noUpdate | updateTime => exact ih _ ⟨by simpa using h_ne, Nat.zero_add _⟩ h_next _

theorem breadthFirstSearchParallel_eq_some :
    ∃ res, breadthFirstSearchParallel (monitor := {}) (T := T) (fp := fp) (Shard := Shard) sys cfg opts = some res ∧
      res.val.val.base.finished.all (·.isConclusive opts) := by
  unfold breadthFirstSearchParallel
  exact exists_bind_eq_some (breadthFirstSearchParallel.loop_eq_some h_finite _ rfl _)
    fun _ h => ⟨_, rfl, h⟩

/-! ### Independence of the `partial_fixpoint` order -/

section Order

variable {m : Type → Type} [Monad m] [MonadTaskSpawn m] [monitor : Monitor κ m (ReportSound σₕ sys opts)]
  (o₁ o₂ : ∀ α, Lean.Order.CCPO (m α))
  (h₁ : @Lean.Order.MonoBind m _ fun α => (o₁ α).toPartialOrder)
  (h₂ : @Lean.Order.MonoBind m _ fun α => (o₂ α).toPartialOrder)

theorem breadthFirstSearchParallel.loop_order_irrel
    (mctx : LawfulMapReduceSearchContextMain (T := T) (Shard := Shard) (numShards := cfg.numShards) sys opts) (t : Nat) :
    @loop _ _ _ _ _ _ _ _ _ _ _ _ m _ _ o₁ h₁ sys opts cfg monitor mctx t =
      @loop _ _ _ _ _ _ _ _ _ _ _ _ m _ _ o₂ h₂ sys opts cfg monitor mctx t :=
  let ⟨_, hL⟩ := h_finite
  let g := @loop _ _ _ _ _ _ _ _ _ _ _ _ m _ _ o₁ h₁ sys opts cfg monitor
  (letI := o₁ ; loop_eq_repeat hL g mctx t).trans (letI := o₂ ; loop_eq_repeat hL g mctx t).symm

theorem breadthFirstSearchParallel_order_irrel :
    @breadthFirstSearchParallel _ _ _ _ _ T fp _ Shard _ _ _ m _ _ o₁ h₁ sys cfg opts monitor =
      @breadthFirstSearchParallel _ _ _ _ _ T fp _ Shard _ _ _ m _ _ o₂ h₂ sys cfg opts monitor := by
  unfold breadthFirstSearchParallel
  rw [breadthFirstSearchParallel.loop_order_irrel (T := T) (fp := fp) h_finite o₁ o₂ h₁ h₂]

end Order

end Lace
