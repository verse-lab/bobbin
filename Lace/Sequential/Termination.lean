module

public import Lace.Core.Termination
public import Lace.Sequential.Search
import all Lace.Sequential.Search

public section

namespace Lace

/-! ## Termination of the sequential search

The main theorem is `breadthFirstSearchSequential.loop_initial_eq_repeat`. It bounds the recursion of the
loop, in any monad, if the states that the search can see have finitely many fingerprints.

Under the same condition, `breadthFirstSearchSequential_eq_some` says that the search with the default monitor
returns a result in `Option`, and `breadthFirstSearchSequential_order_irrel` that the search has the same value
whatever order `partial_fixpoint` works with. -/

variable {σ κ σₕ ν ρ : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  [Enumerable ρ (κ × σ)] {sys : System σ κ ν ρ} {opts : SearchOptions}

/-! ### Progress in one step -/

/-- Exploring successors puts each state that it logs into the queue, and does not finish the search. -/
theorem SequentialSearchContext.processSuccessors_size {sctx : SequentialSearchContext σ κ σₕ ν T}
    {fpSt} {succs : List (κ × σ)} :
    letI res := sctx.processSuccessors fpSt succs
    res.base.finished = sctx.base.finished ∧
      res.queue.length + sctx.log.size = sctx.queue.length + res.log.size := by
  unfold processSuccessors ; dsimp only ; rw [Enumerable.foldlIdx_eq] ; dsimp only [Enumerable.toList]
  generalize 0 = start
  induction succs generalizing sctx start with
  | nil => exact ⟨rfl, rfl⟩
  | cons x succs ih =>
    cases sctx ; grind [List.foldlIdx, tryExploreNeighbor, queue, Std.HashMap.size_insert]

/-- A step finishes the search conclusively, or takes one state from the queue and puts each state
that it logs into the queue. -/
theorem SequentialSearchContext.bfsStep_progress {sctx : SequentialSearchContext σ κ σₕ ν T}
    (h_not_finished : sctx.base.finished = none) :
    letI res := sctx.bfsStep sys opts
    res.base.finished.all (·.isConclusive opts) ∧
    (res.base.finished.isSome ∨ res.queue.length + sctx.log.size + 1 = sctx.queue.length + res.log.size) := by
  unfold bfsStep ; simp only [processState_visit]
  unfold processState BaseSearchContext.processState
  grind [queue, processSuccessors_size, TerminationReason.isConclusive, SearchOptions.endReason_isConclusive]

private theorem SequentialSearchContext.log_size_le {sctx : SequentialSearchContext σ κ σₕ ν T}
    (h : ∃ rep dep, sctx.Invariants sys opts none rep dep)
    {L : List σₕ} (hL : ∀ s, sys.inSearchScope opts s → fp.view s ∈ L) : sctx.log.size ≤ L.length := by
  obtain ⟨_, _, hinv⟩ := h
  rw [← Std.HashMap.length_keys]
  exact hinv.log_invs.length_le (fun bound hb => (hinv.dep_le_bound bound hb).2) Std.HashMap.nodup_keys
    (fun _ hx => Std.HashMap.mem_iff_isSome_getElem?.mp (Std.HashMap.mem_keys.mp hx)) hL

/-- Bounds the steps that the search can still take, if `L` covers the fingerprints of the states in scope. -/
private noncomputable def LawfulSequentialSearchContext.rank (L : List σₕ)
    (sctx : LawfulSequentialSearchContext (T := T) (fp := fp) sys opts) : Nat :=
  if sctx.val.base.finished.isSome then 0
  else sctx.val.queue.length + (L.length - sctx.val.log.size) + 1

private theorem LawfulSequentialSearchContext.rank_lt {L : List σₕ}
    (hL : ∀ s, sys.inSearchScope opts s → fp.view s ∈ L)
    {next sctx : LawfulSequentialSearchContext (T := T) (fp := fp) sys opts}
    (h : sctx.val.base.finished = none ∧ next.val = sctx.val.bfsStep sys opts) : next.rank L < sctx.rank L := by
  obtain ⟨h_nf, h_next⟩ := h
  have h_le := SequentialSearchContext.log_size_le next.property hL
  have h_size := (SequentialSearchContext.bfsStep_progress (sys := sys) (opts := opts) h_nf).2
  rw [← h_next] at h_size
  unfold rank ; grind

/-- The search cannot go on step after step for ever if there are finitely many fingerprints to see. -/
theorem LawfulSequentialSearchContext.wellFounded
    (h_finite : sys.HasFiniteReachableFingerprints σₕ opts) :
    WellFounded fun next sctx : LawfulSequentialSearchContext (T := T) (fp := fp) sys opts =>
      sctx.val.base.finished = none ∧ next.val = sctx.val.bfsStep sys opts :=
  h_finite.elim fun L hL => Subrelation.wf (rank_lt hL) (measure (rank L)).wf

/-! ### Bounding the recursion of the loop -/

section Recursion

variable {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  {updateTimeInterval : Nat} [monitor : Monitor κ m (ReportSound σₕ sys opts)]

variable (sys opts updateTimeInterval) in
/-- The body of `loop`, with the recursive call as a parameter. -/
noncomputable def breadthFirstSearchSequential.loop.body :=
  bodyOf (loop (T := T) (fp := fp) (m := m) sys opts updateTimeInterval) (by delta loop ; rfl)

variable {L : List σₕ} (hL : ∀ s, sys.inSearchScope opts s → fp.view s ∈ L)
include hL

/-- From `sctx`, the loop is its body nested `queue.length + (L.length - log.size) + 2` times around any
function `g`: the recursion ends before it gets to `g`. -/
theorem breadthFirstSearchSequential.loop_eq_repeat (g)
    (sctx : LawfulSequentialSearchContext (T := T) (fp := fp) sys opts) (t : Nat) :
    loop (m := m) sys opts updateTimeInterval sctx t =
      Nat.repeat (loop.body sys opts updateTimeInterval)
        (sctx.val.queue.length + (L.length - sctx.val.log.size) + 2) g sctx t := by
  refine congrFun (eq_repeat_of_decreasing (rank := LawfulSequentialSearchContext.rank L)
    (fun f g sctx h => funext fun t => ?_) (eq_bodyOf _) g ?_) t
  · unfold bodyOf ; dsimp only
    split
    · rfl
    · rename_i h_nf
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun newtime? => ?_)))
      cases newtime? with
      | searchCancelled => rfl
      | noUpdate | updateTime =>
        exact congrFun (h _ (LawfulSequentialSearchContext.rank_lt hL ⟨by simpa using h_nf, rfl⟩)) _
  · unfold LawfulSequentialSearchContext.rank ; split <;> omega

/-- From the initial context, `L.length + 2` layers of the body are enough. -/
theorem breadthFirstSearchSequential.loop_initial_eq_repeat (g) (t : Nat) :
    loop (m := m) (T := T) (fp := fp) sys opts updateTimeInterval
        ⟨.initial sys, SequentialSearchContext.initial_invs sys⟩ t =
      Nat.repeat (loop.body sys opts updateTimeInterval) (L.length + 2) g
        ⟨.initial sys, SequentialSearchContext.initial_invs sys⟩ t := by
  have h_invs := SequentialSearchContext.initial_invs (T := T) (fp := fp) (opts := opts) sys
  have h_le := SequentialSearchContext.log_size_le h_invs hL
  have h : (SequentialSearchContext.initial (T := T) (fp := fp) sys).queue.length +
      (L.length - (SequentialSearchContext.initial (T := T) (fp := fp) sys).log.size) + 2 = L.length + 2 := by
    obtain ⟨_, _, hinv⟩ := h_invs
    rw [SequentialSearchContext.queue, List.length_append, ← hinv.frontier_size]
    exact congrArg (· + 2) (Nat.add_sub_cancel' h_le)
  exact h ▸ loop_eq_repeat hL g _ t

end Recursion

/-! ### The result in `Option` -/

variable (h_finite : sys.HasFiniteReachableFingerprints σₕ opts) {updateTimeInterval : Nat}
include h_finite

theorem breadthFirstSearchSequential.loop_eq_some
    (sctx : LawfulSequentialSearchContext (T := T) (fp := fp) sys opts)
    (h : sctx.val.base.finished.all (·.isConclusive opts)) (t : Nat) :
    ∃ res, breadthFirstSearchSequential.loop (monitor := {}) sys opts updateTimeInterval sctx t = some res ∧
      res.val.val.base.finished.all (·.isConclusive opts) := by
  induction sctx using (LawfulSequentialSearchContext.wellFounded h_finite).induction generalizing t with
  | _ sctx ih =>
    rw [breadthFirstSearchSequential.loop]
    split
    · exact ⟨_, rfl, h⟩
    · rename_i h_nf ; rw [Option.not_isSome_iff_eq_none] at h_nf
      simp only [trySetViolationFound_default, tryUpdateProgressWithNewFrontierDepth_default,
        Option.bind_eq_bind, Option.bind_some]
      refine exists_bind_eq_some checkCancellationWithPeriodicUpdate_default fun newtime? h_ne => ?_
      cases newtime? with
      | searchCancelled => exact absurd rfl h_ne
      | noUpdate | updateTime => exact ih _ ⟨h_nf, rfl⟩ (SequentialSearchContext.bfsStep_progress h_nf).1 _

theorem breadthFirstSearchSequential_eq_some :
    ∃ res, breadthFirstSearchSequential (monitor := {}) (T := T) (fp := fp) sys updateTimeInterval opts = some res ∧
      res.val.val.base.finished.all (·.isConclusive opts) := by
  unfold breadthFirstSearchSequential
  exact exists_bind_eq_some (breadthFirstSearchSequential.loop_eq_some h_finite _ rfl _)
    fun _ h => ⟨_, rfl, h⟩

/-! ### Independence of the `partial_fixpoint` order -/

section Order

variable {m : Type → Type} [Monad m] [monitor : Monitor κ m (ReportSound σₕ sys opts)]
  (o₁ o₂ : ∀ α, Lean.Order.CCPO (m α))
  (h₁ : @Lean.Order.MonoBind m _ fun α => (o₁ α).toPartialOrder)
  (h₂ : @Lean.Order.MonoBind m _ fun α => (o₂ α).toPartialOrder)

theorem breadthFirstSearchSequential.loop_order_irrel
    (sctx : LawfulSequentialSearchContext (T := T) (fp := fp) sys opts) (t : Nat) :
    @loop _ _ _ _ _ _ _ _ _ m _ o₁ h₁ sys opts updateTimeInterval monitor sctx t =
      @loop _ _ _ _ _ _ _ _ _ m _ o₂ h₂ sys opts updateTimeInterval monitor sctx t :=
  let ⟨_, hL⟩ := h_finite
  let g := @loop _ _ _ _ _ _ _ _ _ m _ o₁ h₁ sys opts updateTimeInterval monitor
  (letI := o₁ ; loop_eq_repeat hL g sctx t).trans (letI := o₂ ; loop_eq_repeat hL g sctx t).symm

theorem breadthFirstSearchSequential_order_irrel :
    @breadthFirstSearchSequential _ _ _ _ _ T fp _ _ m _ o₁ h₁ sys updateTimeInterval opts monitor =
      @breadthFirstSearchSequential _ _ _ _ _ T fp _ _ m _ o₂ h₂ sys updateTimeInterval opts monitor := by
  unfold breadthFirstSearchSequential
  rw [breadthFirstSearchSequential.loop_order_irrel (T := T) (fp := fp) h_finite o₁ o₂ h₁ h₂]

end Order

end Lace
