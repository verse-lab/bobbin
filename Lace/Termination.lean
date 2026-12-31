module

public import Lace.Checker
public import Lace.Sequential.Termination
public import Lace.MapReduce.Termination
import all Lace.Checker

public section

namespace Lace

/-! ## Termination

A search ends if the reachable states have finitely many fingerprints
(`sys.HasFiniteReachableFingerprints σₕ`). This holds for hashes on any system and for any
fingerprint if the system has finitely many reachable states.

- `breadthFirstSearchSequential.loop_initial_eq_repeat` and `breadthFirstSearchParallel.loop_eq_repeat` bound
  the recursion of the two search loops, in any monad.
- `findReachableThen_eq_finish` says that the search gets to `finish`, in the monad `Option`.
- `findReachableThen_order_irrel` is for monads like `IO`, where a loop that never ends can have several
  values. -/

variable {σ κ σₕ ν α : Type} {m : Type → Type} [Monad m] [MonadTaskSpawn m]
  {T : Type → Type} [LabelTable κ T] (sys : System σ κ ν)

theorem StateFingerprint.ofHash_finite [Hashable σ] :
    sys.HasFiniteReachableFingerprints UInt64 (fp := StateFingerprint.ofHash σ) :=
  ⟨(List.range (2 ^ 64)).map UInt64.ofNat, fun s _ =>
    List.mem_map.mpr ⟨(hash s).toNat, List.mem_range.mpr (hash s).toNat_lt, by simp ; rfl⟩⟩

theorem StateFingerprint.ofHashNat_finite [Hashable σ] :
    sys.HasFiniteReachableFingerprints Nat (fp := StateFingerprint.ofHashNat σ) :=
  ⟨List.range (2 ^ 64), fun _ _ => List.mem_range.mpr (UInt64.toNat_lt _)⟩

variable [fp : StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (LogEntry σₕ))]
  [MapShard σₕ (LogEntry σₕ) (ShardOf (LogEntry σₕ))] (parallelCfg : Option ParallelConfig)
  (h_finite : sys.HasFiniteReachableFingerprints σₕ)
include h_finite

/-- In `Option`, the search with the default monitor always gets to `finish`, with a violation or with
nothing left to explore. -/
theorem findReachableThen_eq_finish
    (finish : (result : Result σ κ σₕ ν) → ResultSound sys result → Option α) :
    ∃ result sound, result.isConclusive ∧
      findReachableThen (ShardOf := ShardOf) (monitor := {}) sys parallelCfg finish = finish result sound := by
  have h_keeping {β : Type} {keep : β} {act : Option α} :
      ((keepingThen keep act).bind fun p => some p.1) = act := by unfold keepingThen ; cases act <;> rfl
  unfold findReachableThen ; split
  · obtain ⟨⟨mctx, _⟩, h_eq, h⟩ := breadthFirstSearchParallel_eq_some (T := T)
      (Shard := ShardOf (LogEntry σₕ)) h_finite
    rw [h_eq] ; obtain ⟨_, _, hinv⟩ := mctx.property
    exact ⟨_, searchResult_sound sys _ _ _ _ _ hinv.log_invs hinv.stable_closed,
      searchResult_isConclusive sys h, h_keeping⟩
  · obtain ⟨⟨sctx, _⟩, h_eq, h⟩ := breadthFirstSearchSequential_eq_some (T := T) h_finite
    rw [h_eq] ; obtain ⟨_, _, hinv⟩ := sctx.property
    exact ⟨_, searchResult_sound sys _ _ _ _ _ hinv.log_invs hinv.stable_closed,
      searchResult_isConclusive sys h, h_keeping⟩

/-- The search has the same value whatever order `partial_fixpoint` works with, while the value of a loop
that never ends depends on it. This says nothing about a monad with only one such order, as `Option`. -/
theorem findReachableThen_order_irrel [monitor : Monitor κ m]
    (finish : (result : Result σ κ σₕ ν) → ResultSound sys result → m α)
    (o₁ o₂ : ∀ α, Lean.Order.CCPO (m α))
    (h₁ : @Lean.Order.MonoBind m _ fun α => (o₁ α).toPartialOrder)
    (h₂ : @Lean.Order.MonoBind m _ fun α => (o₂ α).toPartialOrder) :
    @findReachableThen _ _ _ _ _ m _ _ o₁ h₁ _ _ sys fp ShardOf _ _ parallelCfg monitor finish =
      @findReachableThen _ _ _ _ _ m _ _ o₂ h₂ _ _ sys fp ShardOf _ _ parallelCfg monitor finish := by
  unfold findReachableThen
  rw [breadthFirstSearchSequential_order_irrel (fp := fp) h_finite o₁ o₂ h₁ h₂]
  split
  · rw [breadthFirstSearchParallel_order_irrel (fp := fp) h_finite o₁ o₂ h₁ h₂]
  · rfl

end Lace
