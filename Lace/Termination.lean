module

public import Lace.Checker
public import Lace.Sequential.Termination
public import Lace.MapReduce.Termination
import all Lace.Checker

public section

namespace Lace

/-! ## Termination

A search ends if the states that it can see have finitely many fingerprints
(`sys.HasFiniteReachableFingerprints σₕ opts`). This holds for hashes on any system, for any
fingerprint if the system has finitely many reachable states, and always if the search has a depth
bound (`System.HasFiniteReachableFingerprints.of_maxDepth`).

- `breadthFirstSearchSequential.loop_initial_eq_repeat` and `breadthFirstSearchParallel.loop_eq_repeat` bound
  the recursion of the two search loops, in any monad.
- `findReachableThen_eq_finish` says that the search gets to `finish`, in the monad `Option`.
- `findReachableThen_order_irrel` is for monads like `IO`, where a loop that never ends can have several
  values. -/

variable {σ κ σₕ ν ρ α : Type} {m : Type → Type} [Monad m] [MonadTaskSpawn m]
  {T : Type → Type} [LabelTable κ T] [Enumerable ρ (κ × σ)] (sys : System σ κ ν ρ)

theorem StateFingerprint.ofHash_finite [Hashable σ] {opts : SearchOptions} :
    sys.HasFiniteReachableFingerprints UInt64 (fp := StateFingerprint.ofHash σ) opts :=
  ⟨(List.range (2 ^ 64)).map UInt64.ofNat, fun s _ =>
    List.mem_map.mpr ⟨(hash s).toNat, List.mem_range.mpr (hash s).toNat_lt, by simp ; rfl⟩⟩

theorem StateFingerprint.ofHashNat_finite [Hashable σ] {opts : SearchOptions} :
    sys.HasFiniteReachableFingerprints Nat (fp := StateFingerprint.ofHashNat σ) opts :=
  ⟨List.range (2 ^ 64), fun _ _ => List.mem_range.mpr (UInt64.toNat_lt _)⟩

variable [fp : StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (LogEntry σₕ))]
  [MapShard σₕ (LogEntry σₕ) (ShardOf (LogEntry σₕ))] (parallelCfg : Option ParallelConfig)
  {opts : SearchOptions} (h_finite : sys.HasFiniteReachableFingerprints σₕ opts)
include h_finite

/-- In `Option`, the search with the default monitor always gets to `finish`, with a violation or with
nothing left to explore, within the bound of `opts` if there is one. -/
theorem findReachableThen_eq_finish
    (finish : (result : Result σ κ σₕ ν) → ResultSound sys result opts → Option α) :
    ∃ result sound, result.isConclusive opts ∧
      findReachableThen (ShardOf := ShardOf) (monitor := {}) sys parallelCfg finish = finish result sound := by
  have h_keeping {β : Type} {keep : β} {act : Option α} :
      ((keepingThen keep act).bind fun p => some p.1) = act := by unfold keepingThen ; cases act <;> rfl
  cases parallelCfg with
  | some _ =>
    obtain ⟨_, h_eq, h⟩ := breadthFirstSearchParallel_eq_some (T := T)
      (Shard := ShardOf (LogEntry σₕ)) h_finite
    rw [findReachableThen, h_eq] ; exact ⟨_, _, searchResult_isConclusive sys h, h_keeping⟩
  | none =>
    obtain ⟨_, h_eq, h⟩ := breadthFirstSearchSequential_eq_some (T := T) h_finite
    rw [findReachableThen, h_eq] ; exact ⟨_, _, searchResult_isConclusive sys h, h_keeping⟩

/-- The search has the same value whatever order `partial_fixpoint` works with, while the value of a loop
that never ends depends on it. This says nothing about a monad with only one such order, as `Option`. -/
theorem findReachableThen_order_irrel
    (finish : (result : Result σ κ σₕ ν) → ResultSound sys result opts → m α)
    (o₁ o₂ : ∀ α, Lean.Order.CCPO (m α))
    (h₁ : @Lean.Order.MonoBind m _ fun α => (o₁ α).toPartialOrder)
    (h₂ : @Lean.Order.MonoBind m _ fun α => (o₂ α).toPartialOrder)
    [monitor : Monitor κ m (ReportSound σₕ sys opts)] :
    @findReachableThen _ _ _ _ _ _ m _ _ o₁ h₁ _ _ _ sys fp ShardOf _ _ parallelCfg opts monitor finish =
      @findReachableThen _ _ _ _ _ _ m _ _ o₂ h₂ _ _ _ sys fp ShardOf _ _ parallelCfg opts monitor finish := by
  unfold findReachableThen
  rw [breadthFirstSearchSequential_order_irrel (fp := fp) h_finite o₁ o₂ h₁ h₂]
  split
  · rw [breadthFirstSearchParallel_order_irrel (fp := fp) h_finite o₁ o₂ h₁ h₂]
  · rfl

end Lace
