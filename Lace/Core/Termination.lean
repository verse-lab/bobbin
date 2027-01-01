module

public import Lace.Core.Monitor
public import Lace.Core.Result
import all Lace.Core.Monitor
import all Lace.Core.Result

@[expose] public section

namespace Lace

/-! ## Common parts of the termination proofs

The proofs for both searches use the condition `System.HasFiniteReachableFingerprints`, under which a search
ends, the lemma `eq_repeat_of_decreasing`, which bounds the depth of a recursion, and the lemmas about the
default monitor callbacks. -/

/-! ### How a search ends -/

-- CHECK Might change `isConclusive`s into `Prop`

/-- The search ended by itself: it found a violation, or had nothing left to explore, within the
bound of `opts` if there is one. -/
def TerminationReason.isConclusive {σₕ ν : Type} (opts : SearchOptions := {}) : TerminationReason σₕ ν → Bool
  | .normal | .foundViolation .. => true
  | .reachedDepthBound bound => opts.maxDepth == some bound
  | .cancelled => false

/-- The result of a search that ended by itself: a violation, or nothing left to explore, within the
bound of `opts` if there is one. -/
def Result.isConclusive {σ κ σₕ ν : Type} (opts : SearchOptions := {}) : Result σ κ σₕ ν → Bool
  | .normal _ | .foundViolation .. => true
  | .reachedDepthBound bound _ => opts.maxDepth == some bound
  | .cancelled => false

theorem SearchOptions.endReason_isConclusive {σₕ ν : Type} (opts : SearchOptions) (depth : Nat) :
    (opts.endReason depth : TerminationReason σₕ ν).isConclusive opts := by
  unfold endReason TerminationReason.isConclusive ; grind

theorem searchResult_isConclusive {σ κ σₕ ν : Type} (sys : System σ κ ν) [StateFingerprint σ σₕ]
    {ctx : BaseSearchContext σₕ ν} {look : LogLookup σₕ} {stats : SearchStats κ} {h h_fin} {opts : SearchOptions}
    (h_concl : ctx.finished.all (·.isConclusive opts)) :
    (searchResult sys ctx look stats h h_fin).isConclusive opts := by
  unfold searchResult ; split
  case h_5 hf => simp [hf] at h_fin
  all_goals simp_all [TerminationReason.isConclusive, Result.isConclusive]

theorem isConclusive_of_foundViolation {σₕ ν : Type} {finished : Option (TerminationReason σₕ ν)}
    {opts : SearchOptions}
    (h : finished = none ∨ ∃ x v, finished = some (.foundViolation x v)) : finished.all (·.isConclusive opts) := by
  rcases h with rfl | ⟨_, _, rfl⟩ <;> rfl

/-- The states that a search with the options `opts` can see: the reachable ones, or with a depth bound
those within it. -/
def System.inSearchScope {σ κ ν : Type} (sys : System σ κ ν) (opts : SearchOptions) (s : σ) : Prop :=
  match opts.maxDepth with
  | none => sys.reachable s
  | some bound => sys.reachableIn (· ≤ bound) s

/-- The fingerprints of all states that a search with the options `opts` can see are covered by a single
finite list. With a depth bound, this always holds (`of_maxDepth`). -/
def System.HasFiniteReachableFingerprints {σ κ ν : Type} (σₕ : Type) [fp : StateFingerprint σ σₕ]
    (sys : System σ κ ν) (opts : SearchOptions := {}) : Prop :=
  ∃ L : List σₕ, ∀ s, sys.inSearchScope opts s → fp.view s ∈ L

/-- Finitely many states are reachable in at most `n` transitions. -/
theorem System.exists_list_reachableIn {σ κ ν : Type} (sys : System σ κ ν) (n : Nat) :
    ∃ L : List σ, ∀ s, sys.reachableIn (· ≤ n) s → s ∈ L := by
  induction n with
  | zero => exact ⟨sys.initStates, fun | _, ⟨.init .., ht, _, rfl⟩ => List.mem_of_getElem? ht⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨sys.initStates ++ L.flatMap fun s => (sys.expand s).succs.map (·.2), ?_⟩
    rintro _ ⟨_ | ⟨pre, i, l, v⟩, ht, hlen, rfl⟩
    · exact List.mem_append_left _ (List.mem_of_getElem? ht)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hL _ ⟨pre, ht.1, Nat.le_of_succ_le_succ hlen, rfl⟩,
        List.mem_map_of_mem (List.mem_of_getElem? ht.2)⟩)

/-- With a depth bound, the condition holds for any system and any fingerprint. -/
theorem System.HasFiniteReachableFingerprints.of_maxDepth {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ]
    {sys : System σ κ ν} {opts : SearchOptions} {bound : Nat} (h : opts.maxDepth = some bound) :
    sys.HasFiniteReachableFingerprints σₕ opts := by
  obtain ⟨L, hL⟩ := sys.exists_list_reachableIn bound
  exact ⟨L.map fp.view, fun s hs => List.mem_map_of_mem (hL s (by simpa [inSearchScope, h] using hs))⟩

/-- A list of distinct fingerprints in the log is bounded by any list covering the states in scope. -/
theorem LogInvariants.length_le {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] {sys : System σ κ ν}
    {opts : SearchOptions} {look : LogLookup σₕ} {rep dep} (h : LogInvariants sys look rep dep)
    (h_bound : ∀ bound, opts.maxDepth = some bound → ∀ x, (rep x).isSome → dep x ≤ bound)
    {xs L : List σₕ} (h_nodup : xs.Nodup) (h_seen : ∀ x ∈ xs, (look x).isSome)
    (hL : ∀ s, sys.inSearchScope opts s → fp.view s ∈ L) : xs.length ≤ L.length := by
  refine (List.subperm_of_subset h_nodup fun x hx => ?_).length_le
  have hr := h_seen x hx
  rw [h.rep_isSome_iff sys] at hr
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hr
  rw [← h.rep_fp x s hs]
  refine hL s ?_ ; unfold System.inSearchScope ; split
  · exact h.rep_reachable sys hs
  · rename_i hb ; exact h.rep_reachableIn sys hs (h_bound _ hb x hr)

/-! ### Recursion of bounded depth -/

/-- The body of `f`, a function that `partial_fixpoint` defines, with the recursive call as a parameter:
`bodyOf f (by delta f ; rfl)`. -/
noncomputable def bodyOf {α : Type} [Lean.Order.CCPO α] {F : α → α} {hF : Lean.Order.monotone F} (f : α)
    (_ : f = Lean.Order.fix F hF) : α → α := F

theorem eq_bodyOf {α : Type} [Lean.Order.CCPO α] {F : α → α} {hF : Lean.Order.monotone F} {f : α}
    (h : f = Lean.Order.fix F hF) : f = bodyOf f h f := by
  subst h ; exact Lean.Order.fix_eq hF

/-- If the body `F` of a function `f` uses the recursive call only at arguments of smaller `rank`, then `f a`
is what `F` gives when it is nested more than `rank a` times around any function `g`. -/
theorem eq_repeat_of_decreasing {α : Type} {β : α → Type} {F : (∀ a, β a) → ∀ a, β a} {rank : α → Nat}
    (h : ∀ f g a, (∀ b, rank b < rank a → f b = g b) → F f a = F g a) {f : ∀ a, β a} (hf : f = F f)
    (g : ∀ a, β a) : ∀ {n a}, rank a < n → f a = Nat.repeat F n g a
  | _ + 1, a, hn =>
    (congrFun hf a).trans (h _ _ _ fun _ hb => eq_repeat_of_decreasing h hf g (by omega))

/-! ### Default monitor callbacks

The default callbacks report nothing and never cancel the search. The cancellation checks still
read the clock. -/

section DefaultMonitor

variable {κ σₕ ν : Type} {T : Type → Type} [LabelTable κ T] {ctx : BaseSearchContext σₕ ν}
  {stats : T ActionStat} {qSize distinct last interval : Nat} {Sound : SearchStats κ → Prop}
  {h : Sound (ctx.stats stats qSize distinct)}

variable {m : Type → Type} [Monad m] {monitor : Monitor κ m Sound}

theorem trySetViolationFound_eq_pure (h_violation : monitor.onViolation = pure ()) :
    trySetViolationFound (monitor := monitor) ctx = pure () := by unfold trySetViolationFound ; split <;> trivial

theorem tryUpdateProgressWithNewFrontierDepth_eq_pure {depth : Nat}
    (h_progress : ∀ p h, monitor.onProgress p h = pure ()) :
    tryUpdateProgressWithNewFrontierDepth (monitor := monitor) depth ctx stats qSize distinct h = pure () := by
  unfold tryUpdateProgressWithNewFrontierDepth
  split
  · exact h_progress _ _
  · rfl

theorem checkCancellationWithPeriodicUpdate_of_shouldStop_eq_pure_false [LawfulMonad m]
    (h_stop : monitor.shouldStop = pure false)
    (h_progress : ∀ p h, monitor.onProgress p h = pure ()) :
    checkCancellationWithPeriodicUpdate (monitor := monitor) last interval ctx stats qSize distinct h =
      (do
        let now ← monitor.now
        pure (if now - last ≥ interval then .updateTime now else .noUpdate)) := by
  unfold checkCancellationWithPeriodicUpdate
  congr 1
  funext now
  split <;> simp [h_stop, h_progress]

theorem checkCancellationWithoutPeriodicUpdate_of_shouldStop_eq_pure_false [LawfulMonad m]
    (h_stop : monitor.shouldStop = pure false) :
    checkCancellationWithoutPeriodicUpdate (monitor := monitor) last interval =
      (do
        let now ← monitor.now
        pure (if now - last ≥ interval then .updateTime now else .noUpdate)) := by
  unfold checkCancellationWithoutPeriodicUpdate
  congr 1
  funext now
  split <;> simp [h_stop]

/-! In `Option`, the default clock returns zero and the callbacks always succeed. -/

theorem trySetViolationFound_default :
    trySetViolationFound (κ := κ) (Sound := Sound) (monitor := {}) ctx = some () :=
  trySetViolationFound_eq_pure rfl

theorem tryUpdateProgressWithNewFrontierDepth_default {depth : Nat} :
    tryUpdateProgressWithNewFrontierDepth (κ := κ) (monitor := {}) depth ctx stats qSize distinct h =
      some () :=
  tryUpdateProgressWithNewFrontierDepth_eq_pure (fun _ _ => rfl)

theorem checkCancellationWithPeriodicUpdate_default :
    ∃ res, checkCancellationWithPeriodicUpdate (κ := κ) (monitor := {}) last interval ctx stats qSize distinct h =
      some res ∧ res ≠ .searchCancelled := by
  rw [checkCancellationWithPeriodicUpdate_of_shouldStop_eq_pure_false rfl (fun _ _ => rfl)]
  change ∃ res, some (if 0 - last ≥ interval then _ else _) = some res ∧ _
  split <;> exact ⟨_, rfl, nofun⟩

theorem checkCancellationWithoutPeriodicUpdate_default :
    ∃ res, checkCancellationWithoutPeriodicUpdate (κ := κ) (Sound := Sound) (monitor := {}) last interval =
      some res ∧ res ≠ .searchCancelled := by
  rw [checkCancellationWithoutPeriodicUpdate_of_shouldStop_eq_pure_false rfl]
  change ∃ res, some (if 0 - last ≥ interval then _ else _) = some res ∧ _
  split <;> exact ⟨_, rfl, nofun⟩

end DefaultMonitor

/-- For a `do` block in `Option`: if `x` gives a result with `P`, and what follows it then gives one with
`Q`, so does the whole block. -/
theorem exists_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {P : α → Prop} {Q : β → Prop}
    (hx : ∃ a, x = some a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = some b ∧ Q b) :
    ∃ b, x >>= f = some b ∧ Q b := by
  obtain ⟨a, rfl, h⟩ := hx ; exact hf a h

end Lace
