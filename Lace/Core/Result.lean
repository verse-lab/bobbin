module

public import Lace.Core.SearchStats

public section

namespace Lace

/-- The result of a search. -/
inductive Result (σ κ σₕ ν : Type) where
  /-- A violation of the state with fingerprint `fp`, and a trace that leads to that state. -/
  | foundViolation (fp : σₕ) (violation : ν) (trace : Trace σ κ)
  /-- Nothing is left to explore, and no violation was found. Fingerprint collisions may have hidden
  some reachable states. -/
  | normal (stats : SearchStats κ)
  | reachedDepthBound (depth distinctStates : Nat)
  | cancelled
deriving Inhabited, Repr

variable {σ κ σₕ ν : Type} (sys : System σ κ ν)

/-- A reported violation has a valid trace ending at a state with that violation. If the fingerprint
satisfies `System.ViewWithin`, which it does if it is injective on the reachable states, there is
no shorter trace to a violation. For what a normal result means, see `ResultSound.violations_eq_nil`
and the theorems about `Explored`. -/
@[expose] def ResultSound [fp : StateFingerprint σ σₕ] : Result σ κ σₕ ν → Prop
  | .foundViolation _ v t =>
    t.isValid sys ∧ v ∈ (sys.expand t.lastState).violations ∧
    (∀ {R : σ → σ → Prop}, sys.ViewWithin σₕ R → ∀ t' : Trace σ κ,
      t'.isValid sys → (sys.expand t'.lastState).violations ≠ [] → t.length ≤ t'.length)
  | .normal stats => ∃ reps : List σ, stats.Sound σₕ sys reps
  | .reachedDepthBound _ _ | .cancelled => True

variable {sys} in
/-- A normal result rules out violations at all reachable states. -/
theorem ResultSound.violations_eq_nil [fp : StateFingerprint σ σₕ] {stats : SearchStats κ}
    {R : σ → σ → Prop} (h : ResultSound (σₕ := σₕ) sys (.normal stats)) (h_view : sys.ViewWithin σₕ R) :
    ∀ s, sys.reachable s → (sys.expand s).violations = [] :=
  let ⟨_, h⟩ := h ; h.violations_eq_nil h_view

/-- The result of a finished search, with a trace for a violation, recovered in `sys` from the
search's log `look`: for some representatives, the log is sound, and so is the reason that `ctx`
records. The search has finished, so `ctx` records one. -/
def searchResult [fp : StateFingerprint σ σₕ]
  (ctx : BaseSearchContext σₕ ν) (look : LogLookup σₕ) (stats : SearchStats κ)
  (h : ∃ rep dep, LogInvariants sys look rep dep ∧ TerminationSound sys rep ctx.finished)
  (h_fin : ctx.finished.isSome) :
  Result σ κ σₕ ν :=
  match hf : ctx.finished with
  | some (.foundViolation x v) =>
    .foundViolation x v (recoverTrace sys look x (h.imp fun _ h => h.imp fun _ h => h.1) (by
      obtain ⟨rep, dep, hinv, hterm⟩ := h ; rw [hf] at hterm ; obtain ⟨s, hs, -⟩ := hterm
      exact hinv.rep_mem x (by simp [hs])))
  | some (.reachedDepthBound _) =>
    -- No violation found within depth bound; report number of states explored
    .reachedDepthBound ctx.completedDepth stats.distinctStates
  | some .cancelled =>
    -- The monitor stopped the search
    .cancelled
  | some .normal => .normal stats
  | none => absurd h_fin (by simp [hf])

/-- The result of a finished search satisfies `ResultSound` given the log and termination
invariants, what the search has closed, and the statistics of a normal end. -/
theorem searchResult_sound [fp : StateFingerprint σ σₕ]
  (ctx : BaseSearchContext σₕ ν) (look : LogLookup σₕ) (stats : SearchStats κ)
  (h : ∃ rep dep, LogInvariants sys look rep dep ∧ TerminationSound sys rep ctx.finished)
  (h_fin : ctx.finished.isSome)
  {rep : σₕ → Option σ} {dep : σₕ → Nat} {pending : σₕ → Prop} {d : Nat}
  (h_log : LogInvariants sys look rep dep) (h_closed : StableClosed sys rep dep pending d ctx.finished)
  (h_stats : ctx.finished = some .normal → ∃ reps, stats.Sound σₕ sys reps) :
  ResultSound sys (searchResult sys ctx look stats h h_fin) := by
  unfold searchResult ; split
  · rename_i x v hf
    rw [hf] at h_closed ; obtain ⟨rfl, h_closed⟩ := h_closed
    refine ⟨recoverTrace_isValid .., ?_, fun h_view t' ht' hv' => ?_⟩
    · obtain ⟨rep, dep, hinv, hterm⟩ := h ; rw [hf] at hterm ; obtain ⟨s, hs, hv⟩ := hterm
      rw [recoverTrace_lastState sys hinv hs] ; exact hv
    · rw [recoverTrace_length sys h_log]
      exact Nat.le_of_not_lt fun hlt => hv' (h_closed.violations_eq_nil h_log h_view _ ⟨t', ht', hlt, rfl⟩)
  · trivial
  · trivial
  · rename_i hf ; exact h_stats hf
  · rename_i h_none
    simp [h_none] at h_fin

end Lace
