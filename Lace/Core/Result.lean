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
  /-- The search has got to its depth bound `depth`, and no violation was found. It has not looked at
  deeper states. -/
  | reachedDepthBound (depth : Nat) (stats : SearchStats κ)
  | cancelled
deriving Inhabited, Repr

variable {σ κ σₕ ν : Type} (sys : System σ κ ν)

/-- A reported violation has a valid trace ending at a state with that violation. If the fingerprint
satisfies `System.ViewWithin`, which it does if it is injective on the reachable states, there is
no shorter trace to a violation. For what a normal result means, see `ResultSound.violations_eq_nil`
and the theorems about `Explored`. A search that has reached its depth bound rules out what
`System.checkAtBound` finds at the states within the bound, by default all violations, and all violations
at those below the bound. For this the condition only has to hold within the bound. Its statistics are
sound as in a report, and its queue is empty. `opts` are the options of the search. -/
@[expose] def ResultSound [fp : StateFingerprint σ σₕ] (result : Result σ κ σₕ ν) (opts : SearchOptions := {}) : Prop :=
  match result with
  | .foundViolation _ v t =>
    t.isValid sys ∧ v ∈ (sys.expand t.lastState).violations ∧
    (∀ {R : σ → σ → Prop}, sys.ViewWithin σₕ R → ∀ t' : Trace σ κ,
      t'.isValid sys → (sys.expand t'.lastState).violations ≠ [] → t.length ≤ t'.length)
  | .normal stats => opts.atBound stats.depth = false ∧ ∃ reps : List σ, stats.Sound σₕ sys reps
  | .reachedDepthBound bound stats =>
    (∀ {R : σ → σ → Prop}, sys.ViewWithin σₕ R (sys.reachableIn (· ≤ bound)) sys.checkAtBound →
      ∀ s, sys.reachableIn (· ≤ bound) s → sys.checkAtBound s = []) ∧
    (∀ {R : σ → σ → Prop}, sys.ViewWithin σₕ R (sys.reachableIn (· ≤ bound)) →
      ∀ s, sys.reachableIn (· < bound) s → (sys.expand s).violations = []) ∧
    opts.maxDepth = some bound ∧ stats.depth = bound ∧ stats.queue = 0 ∧ ReportSound σₕ sys opts stats
  | .cancelled => True

variable {sys} in
/-- A normal result rules out violations at all reachable states. -/
theorem ResultSound.violations_eq_nil [fp : StateFingerprint σ σₕ] {opts : SearchOptions} {stats : SearchStats κ}
    {R : σ → σ → Prop} (h : ResultSound (σₕ := σₕ) sys (.normal stats) opts) (h_view : sys.ViewWithin σₕ R) :
    ∀ s, sys.reachable s → (sys.expand s).violations = [] :=
  let ⟨_, _, h⟩ := h ; h.violations_eq_nil h_view

variable {sys} in
/-- If a search ends normally, no search with the same options ends at the depth bound. -/
theorem ResultSound.not_reachedDepthBound [fp : StateFingerprint σ σₕ] {opts : SearchOptions} {bound : Nat}
    {stats stats' : SearchStats κ} (h : ResultSound (σₕ := σₕ) sys (.normal stats) opts)
    (h_view : sys.ViewCongruent σₕ) : ¬ ResultSound (σₕ := σₕ) sys (.reachedDepthBound bound stats') opts := by
  obtain ⟨h_below, _, h⟩ := h
  rintro ⟨-, -, h_bound, rfl, -, h'⟩
  exact Nat.not_lt_of_le (h'.depth_le h h_view) (SearchOptions.atBound_eq_false_iff.mp h_below _ h_bound)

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
  | some (.reachedDepthBound bound) => .reachedDepthBound bound stats
  | some .cancelled =>
    -- The monitor stopped the search
    .cancelled
  | some .normal => .normal stats
  | none => absurd h_fin (by simp [hf])

/-- The result of a finished search satisfies `ResultSound` given the log and termination
invariants, what the search has closed, and what is proved of its statistics. -/
theorem searchResult_sound [fp : StateFingerprint σ σₕ]
  (ctx : BaseSearchContext σₕ ν) (look : LogLookup σₕ) (stats : SearchStats κ)
  (h : ∃ rep dep, LogInvariants sys look rep dep ∧ TerminationSound sys rep ctx.finished)
  (h_fin : ctx.finished.isSome)
  {opts : SearchOptions} {rep : σₕ → Option σ} {dep : σₕ → Nat} {pending : σₕ → Prop} {d : Nat}
  (h_log : LogInvariants sys look rep dep) (h_closed : StableClosed sys opts rep dep pending d ctx.finished)
  (h_stats : ReportSound σₕ sys opts stats ∧
    (ctx.finished = some .normal → opts.atBound stats.depth = false ∧ ∃ reps, stats.Sound σₕ sys reps) ∧
    ∀ bound, ctx.finished = some (.reachedDepthBound bound) → stats.depth = bound ∧ stats.queue = 0) :
  ResultSound sys (searchResult sys ctx look stats h h_fin) opts := by
  unfold searchResult ; split
  · rename_i x v hf
    rw [hf] at h_closed ; obtain ⟨rfl, h_closed⟩ := h_closed
    refine ⟨recoverTrace_isValid .., ?_, fun h_view t' ht' hv' => ?_⟩
    · obtain ⟨rep, dep, hinv, hterm⟩ := h ; rw [hf] at hterm ; obtain ⟨s, hs, hv⟩ := hterm
      rw [recoverTrace_lastState sys hinv hs] ; exact hv
    · rw [recoverTrace_length sys h_log]
      exact Nat.le_of_not_lt fun hlt =>
        hv' (h_closed.violations_eq_nil h_log (h_view.mono fun _ h => h.reachable) _ ⟨t', ht', hlt, rfl⟩)
  · rename_i bound hf ; rw [hf] at h_closed ; obtain ⟨h_bound, -, -, h_closed⟩ := h_closed
    have h_below : ClosedOn sys rep dep (dep · < bound) := h_closed.extend sys (fun _ _ h => ⟨h, rfl⟩)
      fun x s hs hlt => ⟨hs, trivial, by grind [SearchOptions.atBound_eq_false_iff]⟩
    obtain ⟨h_report, -, h_stats⟩ := h_stats ; obtain ⟨h_depth, h_queue⟩ := h_stats bound hf
    exact ⟨fun h_view => h_below.check_eq_nil h_log h_view fun x s hs =>
      sys.checkAtBound_eq_nil_of_visit (h_closed x s hs trivial).1, h_below.violations_eq_nil h_log,
      h_bound, h_depth, h_queue, h_report⟩
  · trivial
  · rename_i hf ; exact h_stats.2.1 hf
  · rename_i h_none
    simp [h_none] at h_fin

end Lace
