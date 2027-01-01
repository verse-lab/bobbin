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
no shorter trace to a violation. The trace is within the depth bound, and if it ends at the bound,
`System.checkAtBound` finds the violation. For what a normal result means, see `ResultSound.violations_eq_nil`
and the theorems about `Explored`. A search that has reached its depth bound rules out what
`System.checkAtBound` finds at the states within the bound, by default all violations, and all violations
at those below the bound. For this the condition only has to hold within the bound. Its statistics are
sound as in a report, and its queue is empty. `opts` are the options of the search. -/
@[expose] def ResultSound [fp : StateFingerprint σ σₕ] (result : Result σ κ σₕ ν) (opts : SearchOptions := {}) : Prop :=
  match result with
  | .foundViolation _ v t =>
    t.isValid sys ∧ v ∈ (sys.expand t.lastState).violations ∧
    (∀ {R : σ → σ → Prop}, sys.ViewWithin σₕ R → ∀ t' : Trace σ κ,
      t'.isValid sys → (sys.expand t'.lastState).violations ≠ [] → t.length ≤ t'.length) ∧
    ∀ bound, opts.maxDepth = some bound →
      t.length ≤ bound ∧ (t.length = bound → v ∈ sys.checkAtBound t.lastState)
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
  (h_bound : ∀ bound, opts.maxDepth = some bound → d ≤ bound)
  (h_stats : ReportSound σₕ sys opts stats ∧
    (ctx.finished = some .normal → opts.atBound stats.depth = false ∧ ∃ reps, stats.Sound σₕ sys reps) ∧
    ∀ bound, ctx.finished = some (.reachedDepthBound bound) → stats.depth = bound ∧ stats.queue = 0) :
  ResultSound sys (searchResult sys ctx look stats h h_fin) opts := by
  unfold searchResult ; split
  · rename_i x v hf
    rw [hf] at h_closed ; obtain ⟨rfl, ⟨s, hs, hv⟩, h_closed⟩ := h_closed
    refine ⟨recoverTrace_isValid .., ?_, fun h_view t' ht' hv' => ?_, fun bound hb => ?_⟩
    · rw [recoverTrace_lastState sys h_log hs] ; exact sys.visit_violations_subset _ hv
    · rw [recoverTrace_length sys h_log]
      exact Nat.le_of_not_lt fun hlt =>
        hv' (h_closed.violations_eq_nil h_log (h_view.mono fun _ h => h.reachable) _ ⟨t', ht', hlt, rfl⟩)
    · rw [recoverTrace_length sys h_log, recoverTrace_lastState sys h_log hs]
      refine ⟨h_bound bound hb, fun heq => ?_⟩
      simpa [System.visit, System.visit.last, SearchOptions.atBound, hb, heq] using hv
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

/-! ### Some results are mutually exclusive

The following theorems rule out specific pairs of outcomes for two searches of the same system
*under the stated conditions.* -/

variable {sys} in
/-- A normal result and a depth-bound result are incompatible with the same search options. -/
theorem ResultSound.normal_reachedDepthBound_incompatible [fp : StateFingerprint σ σₕ] {opts : SearchOptions} {bound : Nat}
    {stats stats' : SearchStats κ} (h_view : sys.ViewCongruent σₕ) :
    ResultSound (σₕ := σₕ) sys (.normal stats) opts →
    ResultSound (σₕ := σₕ) sys (.reachedDepthBound bound stats') opts → False := by
  intro h ; obtain ⟨h_below, _, h⟩ := h
  rintro ⟨-, -, h_bound, rfl, -, h'⟩
  exact Nat.not_lt_of_le (h'.depth_le h h_view) (SearchOptions.atBound_eq_false_iff.mp h_below _ h_bound)

variable {sys} in
/-- A normal result and a violation result are incompatible even with different search options. -/
theorem ResultSound.normal_foundViolation_incompatible [fp : StateFingerprint σ σₕ] {opts opts' : SearchOptions} {x : σₕ} {v : ν}
    {t : Trace σ κ} {stats : SearchStats κ} {R : σ → σ → Prop} (h_view : sys.ViewWithin σₕ R) :
    ResultSound (σₕ := σₕ) sys (.normal stats) opts →
    ResultSound sys (.foundViolation x v t) opts' → False :=
  fun h h' => List.ne_nil_of_mem h'.2.1 (h.violations_eq_nil h_view _ h'.1.reachable)

variable {sys} in
/-- A depth-bound result and a violation result are incompatible with the same search options. -/
theorem ResultSound.reachedDepthBound_foundViolation_incompatible [fp : StateFingerprint σ σₕ] {opts : SearchOptions}
    {bound : Nat} {x : σₕ} {v : ν} {t : Trace σ κ} {stats : SearchStats κ} {R R' : σ → σ → Prop}
    (h_view : sys.ViewWithin σₕ R (sys.reachableIn (· ≤ bound)))
    (h_check : sys.ViewWithin σₕ R' (sys.reachableIn (· ≤ bound)) sys.checkAtBound) :
    ResultSound (σₕ := σₕ) sys (.reachedDepthBound bound stats) opts →
    ResultSound sys (.foundViolation x v t) opts → False := by
  intro h ; rintro ⟨ht, hv, -, h_within⟩
  obtain ⟨hle, hv'⟩ := h_within bound h.2.2.1
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact List.ne_nil_of_mem hv (h.2.1 h_view _ ⟨t, ht, hlt, rfl⟩)
  · exact List.ne_nil_of_mem (hv' heq) (h.1 h_check _ ⟨t, ht, hle, rfl⟩)

end Lace
