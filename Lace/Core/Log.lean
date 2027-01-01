module

public import Lace.Core.Basic

@[expose] public section

namespace Lace

/-! ## The log of a search

The search records, for each fingerprint it sees, how it first reached a state of that
fingerprint (`LogEntry`). The log is read as a function from fingerprints to entries
(`LogLookup`), so nothing here depends on how a search stores it. `LogInvariants` is what the
search guarantees about its log, stated in terms of the representative state `rep x` it explored
for each fingerprint `x` and the length `dep x` of the path that the log records for it
(*the search never stores either; they exist only in the proofs*).
None of this assumes `fp.view` to be injective. -/

section Helpers

variable {σ σₕ : Type}

/-- What a log records for a fingerprint, if anything. -/
abbrev LogLookup (σₕ : Type) := σₕ → Option (LogEntry σₕ)

/-- Each `step` entry of the log leads to a state nearer to an initial state, by some measure `dep`. -/
def LogLookup.Acyclic (look : LogLookup σₕ) : Prop :=
  ∃ dep : σₕ → Nat, ∀ x p i, look x = some (.step p i) → dep p < dep x

/-- `look` with `x` mapped to `e`. -/
noncomputable def lookUpdate [BEq σₕ] (look : LogLookup σₕ) (x : σₕ) (e : LogEntry σₕ) : LogLookup σₕ :=
  fun y => if x == y then some e else look y

/-- `rep` with `x` mapped to `s`. -/
noncomputable def repUpdate [BEq σₕ] (rep : σₕ → Option σ) (x : σₕ) (s : σ) : σₕ → Option σ :=
  fun y => if y == x then some s else rep y

/-- `dep` with `x` mapped to `n`. -/
noncomputable def depUpdate [BEq σₕ] (dep : σₕ → Nat) (x : σₕ) (n : Nat) : σₕ → Nat :=
  fun y => if y == x then n else dep y

end Helpers

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)

/-- What the search guarantees about its log, given `rep`, the state it explored for each
fingerprint (`none` for fingerprints it has not seen), and `dep`, the depth at which it did. Every
entry is a true record about these representatives: the parent of a `step` entry is in the log, one
step nearer to an initial state, and re-executing the recorded transition from the parent's
representative yields the entry's own representative. The log has all initial states, at depth `0`. -/
structure LogInvariants (look : LogLookup σₕ) (rep : σₕ → Option σ) (dep : σₕ → Nat) : Prop where
  rep_fp : ∀ x s, rep x = some s → fp.view s = x
  rep_mem : ∀ x, (rep x).isSome → (look x).isSome
  init_ok : ∀ x i, look x = some (.init i) →
    dep x = 0 ∧ ∃ s, rep x = some s ∧ sys.initStates[i]? = some s
  step_ok : ∀ x p i, look x = some (.step p i) →
    dep x = dep p + 1 ∧
    ∃ sp s l, rep p = some sp ∧ rep x = some s ∧ (sys.expand sp).succs[i]? = some (l, s)
  init_logged : ∀ s ∈ sys.initStates, (look (fp.view s)).isSome ∧ dep (fp.view s) = 0

namespace LogInvariants

/-- The log has the fingerprints that have a representative. -/
theorem rep_isSome_iff {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) {x : σₕ} : (look x).isSome = (rep x).isSome := by
  rw [Bool.eq_iff_iff] ; constructor
  on_goal 2=> apply h.rep_mem
  intro hx
  rw [Option.isSome_iff_exists] at hx
  obtain ⟨e, he⟩ := hx ; cases h ; cases e <;> grind

/-- Recording a fresh fingerprint `x` as reached from `p`, whose representative `sp` has
`(l, s)` as its `i`-th successor, where `x` is the fingerprint of `s`. -/
theorem update_step {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) {x p : σₕ} {l : κ} {i : Nat} {sp s : σ}
    (hx : look x = none) (hrp : rep p = some sp)
    (hi : (sys.expand sp).succs[i]? = some (l, s)) (hfp : fp.view s = x) :
    LogInvariants sys (lookUpdate look x (.step p i)) (repUpdate rep x s) (depUpdate dep x (dep p + 1)) := by
  rcases h with ⟨rep_fp, rep_mem, init_ok, step_ok, init_logged⟩
  have hpx : p ≠ x := by grind
  constructor <;> (try unfold lookUpdate) <;> (try unfold repUpdate) <;> (try unfold depUpdate) <;> grind

/-- A log that satisfies the invariant is acyclic. -/
theorem acyclic {sys : System σ κ ν} {look : LogLookup σₕ} {rep : σₕ → Option σ}
    {dep : σₕ → Nat} (h : LogInvariants sys look rep dep) : look.Acyclic :=
  ⟨dep, fun x p i hx => (h.step_ok x p i hx).1 ▸ Nat.lt_succ_self _⟩

end LogInvariants

/-! ### How far a search has got -/

/-- The representatives of the fingerprints in `P` are closed: they have no violation, and the search
has seen their successors, at most one step deeper. With the depth bound of `opts`, this is about what
`System.visitAt` says of them. -/
def ClosedOn (rep : σₕ → Option σ) (dep : σₕ → Nat) (P : σₕ → Prop) (opts : SearchOptions := {}) : Prop :=
  ∀ x s, rep x = some s → P x →
    letI e := sys.visitAt opts (dep x) s
    e.violations = [] ∧
    ∀ l v, (l, v) ∈ e.succs →
      (rep (fp.view v)).isSome ∧ dep (fp.view v) ≤ dep x + 1

/-- Which representatives are closed: all but the `pending` ones while the search runs or when it stops
early, all after a normal end below the depth bound or at the bound, where nothing is pending any more,
and those less deep than `d` after a violation that `System.visitAt` has found at that depth. -/
def StableClosed (opts : SearchOptions) (rep : σₕ → Option σ) (dep : σₕ → Nat) (pending : σₕ → Prop) (d : Nat) :
    Option (TerminationReason σₕ ν) → Prop
  | none | some .cancelled => ClosedOn sys rep dep (¬ pending ·) opts
  | some .normal => opts.atBound d = false ∧ ClosedOn sys rep dep fun _ => True
  | some (.reachedDepthBound bound) =>
    opts.maxDepth = some bound ∧ bound ≤ d ∧ (∀ x, ¬ pending x) ∧ ClosedOn sys rep dep (fun _ => True) opts
  | some (.foundViolation x v) =>
    dep x = d ∧ (∃ s, rep x = some s ∧ v ∈ (sys.visitAt opts d s).violations) ∧ ClosedOn sys rep dep (dep · < d)

/-- Closed representatives stay closed when the search has seen more. The depth bound does not matter to
those below it. -/
theorem ClosedOn.extend {rep rep' : σₕ → Option σ} {dep dep' : σₕ → Nat} {P P' : σₕ → Prop}
    {opts opts' : SearchOptions} (h : ClosedOn sys rep dep P opts)
    (hle : ∀ x s, rep x = some s → rep' x = some s ∧ dep' x = dep x)
    (hP : ∀ x s, rep' x = some s → P' x →
      rep x = some s ∧ P x ∧ opts'.atBound (dep x) = opts.atBound (dep x)) :
    ClosedOn sys rep' dep' P' opts' := by
  intro x s hx hPx
  obtain ⟨hx, hPx, hb⟩ := hP x s hx hPx
  rw [(hle x s hx).2, System.visitAt, hb]
  refine ⟨(h x s hx hPx).1, fun l v hv => ?_⟩
  obtain ⟨h1, h2⟩ := (h x s hx hPx).2 l v hv
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp h1
  grind

/-- A search ends as `endReason` says once nothing is pending, all representatives are closed, and none is
deeper than `depth`. -/
theorem ClosedOn.stableClosed_endReason {rep : σₕ → Option σ} {dep : σₕ → Nat} {P pending : σₕ → Prop}
    {opts : SearchOptions} {depth : Nat} (h : ClosedOn sys rep dep P opts) (h_none : ∀ x, ¬ pending x)
    (hP : ∀ x, (rep x).isSome → P x ∧ dep x ≤ depth) :
    StableClosed sys opts rep dep pending depth (some (opts.endReason depth)) := by
  have h_all (opts' : SearchOptions) (h' : ∀ x, dep x ≤ depth → opts'.atBound (dep x) = opts.atBound (dep x)) :
      ClosedOn sys rep dep (fun _ => True) opts' :=
    h.extend sys (fun _ _ h => ⟨h, rfl⟩) fun x s hx _ =>
      have hx' := hP x (Option.isSome_of_eq_some hx) ; ⟨hx, hx'.1, h' x hx'.2⟩
  unfold SearchOptions.endReason ; grind [StableClosed, SearchOptions.atBound]

/-! ### The violation that ends a search -/

/-- The violation that the search ended with, if any, is one of the representative of its
fingerprint. -/
def TerminationSound (rep : σₕ → Option σ) : Option (TerminationReason σₕ ν) → Prop
  | some (.foundViolation x v) => ∃ s, rep x = some s ∧ v ∈ (sys.expand s).violations
  | _ => True

omit fp in
theorem TerminationSound.mono {rep rep' : σₕ → Option σ}
    (hle : ∀ x s, rep x = some s → rep' x = some s) {r : Option (TerminationReason σₕ ν)}
    (h : TerminationSound sys rep r) : TerminationSound sys rep' r := by
  unfold TerminationSound at h ⊢ ; grind

omit fp in
theorem TerminationSound.endReason {rep : σₕ → Option σ} {opts : SearchOptions} {depth : Nat} :
    TerminationSound sys rep (some (opts.endReason depth)) := by
  unfold SearchOptions.endReason ; split <;> (try split) <;> trivial

end Lace
