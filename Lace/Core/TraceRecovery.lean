module

public import Lace.Core.Log
public import Lace.Core.Trace

@[expose] public section

namespace Lace

/-! ## Trace recovery

`retrace` walks the entries of a log back to an initial state, and `rebuild` re-executes the system
along the positions they record. `LogInvariants` makes recovery total, and the recovered trace end
at `rep x` after `dep x` transitions. None of this assumes `fp.view` to be injective; a collision
costs the search completeness (it drops a state), never the soundness of the trace it reports. -/

variable {σ κ σₕ ν ρ : Type} [Enumerable ρ (κ × σ)] (sys : System σ κ ν ρ)

/-- The path recorded in the log from `x` back to an initial state: the position of that
initial state in `sys.initStates`, then the position of each transition among the successors of
its pre-state, in path order. Looks only at the log. -/
def retrace (look : LogLookup σₕ) (h : look.Acyclic) (x : σₕ) (acc : List Nat) :
    Option (Nat × List Nat) :=
  match _ : look x with
  | some (.init i) => some (i, acc)
  | some (.step p i) => retrace look h p (i :: acc)
  | none => none
termination_by h.choose x
decreasing_by exact h.choose_spec _ _ _ ‹_›

/-- Extend `t` by re-executing the system along `path`. -/
def rebuildFrom (path : List Nat) (t : Trace σ κ) : Option (Trace σ κ) :=
  path.foldlM (init := t) fun t i => do
    let (l, s) ← Enumerable.get? (sys.expand t.lastState).succs i
    return .step t i l s

/-- The trace that starts at `sys.initStates[initIdx]` and follows `path`. -/
def rebuild (initIdx : Nat) (path : List Nat) : Option (Trace σ κ) := do
  let s ← sys.initStates[initIdx]?
  rebuildFrom sys path (.init initIdx s)

/-- The trace from an initial state to the state the search explored for `x`, as the log
records it. Pure; `recoverTrace` is the version that cannot fail. -/
def recoverTrace? (look : LogLookup σₕ) (h : look.Acyclic) (x : σₕ) : Option (Trace σ κ) :=
  (retrace look h x []).bind fun (i, path) => rebuild sys i path

/-! ### Validity of rebuilt traces, unconditionally -/

theorem rebuildFrom_isValid : ∀ (path : List Nat) (t t' : Trace σ κ),
    t.isValid sys → rebuildFrom sys path t = some t' → t'.isValid sys := by
  intro path
  induction path with
  | nil => intro t t' hv h ; simp [rebuildFrom] at h ; subst h ; exact hv
  | cons i path ih =>
    intro t t' hv h
    simp only [rebuildFrom, List.foldlM_cons, bind_assoc, pure_bind] at h
    obtain ⟨⟨l, s⟩, hget, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih (.step t i l s) _ ⟨hv, sys.get?_succs _ i ▸ hget⟩ h

theorem rebuild_isValid {initIdx : Nat} {path : List Nat} {t : Trace σ κ}
    (h : rebuild sys initIdx path = some t) : t.isValid sys := by
  unfold rebuild at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  exact rebuildFrom_isValid sys _ (.init initIdx s) _ hs h

theorem recoverTrace?_isValid {look : LogLookup σₕ} {hl : look.Acyclic} {x : σₕ} {t : Trace σ κ}
    (h : recoverTrace? sys look hl x = some t) : t.isValid sys := by
  unfold recoverTrace? at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨i, path⟩, _, h⟩ := h
  exact rebuild_isValid sys h

/-! ### Recovery from a log that satisfies the invariant -/

variable [fp : StateFingerprint σ σₕ]

/-- Under the invariant, retracing `x` succeeds, and rebuilding the path ends at the
representative of `x` after `dep x` transitions. By induction on a bound on `dep x`. -/
theorem retrace_rebuild {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) :
    ∀ (e : LogEntry σₕ) (x : σₕ) (acc : List Nat),
      look x = some e →
      ∃ i path t s,
        retrace look h.acyclic x acc = some (i, path ++ acc) ∧
        rebuild sys i path = some t ∧
        rep x = some s ∧ t.lastState = s ∧ t.length = dep x := by
  rcases h with ⟨rep_fp, rep_mem, init_ok, step_ok, -⟩
  intro e x ; rcases e with i | ⟨p, i⟩
  on_goal 1=>
    intro acc hx
    obtain ⟨hd, s, hs, hi⟩ := init_ok x i hx
    refine ⟨i, [], .init i s, s, ?_, ?_, hs, rfl, hd.symm⟩
    · rw [retrace, hx] ; rfl
    · simp [rebuild, hi, rebuildFrom]
  have (eq := hd) d := dep x
  revert x hd ; induction d using Nat.strongRecOn generalizing p i
  rename_i d ih ; intro x hd acc hx ; subst d
  obtain ⟨hdep, sp, s, l, hsp, hs, hi⟩ := step_ok x p i hx
  rcases hp : look p with _ | (i' | ⟨p', i'⟩)
  · grind [rep_mem p]
  · obtain ⟨hdp, sp_, hsp_, hi'⟩ := init_ok _ _ hp
    simp [hsp] at hsp_ ; subst sp_
    exists i', [i]
    simp [rebuild, hi', rebuildFrom, Trace.lastState, Trace.length, hi, hs, hdep, hdp]
    rw [retrace, hx] ; dsimp ; rw [retrace, hp]
  · specialize ih (dep p) (by omega) _ _ _ rfl (i :: acc) hp
    obtain ⟨ip, pathp, tp, sp_, hret, hreb, hsp_, hlast, hlen⟩ := ih
    simp [hsp] at hsp_ ; subst sp_
    exists ip, pathp ++ [i], .step tp i l s, s
    split_ands <;> try grind
    · rw [retrace, hx] ; simp [hret]
    · simp only [rebuild, Option.bind_eq_bind, Option.bind_eq_some_iff] at hreb ⊢
      obtain ⟨s0, hs0, hreb⟩ := hreb
      refine ⟨s0, hs0, ?_⟩
      unfold rebuildFrom at hreb ⊢
      rw [List.foldlM_append, hreb]
      grind

theorem recoverTrace?_complete {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) {x : σₕ} (hx : (look x).isSome) :
    ∃ t s, recoverTrace? sys look h.acyclic x = some t ∧ rep x = some s ∧ t.lastState = s ∧ t.length = dep x := by
  rw [Option.isSome_iff_exists] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨i, path, t, s, hret, hreb, hs, hlast⟩ := retrace_rebuild sys h e x [] he
  exact ⟨t, s, by simp [recoverTrace?, hret, hreb], hs, hlast⟩

-- NOTE: This could be proved in `Log.lean` by induction on `dep x`. Here we can use
-- `recoverTrace?` to obtain a valid trace ending at the representative and infer reachability.
theorem LogInvariants.rep_reachableIn {look rep dep} (h : LogInvariants sys look rep dep) {x : σₕ} {s : σ}
    (hs : rep x = some s) {P : Nat → Prop} (hP : P (dep x)) : sys.reachableIn P s := by
  obtain ⟨t, _, ht, hs', hlast, hlen⟩ := recoverTrace?_complete sys h (h.rep_mem x (by simp [hs]))
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  exact ⟨t, recoverTrace?_isValid sys ht, hlen ▸ hP, hlast⟩

theorem LogInvariants.rep_reachable {look rep dep} (h : LogInvariants sys look rep dep) {x : σₕ} {s : σ}
    (hs : rep x = some s) : sys.reachable s :=
  (h.rep_reachableIn sys hs (P := fun _ => True) trivial).reachable

/-- The trace from an initial state to the state the search explored for `x`. Total: the invariant
says the log records such a trace. -/
def recoverTrace (look : LogLookup σₕ) (x : σₕ)
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) : Trace σ κ :=
  (recoverTrace? sys look (h.elim fun _ h => h.elim fun _ h => h.acyclic) x).get (by
    obtain ⟨rep, dep, h⟩ := h
    obtain ⟨t, _, ht, -⟩ := recoverTrace?_complete sys h hx
    simp [ht])

theorem recoverTrace_isValid {look : LogLookup σₕ} {x : σₕ}
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) :
    (recoverTrace sys look x h hx).isValid sys :=
  recoverTrace?_isValid sys (Option.some_get _).symm

/-- The recovered trace ends at the representative of `x`, for any representatives that the log
is sound for. -/
theorem recoverTrace_lastState {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (hrep : LogInvariants sys look rep dep) {x : σₕ} {s : σ} (hs : rep x = some s)
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) :
    (recoverTrace sys look x h hx).lastState = s := by
  obtain ⟨t, s', ht, hs', hlast⟩ := recoverTrace?_complete sys hrep hx
  simp only [recoverTrace, ht, Option.get_some] ; grind

/-- The recovered trace has `dep x` transitions, for any depths that the log is sound for. -/
theorem recoverTrace_length {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (hdep : LogInvariants sys look rep dep) {x : σₕ}
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) :
    (recoverTrace sys look x h hx).length = dep x := by
  obtain ⟨t, _, ht, -, -, hlen⟩ := recoverTrace?_complete sys hdep hx
  simp only [recoverTrace, ht, Option.get_some, hlen]

end Lace
