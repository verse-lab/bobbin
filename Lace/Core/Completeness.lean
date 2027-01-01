module

public import Lace.Core.TraceRecovery
public import Lace.Util.Function

@[expose] public section

namespace Lace

/-! ## What a search has not missed

A search explores one representative of each fingerprint, and drops all other states that share it.
`StableClosed` says how far it has got with the representatives, and assumes nothing about `fp.view`.
What this means for the dropped states depends on `System.ViewWithin`, and follows in the same way
for every search. -/

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] {sys : System σ κ ν}
  {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat} {R : σ → σ → Prop}

/-- States with the same fingerprint are related by `R`, and related states behave alike. Then a search
that drops one of them misses nothing. For example, `R` can say that two states are the same up to the
names of the processes.

For a search with a depth bound, `P` can be the states within the bound instead of all reachable ones,
and `check` can be `sys.checkAtBound` instead of the violations of `expand`. -/
structure System.ViewWithin (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)
    (R : σ → σ → Prop) (P : σ → Prop := sys.reachable)
    (check : σ → List ν := fun s => (sys.expand s).violations) : Prop where
  of_view : ∀ {s t}, P s → P t → fp.view s = fp.view t → R s t
  trans : ∀ {s t u}, R s t → R t u → R s u
  viol : ∀ {s t}, P s → P t → R s t → check t = [] → check s = []
  step : ∀ {s t}, P s → P t → R s t → ∀ {l v}, (l, v) ∈ (sys.expand s).succs →
    ∃ l' v', (l', v') ∈ (sys.expand t).succs ∧ R v v'

/-- Reachable states with the same fingerprint agree on whether they have a violation, and on the
fingerprints of their successors. Then all searches see the same fingerprints. -/
abbrev System.ViewCongruent (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) : Prop :=
  sys.ViewWithin σₕ fun s t => fp.view s = fp.view t

/-- An injective fingerprint satisfies the condition: no two reachable states share one. -/
theorem System.ViewWithin.of_injectiveOn {P : σ → Prop} {check : σ → List ν}
    (h : Function.InjectiveOn fp.view P) :
    sys.ViewWithin σₕ (fun s t => fp.view s = fp.view t) P check where
  of_view _ _ := id
  trans := Eq.trans
  viol hs ht heq := h hs ht heq ▸ id
  step hs ht heq _ _ hv := h hs ht heq ▸ ⟨_, _, hv, rfl⟩

theorem System.ViewWithin.mono {P Q : σ → Prop} {check : σ → List ν}
    (h : sys.ViewWithin σₕ R P check) (hle : ∀ s, Q s → P s) : sys.ViewWithin σₕ R Q check where
  of_view hs ht := h.of_view (hle _ hs) (hle _ ht)
  trans := h.trans
  viol hs ht := h.viol (hle _ hs) (hle _ ht)
  step hs ht := h.step (hle _ hs) (hle _ ht)

/-- If all representatives less deep than `n` are closed, the last state of every execution with at most
`n` transitions is related to a representative, no deeper than the execution is long. -/
theorem ClosedOn.exists_rep {n : Nat} {check : σ → List ν} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep)
    (h_view : sys.ViewWithin σₕ R (sys.reachableIn (· ≤ n)) check) :
    ∀ t : Trace σ κ, t.isValid sys → t.length ≤ n →
      ∃ s, rep (fp.view s) = some s ∧ dep (fp.view s) ≤ t.length ∧ R t.lastState s
  | .init i s, ht, _ => by
    have hs := List.mem_of_getElem? ht
    obtain ⟨h1, h2⟩ := h_log.init_logged s hs
    rw [h_log.rep_isSome_iff, Option.isSome_iff_exists] at h1 ; obtain ⟨r, hr⟩ := h1
    have heq := h_log.rep_fp _ _ hr
    exact ⟨r, heq ▸ hr, heq ▸ Nat.le_of_eq h2,
      h_view.of_view ⟨_, ht, Nat.zero_le _, rfl⟩ (h_log.rep_reachableIn _ hr (by omega)) heq.symm⟩
  | .step pre i l v, ⟨hpre, hi⟩, hlen => by
    rw [Trace.length] at hlen
    obtain ⟨s, hs, hd, h_rel⟩ := h.exists_rep h_log h_view pre hpre (by omega)
    obtain ⟨l', v', hv', h_rel'⟩ := h_view.step ⟨pre, hpre, by omega, rfl⟩
      (h_log.rep_reachableIn _ hs (by omega)) h_rel (List.mem_of_getElem? hi)
    obtain ⟨h1, h2⟩ := (h _ s hs (by omega)).2 l' v' hv'
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
    have heq := h_log.rep_fp _ _ hr
    exact ⟨r, heq ▸ hr, heq ▸ Nat.le_trans h2 (Nat.succ_le_succ hd), h_view.trans h_rel'
      (h_view.of_view (.step (h_log.rep_reachableIn _ hs (by omega)) hv')
        (h_log.rep_reachableIn _ hr (by omega)) heq.symm)⟩

/-- If all representatives are closed, the search has seen all reachable states. -/
theorem ClosedOn.isSome_of_reachable (h : ClosedOn sys rep dep fun _ => True)
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewCongruent σₕ) {s : σ}
    (hs : sys.reachable s) : (look (fp.view s)).isSome := by
  obtain ⟨t, ht, rfl⟩ := hs.exists_trace
  obtain ⟨_, hs, -, heq⟩ := exists_rep (fun x s hx _ => h x s hx trivial) h_log
    (h_view.mono fun _ h => h.reachable) t ht (Nat.le_refl _)
  exact h_log.rep_mem _ (by simp [heq, hs])

-- CHECK The following two theorems seem similar, can we merge them?

/-- If all representatives less deep than `n` are closed, no state reachable in fewer than `n`
transitions has a violation. -/
theorem ClosedOn.violations_eq_nil {n : Nat} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewWithin σₕ R (sys.reachableIn (· ≤ n))) :
    ∀ s, sys.reachableIn (· < n) s → (sys.expand s).violations = [] := by
  rintro _ ⟨t, ht, hlen, rfl⟩ ; have hle := Nat.le_of_lt hlen
  obtain ⟨s, hs, hd, h_rel⟩ := h.exists_rep h_log h_view t ht hle
  exact h_view.viol ⟨t, ht, hle, rfl⟩ (h_log.rep_reachableIn _ hs (Nat.le_trans hd hle)) h_rel
    (h _ s hs (Nat.lt_of_le_of_lt hd hlen)).1

/-- If also `check` finds nothing in any representative, it finds nothing in any state reachable in at
most `n` transitions. -/
theorem ClosedOn.check_eq_nil {n : Nat} {check : σ → List ν} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep)
    (h_view : sys.ViewWithin σₕ R (sys.reachableIn (· ≤ n)) check)
    (h_check : ∀ x s, rep x = some s → check s = []) :
    ∀ s, sys.reachableIn (· ≤ n) s → check s = [] := by
  rintro _ ⟨t, ht, hlen, rfl⟩
  obtain ⟨s, hs, hd, h_rel⟩ := h.exists_rep h_log h_view t ht hlen
  exact h_view.viol ⟨t, ht, hlen, rfl⟩ (h_log.rep_reachableIn _ hs (Nat.le_trans hd hlen)) h_rel
    (h_check _ s hs)

end Lace
