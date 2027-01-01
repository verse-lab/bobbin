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
names of the processes. -/
structure System.ViewWithin (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)
    (R : σ → σ → Prop) : Prop where
  of_view : ∀ {s t}, sys.reachable s → sys.reachable t → fp.view s = fp.view t → R s t
  trans : ∀ {s t u}, R s t → R t u → R s u
  viol : ∀ {s t}, sys.reachable s → sys.reachable t → R s t →
    (sys.expand t).violations = [] → (sys.expand s).violations = []
  step : ∀ {s t}, sys.reachable s → sys.reachable t → R s t → ∀ {l v}, (l, v) ∈ (sys.expand s).succs →
    ∃ l' v', (l', v') ∈ (sys.expand t).succs ∧ R v v'

/-- Reachable states with the same fingerprint agree on whether they have a violation, and on the
fingerprints of their successors. Then all searches see the same fingerprints. -/
abbrev System.ViewCongruent (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) : Prop :=
  sys.ViewWithin σₕ fun s t => fp.view s = fp.view t

/-- An injective fingerprint satisfies the condition: no two reachable states share one. -/
theorem System.ViewWithin.of_injectiveOn (h : Function.InjectiveOn fp.view sys.reachable) :
    sys.ViewCongruent σₕ where
  of_view _ _ := id
  trans := Eq.trans
  viol hs ht heq := h hs ht heq ▸ id
  step hs ht heq _ _ hv := h hs ht heq ▸ ⟨_, _, hv, rfl⟩

/-- If all representatives less deep than `n` are closed, the last state of every execution with at most
`n` transitions is related to a representative, no deeper than the execution is long. -/
theorem ClosedOn.exists_rep {n : Nat} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewWithin σₕ R) :
    ∀ t : Trace σ κ, t.isValid sys → t.length ≤ n →
      ∃ s, rep (fp.view s) = some s ∧ dep (fp.view s) ≤ t.length ∧ R t.lastState s
  | .init i s, ht, _ => by
    have hs := List.mem_of_getElem? ht
    obtain ⟨h1, h2⟩ := h_log.init_logged s hs
    rw [h_log.rep_isSome_iff, Option.isSome_iff_exists] at h1 ; obtain ⟨r, hr⟩ := h1
    have heq := h_log.rep_fp _ _ hr
    exact ⟨r, heq ▸ hr, heq ▸ Nat.le_of_eq h2,
      h_view.of_view (.init _ hs) (h_log.rep_reachable _ hr) heq.symm⟩
  | .step pre i l v, ⟨hpre, hi⟩, hlen => by
    rw [Trace.length] at hlen
    obtain ⟨s, hs, hd, h_rel⟩ := h.exists_rep h_log h_view pre hpre (by omega)
    have h_reach := h_log.rep_reachable _ hs
    obtain ⟨l', v', hv', h_rel'⟩ := h_view.step hpre.reachable h_reach h_rel (List.mem_of_getElem? hi)
    obtain ⟨h1, h2⟩ := (h _ s hs (by omega)).2 l' v' hv'
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
    have heq := h_log.rep_fp _ _ hr
    exact ⟨r, heq ▸ hr, heq ▸ Nat.le_trans h2 (Nat.succ_le_succ hd), h_view.trans h_rel'
      (h_view.of_view (.step _ _ h_reach hv') (h_log.rep_reachable _ hr) heq.symm)⟩

/-- If all representatives are closed, the search has seen all reachable states. -/
theorem ClosedOn.isSome_of_reachable (h : ClosedOn sys rep dep fun _ => True)
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewCongruent σₕ) {s : σ}
    (hs : sys.reachable s) : (look (fp.view s)).isSome := by
  obtain ⟨t, ht, rfl⟩ := hs.exists_trace
  obtain ⟨_, hs, -, heq⟩ := exists_rep (fun x s hx _ => h x s hx trivial) h_log h_view t ht (Nat.le_refl _)
  exact h_log.rep_mem _ (by simp [heq, hs])

/-- If all representatives less deep than `n` are closed, no state reachable in fewer than `n`
transitions has a violation. -/
theorem ClosedOn.violations_eq_nil {n : Nat} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewWithin σₕ R) :
    ∀ s, sys.reachableIn (· < n) s → (sys.expand s).violations = [] := by
  rintro _ ⟨t, ht, hlen, rfl⟩
  obtain ⟨s, hs, hd, h_rel⟩ := h.exists_rep h_log h_view t ht (Nat.le_of_lt hlen)
  exact h_view.viol ht.reachable (h_log.rep_reachable _ hs) h_rel
    (h _ s hs (Nat.lt_of_le_of_lt hd hlen)).1

end Lace
