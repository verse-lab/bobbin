module

public import Lace.Core.TraceRecovery
public import Lace.Util.Function

@[expose] public section

namespace Lace

/-! ## What a search has not missed

A search explores one representative of each fingerprint, and drops all other states that share it.
`StableClosed` says how far it has got with the representatives, and assumes nothing about `fp.view`.
What this means for the dropped states depends on `System.ViewCongruent`, and follows in the same way
for every search. -/

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] {sys : System σ κ ν}
  {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}

/-- Reachable states with the same fingerprint agree on whether they have a violation, and on the
fingerprints of their successors. Then a search that drops one of them misses nothing. -/
def System.ViewCongruent (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) : Prop :=
  ∀ s t, sys.reachable s → sys.reachable t → fp.view s = fp.view t →
    ((sys.expand t).violations = [] → (sys.expand s).violations = []) ∧
    ∀ l v, (l, v) ∈ (sys.expand s).succs →
      ∃ l' v', (l', v') ∈ (sys.expand t).succs ∧ fp.view v' = fp.view v

/-- An injective fingerprint satisfies the condition: no two reachable states share one. -/
theorem System.ViewCongruent.of_injectiveOn (h : Function.InjectiveOn fp.view sys.reachable) :
    sys.ViewCongruent σₕ := by
  intro s t hs ht heq ; obtain rfl := h hs ht heq
  exact ⟨id, fun l v hv => ⟨l, v, hv, rfl⟩⟩

/-- If all representatives less deep than `n` are closed, the search has seen the last state of every
execution with at most `n` transitions, no deeper than the execution is long. -/
theorem ClosedOn.exists_rep {n : Nat} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewCongruent σₕ) :
    ∀ t : Trace σ κ, t.isValid sys → t.length ≤ n →
      ∃ s, rep (fp.view t.lastState) = some s ∧ dep (fp.view t.lastState) ≤ t.length
  | .init i s, ht, _ => by
    obtain ⟨h1, h2⟩ := h_log.init_logged s (List.mem_of_getElem? ht)
    rw [h_log.rep_isSome_iff, Option.isSome_iff_exists] at h1
    exact h1.imp fun _ h1 => ⟨h1, Nat.le_of_eq h2⟩
  | .step pre i l v, ⟨hpre, hi⟩, hlen => by
    rw [Trace.length] at hlen
    obtain ⟨s, hs, hd⟩ := h.exists_rep h_log h_view pre hpre (by omega)
    obtain ⟨l', v', hv', heq⟩ := (h_view _ s hpre.reachable (h_log.rep_reachable _ hs)
      (h_log.rep_fp _ _ hs).symm).2 l v (List.mem_of_getElem? hi)
    obtain ⟨h1, h2⟩ := (h _ s hs (by omega)).2 l' v' hv'
    rw [heq] at h1 h2
    exact (Option.isSome_iff_exists.mp h1).imp fun _ h1 =>
      ⟨h1, Nat.le_trans h2 (Nat.succ_le_succ hd)⟩

/-- If all representatives are closed, the search has seen all reachable states. -/
theorem ClosedOn.isSome_of_reachable (h : ClosedOn sys rep dep fun _ => True)
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewCongruent σₕ) {s : σ}
    (hs : sys.reachable s) : (look (fp.view s)).isSome := by
  obtain ⟨t, ht, rfl⟩ := hs.exists_trace
  obtain ⟨_, hs, -⟩ := exists_rep (fun x s hx _ => h x s hx trivial) h_log h_view t ht (Nat.le_refl _)
  exact h_log.rep_mem _ (by simp [hs])

/-- If all representatives less deep than `n` are closed, no execution with fewer than `n` transitions
ends in a state with a violation. -/
theorem ClosedOn.violations_eq_nil {n : Nat} (h : ClosedOn sys rep dep (dep · < n))
    (h_log : LogInvariants sys look rep dep) (h_view : sys.ViewCongruent σₕ) {t : Trace σ κ}
    (ht : t.isValid sys) (hlen : t.length < n) : (sys.expand t.lastState).violations = [] := by
  obtain ⟨s, hs, hd⟩ := h.exists_rep h_log h_view t ht (Nat.le_of_lt hlen)
  exact (h_view _ s ht.reachable (h_log.rep_reachable _ hs) (h_log.rep_fp _ _ hs).symm).1
    (h _ s hs (Nat.lt_of_le_of_lt hd hlen)).1

end Lace
