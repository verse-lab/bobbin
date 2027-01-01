module

public import Lace.Core.Completeness

public section

namespace Lace

/-! ## The states a search has explored -/

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] {sys : System σ κ ν}
  {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat} {R : σ → σ → Prop}

/-- What a search has explored: one reachable state for each fingerprint it has seen. Those in `pending`
are not expanded yet, and at a normal end there are none. -/
structure Explored (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)
    (expanded : List σ) (pending : List σ := []) : Prop where
  distinct : ((expanded ++ pending).map fp.view).Nodup
  reachable : ∀ s ∈ expanded ++ pending, sys.reachable s
  init : ∀ s ∈ sys.initStates, fp.view s ∈ (expanded ++ pending).map fp.view
  closed : ∀ s ∈ expanded, (sys.expand s).violations = [] ∧
    ∀ l v, (l, v) ∈ (sys.expand s).succs → fp.view v ∈ (expanded ++ pending).map fp.view

namespace Explored

variable {expanded pending reps reps' : List σ}

theorem nodup (h : Explored σₕ sys expanded pending) : (expanded ++ pending).Nodup :=
  h.distinct.of_map _ fun _ _ hne heq => hne (congrArg _ heq)

/-- A search never sees more states than are reachable. -/
theorem length_le (h : Explored σₕ sys expanded pending) {all : List σ}
    (h_all : ∀ s, sys.reachable s → s ∈ all) : expanded.length + pending.length ≤ all.length := by
  rw [← List.length_append]
  exact (List.subperm_of_subset h.nodup fun s hs => h_all s (h.reachable s hs)).length_le

/-- At a normal end, every reachable state is related to one that the search has seen. -/
theorem exists_rep (h : Explored σₕ sys reps) (h_view : sys.ViewWithin σₕ R) {s : σ}
    (hs : sys.reachable s) : ∃ r ∈ reps, R s r := by
  obtain ⟨-, h_reach, h_init, h_closed⟩ := h ; simp only [List.append_nil] at h_reach h_init h_closed
  induction hs with
  | init s hs =>
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (h_init s hs)
    exact ⟨r, hr, h_view.of_view (.init _ hs) (h_reach r hr) heq.symm⟩
  | step s v hs hv ih =>
    obtain ⟨r, hr, h_rel⟩ := ih
    obtain ⟨l', v', hv', h_rel'⟩ := h_view.step hs (h_reach r hr) h_rel hv
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp ((h_closed r hr).2 l' v' hv')
    exact ⟨u, hu, h_view.trans h_rel'
      (h_view.of_view (.step _ _ (h_reach r hr) hv') (h_reach u hu) heq.symm)⟩

/-- At a normal end, the search has seen the fingerprints of the reachable states and no others. -/
theorem mem_map_view_iff (h : Explored σₕ sys reps) (h_view : sys.ViewCongruent σₕ) {x : σₕ} :
    x ∈ reps.map fp.view ↔ ∃ s, sys.reachable s ∧ fp.view s = x := by
  constructor
  · intro hx ; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact ⟨s, h.reachable s (by simpa using hs), rfl⟩
  · rintro ⟨s, hs, rfl⟩ ; obtain ⟨r, hr, heq⟩ := h.exists_rep h_view hs
    exact heq ▸ List.mem_map_of_mem hr

/-- After a normal end, no reachable state has a violation. -/
theorem violations_eq_nil (h : Explored σₕ sys reps) (h_view : sys.ViewWithin σₕ R) :
    ∀ s, sys.reachable s → (sys.expand s).violations = [] := by
  intro s hs ; obtain ⟨r, hr, h_rel⟩ := h.exists_rep h_view hs
  exact h_view.viol hs (h.reachable r (by simpa using hr)) h_rel (h.closed r hr).1

/-- All searches that end normally have seen the same number of states. -/
theorem length_unique (h : Explored σₕ sys reps) (h' : Explored σₕ sys reps')
    (h_view : sys.ViewCongruent σₕ) : reps.length = reps'.length := by
  have h_perm : (reps.map fp.view).Perm (reps'.map fp.view) := by
    rw [List.perm_ext_iff_of_nodup (by simpa using h.distinct) (by simpa using h'.distinct)]
    intro x ; rw [h.mem_map_view_iff h_view, h'.mem_map_view_iff h_view]
  simpa using h_perm.length_eq

/-- With an injective fingerprint, a search that ends normally has seen exactly the reachable states. -/
theorem mem_iff (h : Explored σₕ sys reps) (h_inj : Function.InjectiveOn fp.view sys.reachable)
    {s : σ} : s ∈ reps ↔ sys.reachable s := by
  have h_reach : ∀ r ∈ reps, sys.reachable r := by simpa using h.reachable
  refine ⟨h_reach s, fun hs => ?_⟩
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp ((h.mem_map_view_iff (.of_injectiveOn h_inj)).mpr ⟨s, hs, rfl⟩)
  exact h_inj (h_reach r hr) hs heq ▸ hr

end Explored

/-- If the representatives in `P` are closed, the search has expanded these, and the others are pending. -/
theorem ClosedOn.exists_explored {P : σₕ → Prop} (h : ClosedOn sys rep dep P)
    (h_log : LogInvariants sys look rep dep) {keys : List σₕ} (h_nodup : keys.Nodup)
    (h_keys : ∀ x, x ∈ keys ↔ (look x).isSome) :
    ∃ expanded pending : List σ, Explored σₕ sys expanded pending ∧
      expanded.length + pending.length = keys.length ∧
      (∀ s, s ∈ expanded ↔ rep (fp.view s) = some s ∧ P (fp.view s)) ∧
      ∀ s, s ∈ pending ↔ rep (fp.view s) = some s ∧ ¬ P (fp.view s) := by
  classical
  simp only [h_log.rep_isSome_iff] at h_keys
  have h_mem (p : σₕ → Bool) (s : σ) :
      s ∈ (keys.filter p).filterMap rep ↔ rep (fp.view s) = some s ∧ p (fp.view s) := by
    simp only [List.mem_filterMap, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, hs⟩ ; obtain rfl := h_log.rep_fp x s hs ; exact ⟨hs, hx⟩
    · exact fun ⟨hs, hx⟩ => ⟨_, ⟨(h_keys _).mpr (hs ▸ rfl), hx⟩, hs⟩
  have h_map (p : σₕ → Bool) : ((keys.filter p).filterMap rep).map fp.view = keys.filter p := by
    have h_some : ∀ x ∈ keys, (rep x).isSome := fun x => (h_keys x).mp
    clear h_nodup h_keys h_mem ; induction keys with
    | nil => rfl
    | cons x keys ih =>
      rw [List.forall_mem_cons] at h_some ; obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h_some.1
      by_cases hx : p x <;> simp [hx, hs, h_log.rep_fp x s hs, ih h_some.2]
  have h_perm : (((keys.filter (P ·)).filterMap rep ++ (keys.filter (!P ·)).filterMap rep).map
      fp.view).Perm keys := by
    rw [List.map_append, h_map, h_map] ; exact List.filter_append_perm (P ·) keys
  have h_seen (s : σ) (hs : (rep (fp.view s)).isSome) := h_perm.mem_iff.mpr ((h_keys (fp.view s)).mpr hs)
  refine ⟨_, _, ⟨h_perm.nodup_iff.mpr h_nodup, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩,
    by simpa using h_perm.length_eq, by simpa using h_mem (P ·), by simpa using h_mem (!P ·)⟩
  · rw [List.mem_append, h_mem, h_mem] at hs
    exact hs.elim (h_log.rep_reachable _ ·.1) (h_log.rep_reachable _ ·.1)
  · exact h_seen s (h_log.rep_isSome_iff ▸ (h_log.init_logged s hs).1)
  · obtain ⟨hs, hx⟩ := (h_mem _ s).mp hs
    exact (h _ s hs (of_decide_eq_true hx)).imp_right fun h_succs l v hv => h_seen v (h_succs l v hv).1

end Lace
