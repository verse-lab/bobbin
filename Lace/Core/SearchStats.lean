module

public import Lace.Core.Explored

@[expose] public section

namespace Lace

/-! ## What is proved of the statistics -/

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] {sys : System σ κ ν}
  {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}

/-- What the statistics `p` say of a search that has explored `expanded` and `pending`. Nothing is
proved of `statesFound` and `actionStats`. -/
structure SearchStats.Sound (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) (p : SearchStats κ)
    (expanded : List σ) (pending : List σ := []) : Prop extends Explored σₕ sys expanded pending where
  distinctStates : p.distinctStates = expanded.length + pending.length
  /-- The queue has all pending states, unless one of them has a violation. -/
  queue : p.queue = pending.length ∨ p.queue ≤ pending.length ∧ ∃ s ∈ pending, (sys.expand s).violations ≠ []
  /-- Every state reachable in fewer than `depth` transitions is expanded, up to its fingerprint. -/
  depth : sys.ViewCongruent σₕ → ∀ s, sys.reachableIn (· < p.depth) s → fp.view s ∈ expanded.map fp.view

/-- What is proved of the statistics `p` in every report of a search of `sys` to its `Monitor`. -/
def ReportSound (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) (p : SearchStats κ) : Prop :=
  ∃ expanded pending : List σ, p.Sound σₕ sys expanded pending

/-- No state reachable in fewer than `depth` transitions has a violation. -/
theorem ReportSound.violations_eq_nil {p : SearchStats κ} (h : ReportSound σₕ sys p)
    (h_view : sys.ViewCongruent σₕ) :
    ∀ s, sys.reachableIn (· < p.depth) s → (sys.expand s).violations = [] := by
  intro s hs
  obtain ⟨expanded, pending, h⟩ := h
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp (h.depth h_view s hs)
  obtain ⟨_, ht, -, rfl⟩ := hs
  exact (h_view _ r ht.reachable (h.reachable r (List.mem_append_left _ hr)) heq.symm).1 (h.closed r hr).1

/-- The statistics `p` of a search are sound at any moment, and at a normal end nothing is pending.
`keys` are the fingerprints in its log, and `queue` those in its queue. -/
theorem StableClosed.stats_sound {pending : σₕ → Prop} {finished : Option (TerminationReason σₕ ν)}
    {p : SearchStats κ} (h : StableClosed sys rep dep pending p.depth finished)
    (h_term : TerminationSound sys rep finished) (h_log : LogInvariants sys look rep dep)
    {keys queue : List σₕ} (h_keys : ∀ x, x ∈ keys ↔ (look x).isSome) (h_keys_nodup : keys.Nodup)
    (h_distinct : p.distinctStates = keys.length)
    (h_queue : ∀ x, x ∈ queue ↔ pending x) (h_queue_nodup : queue.Nodup) (h_size : p.queue = queue.length)
    (h_queue_dep : ∀ x ∈ queue, (rep x).isSome ∧ p.depth ≤ dep x)
    (h_empty : finished = some .normal → queue = []) :
    ReportSound σₕ sys p ∧ (finished = some .normal → ∃ reps, p.Sound σₕ sys reps) := by
  -- the search has expanded all but the queue, or all that is less deep than a violation
  obtain ⟨P, h_closed, h_lt, h_mem, h_all, h_rest⟩ : ∃ P, ClosedOn sys rep dep P ∧
      (∀ x, dep x < p.depth → P x) ∧ (∀ x ∈ queue, ¬ P x) ∧ (finished = some .normal → ∀ x, P x) ∧
      ((∀ x, ¬ P x → x ∈ queue) ∨ ∃ x s, rep x = some s ∧ (sys.expand s).violations ≠ []) := by
    match finished with
    | some (.foundViolation ..) => exact ⟨_, h.2, by grind [TerminationSound]⟩
    | none | some .normal | some .cancelled | some (.reachedDepthBound _) => exact ⟨_, h, by grind⟩
  obtain ⟨expanded, pending, h_explored, h_length, h_expanded, h_pending⟩ :=
    h_closed.exists_explored h_log h_keys_nodup h_keys
  have h_view {x s} (hs : rep x = some s) := h_log.rep_fp x s hs
  have h_queue_le : queue.length ≤ (pending.map fp.view).length := by
    refine (List.subperm_of_subset h_queue_nodup fun x hx => ?_).length_le
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h_queue_dep x hx).1
    obtain rfl := h_view hs ; exact List.mem_map_of_mem ((h_pending s).mpr ⟨hs, h_mem _ hx⟩)
  have h_sound : p.Sound σₕ sys expanded pending := {
    h_explored with
    distinctStates := h_distinct.trans h_length.symm
    queue := by
      rw [h_size] ; rw [List.length_map] at h_queue_le
      refine h_rest.imp (fun h_rest => Nat.le_antisymm h_queue_le ?_) fun ⟨x, s, hs, hv⟩ => ⟨h_queue_le, s, ?_, hv⟩
      · rw [← List.length_map (f := fp.view)]
        refine (List.subperm_of_subset ?_ fun x hx => ?_).length_le
        · have := h_explored.distinct ; rw [List.map_append, List.nodup_append] at this ; exact this.2.1
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx ; exact h_rest _ ((h_pending s).mp hs).2
      · obtain rfl := h_view hs ; exact (h_pending s).mpr ⟨hs, fun hP => hv (h_closed _ s hs hP).1⟩
    depth := by
      rintro h_congr _ ⟨t, ht, hlt, rfl⟩
      have h_closed' : ClosedOn sys rep dep (dep · < p.depth) := fun x s hs hd => h_closed x s hs (h_lt x hd)
      obtain ⟨s, hs, hd⟩ := h_closed'.exists_rep h_log h_congr t ht (Nat.le_of_lt hlt)
      have h_eq := h_view hs ; rw [← h_eq] at hs hd ⊢
      exact List.mem_map_of_mem ((h_expanded s).mpr ⟨hs, h_lt _ (Nat.lt_of_le_of_lt hd hlt)⟩) }
  have h_nil (h_normal : finished = some .normal) : pending = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun s hs => ((h_pending s).mp hs).2 (h_all h_normal _)
  exact ⟨⟨_, _, h_sound⟩, fun h_normal => ⟨expanded, h_nil h_normal ▸ h_sound⟩⟩

end Lace
