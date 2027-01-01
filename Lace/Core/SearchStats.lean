module

public import Lace.Core.Explored

@[expose] public section

namespace Lace

/-! ## What is proved of the statistics -/

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] {sys : System σ κ ν}
  {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat} {R : σ → σ → Prop}

/-- What the statistics `p` say of a search that has explored `expanded` and `pending`. Nothing is
proved of `statesFound` and `actionStats`. -/
structure SearchStats.Sound (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) (p : SearchStats κ)
    (expanded : List σ) (pending : List σ := []) (opts : SearchOptions := {}) : Prop
    extends Explored σₕ sys expanded pending where
  distinctStates : p.distinctStates = expanded.length + pending.length
  /-- The queue has all pending states, unless one of them has a violation, or the search is at its depth
  bound, where states leave the queue without being expanded. -/
  queue : p.queue = pending.length ∨ p.queue ≤ pending.length ∧
    ((∃ s ∈ pending, (sys.expand s).violations ≠ []) ∨ opts.atBound p.depth)
  /-- Every state reachable in fewer than `depth` transitions is expanded, up to `R`. -/
  depth : ∀ {R : σ → σ → Prop}, sys.ViewWithin σₕ R →
    ∀ s, sys.reachableIn (· < p.depth) s → ∃ r ∈ expanded, R s r
  /-- All these states are within the depth bound, if there is one. -/
  within : ∀ bound, opts.maxDepth = some bound → ∀ s ∈ expanded ++ pending, sys.reachableIn (· ≤ bound) s

/-- What is proved of the statistics `p` in every report of a search of `sys`
with the options `opts` to its `Monitor`. -/
def ReportSound (σₕ : Type) [fp : StateFingerprint σ σₕ] (sys : System σ κ ν) (opts : SearchOptions := {})
    (p : SearchStats κ) : Prop :=
  ∃ expanded pending : List σ, p.Sound σₕ sys expanded pending opts

/-- No state reachable in fewer than `depth` transitions has a violation. -/
theorem ReportSound.violations_eq_nil {opts : SearchOptions} {p : SearchStats κ} (h : ReportSound σₕ sys opts p)
    (h_view : sys.ViewWithin σₕ R) :
    ∀ s, sys.reachableIn (· < p.depth) s → (sys.expand s).violations = [] := by
  intro s hs
  obtain ⟨expanded, pending, h⟩ := h
  obtain ⟨r, hr, h_rel⟩ := h.depth h_view s hs
  obtain ⟨_, ht, -, rfl⟩ := hs
  exact h_view.viol ht.reachable (h.reachable r (List.mem_append_left _ hr)) h_rel (h.closed r hr).1

/-- The statistics `p` of a search are sound at any moment. At a normal end nothing is pending, and at the
depth bound the queue is empty. `keys` are the fingerprints in its log, and `queue` those in its queue. -/
theorem StableClosed.stats_sound {opts : SearchOptions} {pending : σₕ → Prop}
    {finished : Option (TerminationReason σₕ ν)}
    {p : SearchStats κ} (h : StableClosed sys opts rep dep pending p.depth finished)
    (h_term : TerminationSound sys rep finished) (h_log : LogInvariants sys look rep dep)
    {keys queue : List σₕ} (h_keys : ∀ x, x ∈ keys ↔ (look x).isSome) (h_keys_nodup : keys.Nodup)
    (h_distinct : p.distinctStates = keys.length)
    (h_queue : ∀ x, x ∈ queue ↔ pending x) (h_queue_nodup : queue.Nodup) (h_size : p.queue = queue.length)
    (h_queue_dep : ∀ x ∈ queue, (rep x).isSome ∧ p.depth ≤ dep x)
    (h_deeper : ∀ x, (rep x).isSome → p.depth < dep x → x ∈ queue)
    (h_bound : ∀ bound, opts.maxDepth = some bound → p.depth ≤ bound ∧ ∀ x, (rep x).isSome → dep x ≤ bound)
    (h_empty : finished = some .normal → queue = []) :
    ReportSound σₕ sys opts p ∧ (finished = some .normal → ∃ reps, p.Sound σₕ sys reps) ∧
      ∀ bound, finished = some (.reachedDepthBound bound) → p.depth = bound ∧ p.queue = 0 := by
  -- the search has expanded all but the queue and what is at the depth bound, or all that is less deep
  -- than a violation
  obtain ⟨P, h_closed, h_lt, h_mem, h_all, h_rest⟩ : ∃ P, ClosedOn sys rep dep P ∧
      (∀ x, dep x < p.depth → P x) ∧ (∀ x ∈ queue, ¬ P x) ∧ (finished = some .normal → ∀ x, P x) ∧
      ((∀ x, (rep x).isSome → ¬ P x → x ∈ queue) ∨
        (∃ x s, rep x = some s ∧ (sys.expand s).violations ≠ []) ∨ opts.atBound p.depth) := by
    have h_below {P} (h : ClosedOn sys rep dep P opts) :
        ClosedOn sys rep dep fun x => P x ∧ opts.atBound (dep x) = false :=
      h.extend sys (fun _ _ h => ⟨h, rfl⟩) fun _ _ hx hP => ⟨hx, hP.1, hP.2.symm⟩
    match finished with
    | some (.foundViolation ..) => exact ⟨_, h.2, by grind [TerminationSound]⟩
    | some .normal => exact ⟨_, h, by grind⟩
    | none | some .cancelled => exact ⟨_, h_below h, by grind [SearchOptions.atBound_eq_false_iff]⟩
    | some (.reachedDepthBound _) =>
      obtain ⟨_, _, _, h⟩ := h ; exact ⟨_, h_below h, by grind [SearchOptions.atBound_eq_false_iff]⟩
  obtain ⟨expanded, pending, h_explored, h_length, h_expanded, h_pending⟩ :=
    h_closed.exists_explored h_log h_keys_nodup h_keys
  have h_view {x s} (hs : rep x = some s) := h_log.rep_fp x s hs
  have h_queue_le : queue.length ≤ (pending.map fp.view).length := by
    refine (List.subperm_of_subset h_queue_nodup fun x hx => ?_).length_le
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h_queue_dep x hx).1
    obtain rfl := h_view hs ; exact List.mem_map_of_mem ((h_pending s).mpr ⟨hs, h_mem _ hx⟩)
  have h_sound : p.Sound σₕ sys expanded pending opts := {
    h_explored with
    distinctStates := h_distinct.trans h_length.symm
    queue := by
      rw [h_size] ; rw [List.length_map] at h_queue_le
      refine h_rest.imp (fun h_rest => Nat.le_antisymm h_queue_le ?_) fun h_rest =>
        ⟨h_queue_le, h_rest.imp_left fun ⟨x, s, hs, hv⟩ => ⟨s, ?_, hv⟩⟩
      · rw [← List.length_map (f := fp.view)]
        refine (List.subperm_of_subset ?_ fun x hx => ?_).length_le
        · have := h_explored.distinct ; rw [List.map_append, List.nodup_append] at this ; exact this.2.1
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          have hs := (h_pending s).mp hs ; exact h_rest _ (by simp [hs.1]) hs.2
      · obtain rfl := h_view hs ; exact (h_pending s).mpr ⟨hs, fun hP => hv (h_closed _ s hs hP).1⟩
    depth := by
      rintro R h_within _ ⟨t, ht, hlt, rfl⟩
      have h_closed' : ClosedOn sys rep dep (dep · < p.depth) := fun x s hs hd => h_closed x s hs (h_lt x hd)
      obtain ⟨s, hs, hd, h_rel⟩ := h_closed'.exists_rep h_log (h_within.mono fun _ h => h.reachable) t ht
        (Nat.le_of_lt hlt)
      exact ⟨s, (h_expanded s).mpr ⟨hs, h_lt _ (Nat.lt_of_le_of_lt hd hlt)⟩, h_rel⟩
    within := fun bound hb s hs => by
      rw [List.mem_append, h_expanded, h_pending, ← and_or_left] at hs
      exact h_log.rep_reachableIn _ hs.1 ((h_bound bound hb).2 _ (by simp [hs.1])) }
  have h_nil (h_normal : finished = some .normal) : pending = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun s hs => ((h_pending s).mp hs).2 (h_all h_normal _)
  refine ⟨⟨_, _, h_sound⟩, fun h_normal => ⟨expanded, ?_⟩, fun bound hf => ?_⟩
  · obtain rfl := h_nil h_normal
    exact { h_sound with queue := .inl (by simp [h_size, h_empty h_normal]), within := nofun }
  · subst hf ; obtain ⟨hb, h_le, h_none, -⟩ := h
    have : queue = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => h_none x ((h_queue x).mp hx)
    exact ⟨Nat.le_antisymm (h_bound bound hb).1 h_le, by simp [h_size, this]⟩

end Lace
