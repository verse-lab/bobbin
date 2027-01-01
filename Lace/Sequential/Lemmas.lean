module

public import Lace.Core.SearchStats
public import Lace.Sequential.Context
public import Lace.Util.DedupFold
public import Lace.Util.List

public section

namespace Lace

variable {σ κ σₕ ν : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  (sys : System σ κ ν) {opts : SearchOptions}

@[expose, inline]
def initialLogAndRepresentativesCoreSequential (i : Nat)
    (acc : (List (QueueItem σₕ σ)) × Std.HashMap σₕ (LogEntry σₕ)) (s : σ) :=
  let (a, l) := acc
  let x := fp.view s
  if l.contains x then (a, l) else (⟨x, s, 0⟩ :: a, l.insert x (.init i))

@[expose, inline]
def initialLogAndRepresentativesSequential (initialStates : List σ) :
    Nat × (List (QueueItem σₕ σ)) × Std.HashMap σₕ (LogEntry σₕ) :=
  Lace.List.foldlIdxWithLengthReturned
    (f := initialLogAndRepresentativesCoreSequential)
    (init := ([], ∅)) (final := Prod.mk) initialStates

theorem initialLogAndRepresentativesSequential_eq_dedupFold (initialStates : List σ) :
    initialLogAndRepresentativesSequential initialStates =
      (initialStates.length,
        dedupFold (fun x : σ × Nat => fp.view x.1) (fun x => .init x.2)
          (fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ)) initialStates.zipIdx) := by
  rw [initialLogAndRepresentativesSequential, Lace.List.foldlIdxWithLengthReturned_eq_foldlIdx,
    List.foldlIdx_eq_foldl_zipIdx] ; simp only [Nat.zero_add] ; rfl

/-- Sequential initialization keeps the initial-state indices only in the log. -/
@[expose] def SequentialSearchContext.initial : SequentialSearchContext σ κ σₕ ν T :=
  let (eq := hres) (len, reps, log) := initialLogAndRepresentativesSequential sys.initStates
  ⟨BaseSearchContext.initial len, LabelTable.replicate (κ := κ) default, log, SizedQueue.ofListWithKnownLength reps
    ⟨log.size, by
      rw [initialLogAndRepresentativesSequential_eq_dedupFold] at hres
      simp [Prod.ext_iff] at hres
      rcases hres with ⟨-, h1, h2⟩ ; subst_vars
      rw [← Std.HashMap.length_keys]
      refine DedupFoldDescription.length_keys
        (dedupFold_description (fun x : σ × Nat => fp.view x.1)
          (fun x => (LogEntry.init x.2 : LogEntry σₕ))
          (fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ)) sys.initStates.zipIdx)
        Std.HashMap.nodup_keys ?_
      intro k ; rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?]⟩⟩

theorem SequentialSearchContext.initial_invs :
    ∃ rep dep, (SequentialSearchContext.initial (fp := fp) sys).Invariants sys opts none rep dep := by
  have h : DedupFoldDescription
      (key := fun x : σ × Nat => fp.view x.1)
      (val := fun x => (LogEntry.init x.2 : LogEntry σₕ))
      (proj := fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ))
      (lst := Prod.fst) (look := fun acc y => acc.2[y]?)
      sys.initStates.zipIdx (initialLogAndRepresentativesSequential sys.initStates).2 := by
    rw [initialLogAndRepresentativesSequential_eq_dedupFold] ; apply dedupFold_description
  simp only [SequentialSearchContext.initial, SizedQueue.ofListWithKnownLength_eq_ofList,
    BaseSearchContext.initial]
  generalize (initialLogAndRepresentativesSequential (fp := fp) sys.initStates) = res at h ⊢
  rcases h with ⟨reps, h0, h1, h2, h3, h4⟩ ; rcases res with ⟨len, states, log⟩
  dsimp only at * ; subst h0 ; simp at h3 h4
  let rep (a : σₕ) := (log[a]?).bind fun
    | .init j => sys.initStates[j]?
    | .step .. => none
  exists rep, fun _ => 0 ; dsimp [rep]
  constructor
  on_goal 1=> constructor
  all_goals (try simp [TerminationSound, StableClosed, ← SizedQueue.mem_ofList, Option.bind_eq_some_iff]) ; try grind
  · intros s hin ; simp only [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists, h4]
    simp [List.mk_mem_zipIdx_iff_getElem?] at h2
    replace ⟨i, hi⟩ := List.getElem?_of_mem hin
    obtain ⟨a, ⟨j, hj⟩, heq⟩ := h2 _ _ hi
    exact ⟨.init j, a, j, hj, heq, rfl⟩
  · intros ; subst_vars ; simp [h4] ; grind
  · simpa [SizedQueue.toList, SizedQueue.ofList, Function.comp_def] using h1
  · simp [SizedQueue.toList, SizedQueue.ofList, List.pairwise_map, List.pairwise_of_forall]
  · intro x s hx hnp ; simp [Option.bind_eq_some_iff, h4] at hx ; grind    -- all are still in the queue

theorem SequentialSearchContext.Invariants.setCancelled
  {ctx : BaseSearchContext σₕ ν} {stats : T ActionStat} {log : Std.HashMap σₕ (LogEntry σₕ)}
  {sq : SizedQueue (QueueItem σₕ σ)}
  {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h_not_finished : ctx.finished = none)
  (h : SequentialSearchContext.Invariants sys opts none ⟨ctx, stats, log, sq⟩ rep dep) :
  SequentialSearchContext.Invariants sys opts none ⟨{ ctx with finished := some .cancelled }, stats, log, sq⟩ rep dep :=
  { h with
    stable_closed := by simpa [StableClosed, h_not_finished] using h.stable_closed
    termination_sound := trivial
    terminate_empty_queue := by simp }

/-- When finishing processing a state, we move from having that state `curr`
in transit to having no state in transit, provided that `curr` has no violations
and all its neighbors have been seen. -/
theorem SequentialSearchContext.Invariants.finish_stateInTransit
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  {rep : σₕ → Option σ} {dep : σₕ → Nat} {fpSt : σₕ} {curr : σ}
  (h : sctx.Invariants sys opts (some fpSt) rep dep)
  (h_not_finished : sctx.base.finished = none)
  (h_rep : rep fpSt = some curr) (h_dep : dep fpSt = sctx.base.currentFrontierDepth)
  (h_no_violations : (sys.visitAt opts (dep fpSt) curr).violations = [])
  (h_neighbors_seen : ∀ l v, (l, v) ∈ (sys.visitAt opts (dep fpSt) curr).succs →
    (fp.view v) ∈ sctx.log) :
  sctx.Invariants sys opts none rep dep := by
  have h_closed := h.stable_closed
  refine { h with stable_closed := ?_ }
  rw [h_not_finished] at h_closed ⊢
  intro x s hx hnp
  by_cases heq : x = fpSt
  · subst x ; obtain rfl := Option.some.inj (h_rep.symm.trans hx)
    refine ⟨h_no_violations, fun l v hv => ?_⟩
    have h1 : (rep (fp.view v)).isSome := by rw [← h.log_invs.rep_isSome_iff] ; grind
    exact ⟨h1, h_dep ▸ h.dep_le _ h1⟩
  · exact h_closed x s hx (by simp at hnp ⊢ ; exact ⟨Ne.symm heq, hnp⟩)

/-- The statistics of the search so far. -/
abbrev SequentialSearchContext.stats (sctx : SequentialSearchContext σ κ σₕ ν T) : SearchStats κ :=
  sctx.base.stats sctx.actionStats sctx.queue.size sctx.log.size

/-- The statistics are sound at any moment. At a normal end nothing is pending, and at the depth bound the
queue is empty. -/
theorem SequentialSearchContext.stats_sound {sctx : SequentialSearchContext σ κ σₕ ν T}
    (h : ∃ rep dep, sctx.Invariants sys opts none rep dep) :
    ReportSound σₕ sys opts sctx.stats ∧
      (sctx.base.finished = some .normal →
        opts.atBound sctx.stats.depth = false ∧ ∃ reps, sctx.stats.Sound σₕ sys reps) ∧
      ∀ bound, sctx.base.finished = some (.reachedDepthBound bound) →
        sctx.stats.depth = bound ∧ sctx.stats.queue = 0 := by
  obtain ⟨rep, dep, h⟩ := h
  have h_queue {item} : item ∈ sctx.queue ↔ item ∈ sctx.queue.toList := SizedQueue.mem_toList ..
  refine h.stable_closed.stats_sound h.termination_sound h.log_invs
    (fun _ => Std.HashMap.mem_keys.trans Std.HashMap.mem_iff_isSome_getElem?) Std.HashMap.nodup_keys
    Std.HashMap.length_keys.symm (queue := sctx.queue.toList.map (·.fingerprint)) ?_ h.queue_nodup ?_ ?_ ?_
    h.depth_reached h.dep_le_bound ?_
  · simp [h_queue]
  · simp [SequentialSearchContext.stats, BaseSearchContext.stats, SizedQueue.toList, SizedQueue.h_size]
  · have h_sorted := (List.pairwise_cons.mp h.queue_sorted).1
    simp only [List.forall_mem_map, ← h_queue] at h_sorted ⊢
    exact fun item hi => ⟨by simp [h.queue_rep item hi], h.queue_dep item hi ▸ h_sorted item hi⟩
  · simpa [h_queue, BaseSearchContext.stats] using h.deeper_queued
  · intro hf ; have := h.terminate_empty_queue hf
    rw [SizedQueue.not_mem_iff_isEmpty] at this
    simpa [List.eq_nil_iff_forall_not_mem, ← h_queue] using this

/-- After a normal end, the search has seen all reachable states. -/
theorem SequentialSearchContext.bfs_completeness
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  (h : ∃ rep dep, sctx.Invariants sys opts none rep dep)
  (h_explore_all : sctx.base.finished = some .normal)
  (h_view : sys.ViewCongruent σₕ) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ sctx.log := by
  intro s hs ; obtain ⟨rep, dep, h⟩ := h
  have h_closed := h.stable_closed ; rw [h_explore_all] at h_closed
  exact Std.HashMap.mem_iff_isSome_getElem?.mpr (h_closed.2.isSome_of_reachable h.log_invs h_view hs)

end Lace
