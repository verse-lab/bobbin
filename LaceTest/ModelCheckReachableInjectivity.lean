module

public import Lace

/-! Reachable-state injectivity suffices even when an unreachable state shares
the initial state's fingerprint. Seen fingerprints must retain reachable
representatives without implying that every state with that fingerprint is reachable. -/

open Lace

namespace ModelCheckReachableInjectivity

inductive State where
  | initial | successor | unreachable
  deriving DecidableEq

instance fingerprint : StateFingerprint State Bool where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view
    | .successor => true
    | _ => false

def sys : System State Unit Empty where
  initStates := [.initial]
  expand
    | .initial => ⟨[((), .successor)], []⟩
    | _ => ⟨[], []⟩

theorem reachable_ne_unreachable {s : State} (h : sys.reachable s) :
    s ≠ .unreachable := by
  induction h with
  | init s hs => simp [sys] at hs; subst s; decide
  | step u v _ hn _ =>
    cases u <;> simp [sys] at hn
    subst v; decide

theorem injective_on_reachable : Lace.Function.InjectiveOn fingerprint.view sys.reachable := by
  intro a ha b hb heq
  have ha' := reachable_ne_unreachable ha
  have hb' := reachable_ne_unreachable hb
  cases a <;> cases b <;> simp_all

example : ¬ Function.Injective fingerprint.view := by
  intro h
  have := h (a₁ := .initial) (a₂ := .unreachable) rfl
  contradiction

abbrev Stats := LabelHashMap Unit

def initial : SequentialSearchContext State Unit Bool Empty Stats :=
  SequentialSearchContext.initial sys

structure SearchContextInvariants {σ κ σₕ ν : Type}
  [fp : StateFingerprint σ σₕ]
  (sys : System σ κ ν)
  (inQueue : σₕ → σ → Prop)
  (seen : σₕ → Prop) : Prop
where
  queue_sound        : ∀ x st, inQueue x st → sys.reachable st ∧ seen x ∧ x = fp.view st
  /-- Every seen fingerprint comes from a reachable state. Unreachable states may
      share its fingerprint even when the view is injective on reachable states. -/
  visited_sound      : ∀ x, seen x → ∃ st, sys.reachable st ∧ x = fp.view st

-- Queue and log soundness follow from the representatives, even with fingerprint collisions.
example {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
    {sys : System σ κ ν} {sctx : SequentialSearchContext σ κ σₕ ν T} {opts rep dep inTransit}
    (h : sctx.Invariants sys opts inTransit rep dep) :
    SearchContextInvariants sys (fun x st => ∃ d, ⟨x, st, d⟩ ∈ sctx.queue) (· ∈ sctx.log) := by
  constructor
  · rintro x st ⟨d, hd⟩
    have hr : rep x = some st := h.queue_rep ⟨x, st, d⟩ hd
    exact ⟨h.log_invs.rep_reachable sys hr, h.log_invs.mem_of_rep_isSome sys x (by simp [hr]),
      (h.log_invs.rep_fp x st hr).symm⟩
  · intro x hx
    have hr : (rep x).isSome := by
      rw [← h.log_invs.rep_isSome_iff sys]
      exact Std.HashMap.mem_iff_isSome_getElem?.mp hx
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hr
    exact ⟨s, h.log_invs.rep_reachable sys hs, (h.log_invs.rep_fp x s hs).symm⟩

example {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
    {Shard : Type} [Membership σₕ Shard] [MapShard σₕ (LogEntry σₕ) Shard] {numShards : PosUSize}
    {sys : System σ κ ν} {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {opts rep dep}
    (h : mctx.Invariants sys opts rep dep) :
    SearchContextInvariants sys (fun x st => ∃ item ∈ mctx.tovisit, item.fingerprint = x ∧ item.state = st)
      (· ∈ mctx.globalSeen) := by
  constructor
  · rintro _ _ ⟨item, hi, rfl, rfl⟩
    have hr := h.tovisit_rep item hi
    exact ⟨h.log_invs.rep_reachable sys hr,
      ShardedMapUSize.mem_iff_isSome_get?.mpr (h.log_invs.rep_mem _ (by simp [hr])),
      (h.log_invs.rep_fp _ _ hr).symm⟩
  · intro x hx
    have hr : (rep x).isSome := by
      rw [← h.log_invs.rep_isSome_iff sys]
      exact ShardedMapUSize.mem_iff_isSome_get?.mp hx
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hr
    exact ⟨s, h.log_invs.rep_reachable sys hs, (h.log_invs.rep_fp x s hs).symm⟩

-- What a worker finds is sound in the same way, if the states that it processes are reachable.
example {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
    {Shard : Type} [Membership σₕ Shard] {numShards : PosUSize} {sys : System σ κ ν}
    {globalSeen : MapReduceGlobalSeen σₕ Shard numShards} {lctx : MapReduceSearchContextLocal σ κ σₕ ν T}
    {inTransit visited} (h : lctx.Invariants sys globalSeen inTransit visited)
    (h_visited : ∀ item, visited item → sys.reachable item.state) :
    SearchContextInvariants sys (fun x st => ∃ item ∈ lctx.queue, item.fingerprint = x ∧ item.state = st)
      (fun x => ∃ item ∈ lctx.queue, item.fingerprint = x) := by
  have hq : ∀ item ∈ lctx.queue, sys.reachable item.state ∧ item.fingerprint = fp.view item.state := by
    intro item hi
    obtain ⟨src, l, i, hsrc, hs, he⟩ := h.entries_sound item hi
    exact ⟨.step _ _ (h_visited src hsrc) (List.mem_of_getElem? hs), congrArg (·.fingerprint) he⟩
  constructor
  · rintro _ _ ⟨item, hi, rfl, rfl⟩
    exact ⟨(hq item hi).1, ⟨item, hi, rfl⟩, (hq item hi).2⟩
  · rintro _ ⟨item, hi, rfl⟩
    exact ⟨item.state, hq item hi⟩

-- The unreachable state has a seen fingerprint, but is still unreachable.
example : fingerprint.view State.unreachable ∈ initial.log := by
  obtain ⟨_, _, h⟩ := SequentialSearchContext.initial_invs (fp := fingerprint) (T := Stats) (opts := {}) sys
  exact Std.HashMap.mem_iff_isSome_getElem?.mpr (h.log_invs.init_logged .initial (by simp [sys])).1

example : ¬ sys.reachable .unreachable := fun h => reachable_ne_unreachable h rfl

example {sctx : SequentialSearchContext State Unit Bool Empty Stats} {opts}
    (h : ∃ rep dep, sctx.Invariants sys opts none rep dep)
    (h_finished : sctx.base.finished = some .normal) :
    ∀ s, sys.reachable s → fingerprint.view s ∈ sctx.log :=
  SequentialSearchContext.bfs_completeness sys h h_finished (.of_injectiveOn injective_on_reachable)

example {Shard : Type} [Membership Bool Shard] [MapShard Bool (LogEntry Bool) Shard]
    {numShards : PosUSize}
    {mctx : MapReduceSearchContextMain State Unit Bool Empty Stats Shard numShards} {opts}
    (h : ∃ rep dep, mctx.Invariants sys opts rep dep)
    (h_finished : mctx.base.finished = some .normal) :
    ∀ s, sys.reachable s → fingerprint.view s ∈ mctx.globalSeen :=
  MapReduceSearchContextMain.bfs_completeness h h_finished (.of_injectiveOn injective_on_reachable)

end ModelCheckReachableInjectivity
