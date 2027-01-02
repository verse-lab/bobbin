module

import all LaceTest.ModelCheckNormalResult
import all Init.System.ST
import all Init.Internal.Order.Basic

/-! What it means that a search ends, in the three forms of `Lace.Termination`.

The counter proof unfolds `Exact.counter`. The `IO` proofs unfold `EST.bind` and `admissible`. -/

open Lace ModelCheckNormalResult

namespace Termination

/-! ### `Option`: the search is a total function, and decides whether a system is safe -/

section Decide

variable {σ κ σₕ ν : Type} {T : Type → Type} [LabelTable κ T] [fp : StateFingerprint σ σₕ]
  (sys : System σ κ ν) (cfg : Option ParallelConfig) {opts : SearchOptions}
  (h_finite : sys.HasFiniteReachableFingerprints σₕ opts)

def search (opts : SearchOptions) : Option { result : Result σ κ σₕ ν // ResultSound sys result opts } :=
  findReachableThen (ShardOf := HAMTMapShard σₕ) (monitor := {}) (opts := opts) sys cfg
    fun result sound => some ⟨result, sound⟩

include h_finite in
theorem search_ends : ∃ r, search (fp := fp) sys cfg opts = some r ∧ r.val.isConclusive opts :=
  let ⟨_, _, h, h_eq⟩ := findReachableThen_eq_finish sys cfg h_finite _
  ⟨_, h_eq, h⟩

def run : { result : Result σ κ σₕ ν // ResultSound sys result opts ∧ result.isConclusive opts } :=
  match h : search (fp := fp) sys cfg opts with
  | some r => ⟨r.val, r.property, by
      obtain ⟨_, h', h_concl⟩ := search_ends sys cfg h_finite ; cases h.symm.trans h' ; exact h_concl⟩
  | none => absurd h (by obtain ⟨_, h', _⟩ := search_ends sys cfg h_finite ; simp [h'])

def decideSafe (h_finite : sys.HasFiniteReachableFingerprints σₕ)
    (h_inj : Lace.Function.InjectiveOn fp.view sys.reachable) :
    Decidable (∀ s, sys.reachable s → (sys.expand s).violations = []) :=
  match run sys cfg h_finite with
  | ⟨.normal _, sound, _⟩ => .isTrue (sound.violations_eq_nil (.of_injectiveOn h_inj))
  | ⟨.foundViolation _ _ _, sound, _⟩ => .isFalse fun h =>
      List.not_mem_nil (h _ sound.1.reachable ▸ sound.2.1)

/-- With a depth bound, the search ends for any system, so this needs no condition on the number of states. -/
def decideSafeBelow (n : Nat) (h_inj : Lace.Function.InjectiveOn fp.view sys.reachable) :
    Decidable (∀ s, sys.reachableIn (· < n) s → (sys.expand s).violations = []) :=
  match run sys cfg (opts := { maxDepth := some n }) (.of_maxDepth rfl) with
  | ⟨.normal _, sound, _⟩ => .isTrue fun s hs => sound.violations_eq_nil (.of_injectiveOn h_inj) s hs.reachable
  | ⟨.reachedDepthBound _ _, sound, h⟩ => .isTrue (by
      obtain rfl : n = _ := by simpa [Result.isConclusive] using h
      exact sound.2.1 (.of_injectiveOn fun _ hs _ ht => h_inj hs.reachable ht.reachable))
  | ⟨.foundViolation _ _ t, sound, _⟩ =>
      if h : t.length < n then .isFalse fun h' => List.not_mem_nil (h' _ ⟨t, sound.1, h, rfl⟩ ▸ sound.2.1)
      else .isTrue fun s ⟨t', ht', hlt, hs⟩ => Classical.byContradiction fun hv =>
        h (Nat.lt_of_le_of_lt (sound.2.2.1 (.of_injectiveOn h_inj) t' ht' (hs ▸ hv)) hlt)

end Decide

theorem counter_mem_range (n : Nat) (s : Exact.Count) (h : (Exact.counter (n + 1)).reachable s) :
    Exact.fingerprint.view s ∈ (List.range (n + 1)).map Exact.Count.mk := by
  refine List.mem_map.mpr ⟨s.val, List.mem_range.mpr ?_, rfl⟩
  cases h with
  | init _ h => simp_all [Exact.counter]
  | step s _ _ h => simp_all [Exact.counter] ; exact Nat.mod_lt _ (Nat.succ_pos n)

theorem counter_finite (n : Nat) :
    (Exact.counter (n + 1)).HasFiniteReachableFingerprints Exact.Count (fp := Exact.fingerprint) :=
  ⟨_, counter_mem_range n⟩

#eval show IO Unit from do
  for cfg in configs do
    for (n, safe) in [(4, true), (8, false)] do
      let decided := decideSafe (fp := Exact.fingerprint) (Exact.counter (n + 1)) cfg (counter_finite n)
        fun _ _ _ _ h => h
      unless decided.decide == safe do
        throw (IO.userError s!"{repr cfg}: wrong answer for the counter modulo {n + 1}")

-- Modulo `0`, the counter never returns to a state, so infinitely many states are reachable.
#eval show IO Unit from do
  for cfg in configs do
    for (modulus, n, safe) in [(0, 0, true), (0, 4, true), (0, 7, true), (0, 8, false), (0, 20, false), (5, 20, true)] do
      let decided := decideSafeBelow (fp := Exact.fingerprint) (Exact.counter modulus) cfg n fun _ _ _ _ h => h
      unless decided.decide == safe do
        throw (IO.userError s!"{repr cfg}: wrong answer for the counter modulo {modulus} below depth {n}")

/-! ### `IO`: what an order makes of a run that never ends does not matter

An order on the actions of `IO` can let a run that never ends fail with any error `e`. -/

section Order

open Lean.Order

/-- The least action of `orderWith e`. -/
noncomputable def stuck (e : IO.Error) {α : Type} : EST IO.Error IO.RealWorld α :=
  fun w => .error e (Classical.choice ⟨w⟩)

@[reducible] def orderWith (e : IO.Error) (α : Type) : CCPO (IO α) where
  rel := PartialOrder.rel
    (α := ∀ w, FlatOrder (α := EST.Out IO.Error IO.RealWorld α) (.error e (Classical.choice ⟨w⟩)))
  rel_refl := PartialOrder.rel_refl
  rel_antisymm := PartialOrder.rel_antisymm
  rel_trans := PartialOrder.rel_trans
  has_csup h := CCPO.has_csup
    (α := ∀ w, FlatOrder (α := EST.Out IO.Error IO.RealWorld α) (.error e (Classical.choice ⟨w⟩))) h

theorem orderWith_mono (e : IO.Error) : @MonoBind IO _ fun α => (orderWith e α).toPartialOrder := by
  refine @MonoBind.mk IO _ (fun α => (orderWith e α).toPartialOrder) ?_ ?_
  · intro _ _ x y f h w
    specialize h w
    change FlatOrder.rel (EST.bind x f w) (EST.bind y f w)
    simp only [EST.bind]
    generalize x w = x at h ; generalize y w = y at h
    cases h
    · exact .bot
    · exact .refl
  · intro _ _ x f g h w
    change FlatOrder.rel (EST.bind x f w) (EST.bind x g w)
    simp only [EST.bind]
    split
    · exact h _ _
    · exact .refl

/-- A loop that never ends. -/
def spin {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] (n : Nat) : m Unit := do
  spin (n + 1)
partial_fixpoint

theorem spin_orderWith (e : IO.Error) (n : Nat) :
    @spin IO _ (orderWith e) (orderWith_mono e) n = stuck e := by
  letI := orderWith e
  haveI := orderWith_mono e
  have : ∀ n, spin (m := IO) n ⊑ (stuck e : IO Unit) := by
    apply spin.fixpoint_induct (m := IO) (motive := fun f => ∀ n, f n ⊑ (stuck e : IO Unit))
    · apply admissible_pi_apply (fun _ (x : IO Unit) => x ⊑ (stuck e : IO Unit))
      intro _ _ hc h ; exact csup_le hc h
    · exact fun f h n => h (n + 1)
  funext w
  have h := this n w
  generalize spin (m := IO) n w = r at h
  cases h <;> rfl

-- So the value of the loop depends on the order,
example : @spin IO _ (orderWith (.userError "a")) (orderWith_mono _) 0 ≠
    @spin IO _ (orderWith (.userError "b")) (orderWith_mono _) 0 := by
  rw [spin_orderWith, spin_orderWith] ; intro h
  have := congrFun h (Classical.choice inferInstance)
  simp [stuck] at this

-- and that of a search does not, whatever its monitor does: here the fingerprints are hashes.
example {σ : Type} [Hashable σ] (sys : System σ Unit String) (cfg : Option ParallelConfig)
    [Monitor Unit IO (ReportSound UInt64 sys)]
    (finish : (result : Result σ Unit UInt64 String) → ResultSound sys result → IO Unit)
    (e : IO.Error) :
    @findReachableThen _ _ _ _ _ _ IO _ _ (orderWith e) (orderWith_mono e) _ _ _ sys _
      (TreeMapShard UInt64) _ _ cfg {} _ finish =
      findReachableThen (ShardOf := TreeMapShard UInt64) (opts := {}) sys cfg finish :=
  findReachableThen_order_irrel sys cfg (StateFingerprint.ofHash_finite sys) finish ..

end Order

/-! ### Any monad: the recursion of a search has a bounded depth

`Nat.repeat F n g` is `F` nested `n` times around `g`. If a loop with the body `F` equals this for any
function `g`, its recursion ends before it gets to `g`. -/

section Depth

open Lean.Order

-- The counter modulo `n + 1` has `n + 1` states, and `n + 3` layers are enough, whatever the monitor does.
example (n : Nat) [Monitor Unit IO (ReportSound (fp := Exact.fingerprint) Exact.Count (Exact.counter (n + 1)))]
    (g) (t : Nat) :
    breadthFirstSearchSequential.loop (T := LabelHashMap Unit) (fp := Exact.fingerprint) (Exact.counter (n + 1)) {} 1000
        ⟨.initial _, SequentialSearchContext.initial_invs _⟩ t =
      Nat.repeat (breadthFirstSearchSequential.loop.body (m := IO) (Exact.counter (n + 1)) {} 1000) (n + 3) g
        ⟨.initial _, SequentialSearchContext.initial_invs _⟩ t := by
  have := breadthFirstSearchSequential.loop_initial_eq_repeat (m := IO) (T := LabelHashMap Unit)
    (updateTimeInterval := 1000) (counter_mem_range n) g t
  rwa [List.length_map, List.length_range] at this

-- With hashes as fingerprints, some number of layers is enough for any system.
example {m : Type → Type} [Monad m] [MonadTaskSpawn m] [∀ α, CCPO (m α)] [MonoBind m] {σ : Type} [Hashable σ]
    (sys : System σ Unit String) (cfg : ParallelConfig) [Monitor Unit m (ReportSound (fp := .ofHash σ) UInt64 sys)] :
    ∃ n, ∀ g mctx t,
      breadthFirstSearchParallel.loop (m := m) (T := LabelHashMap Unit) (fp := .ofHash σ)
          (Shard := TreeMapShard UInt64 (LogEntry UInt64)) sys {} cfg mctx t =
        Nat.repeat (breadthFirstSearchParallel.loop.body (fp := .ofHash σ) sys {} cfg) n g mctx t :=
  let ⟨L, hL⟩ := StateFingerprint.ofHash_finite sys
  ⟨L.length + 2, breadthFirstSearchParallel.loop_eq_repeat (fp := .ofHash σ) hL⟩

noncomputable def spinBody := bodyOf (spin (m := Option)) (by delta spin ; rfl)

theorem spinBody_repeat (g : Nat → Option Unit) : ∀ k n, Nat.repeat spinBody k g n = g (n + k)
  | 0, _ => rfl
  | k + 1, n => (spinBody_repeat g k (n + 1)).trans (by rw [Nat.add_right_comm] ; rfl)

-- For a loop that never ends, no number of layers is.
example (k n : Nat) : ¬ ∀ g, spin n = Nat.repeat spinBody k g n := by
  intro h
  have := (h fun _ => none).symm.trans (h fun _ => some ())
  rw [spinBody_repeat, spinBody_repeat] at this ; cases this

end Depth

end Termination
