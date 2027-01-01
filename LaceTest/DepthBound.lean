module

public import Lace
public meta import Lace

public meta section

/-! A search with a depth bound checks the states up to the bound and nothing beyond it, and it does
so whatever the number of workers. In the states at the bound it checks what the system asks for. -/

open Lace

namespace DepthBound

instance : StateView Nat Nat := ⟨id⟩

-- The search would use the hash otherwise.
instance : StateFingerprint Nat Nat := .mk

/-- The sequential search, and the parallel one with one to four workers from the first round on. -/
def configs : List (Option ParallelConfig) :=
  none :: [1, 2, 3, 4].map fun n => some { numSubTasks := n, thresholdToParallel := 1 }

/-- What a search says: the number of steps to the violation, or the number of states it has seen. -/
inductive Answer where
  | violation (steps : Nat)
  | normal (states : Nat)
  | bounded (bound states : Nat)
  | cancelled
deriving BEq, Repr

def answer (sys : System Nat Unit String) (cfg : Option ParallelConfig) (maxDepth : Option Nat) : IO Answer :=
  findReachableThen (σₕ := Nat) (ShardOf := fun V => Std.HashMap Nat V) (monitor := {})
    (opts := { maxDepth }) sys cfg fun
    | .foundViolation _ _ t, _ => pure (.violation t.length)
    | .normal stats, _ => pure (.normal stats.distinctStates)
    | .reachedDepthBound bound stats, _ => pure (.bounded bound stats.distinctStates)
    | .cancelled, _ => pure .cancelled

def check (name : String) (sys : System Nat Unit String) (expected : List (Option Nat × Answer)) : IO Unit := do
  for cfg in configs do
    for (maxDepth, expected) in expected do
      let a ← answer sys cfg maxDepth
      unless a == expected do
        throw (IO.userError s!"{name}, bound {maxDepth}, {repr cfg}: {repr a}, not {repr expected}")

/-- The system with these initial states and successors. The states in `bad` break an invariant, and those in
`stuck` have a problem of another kind, such as a deadlock. -/
def graph (init : List Nat) (next : Nat → List Nat) (bad : List Nat) (stuck : List Nat := []) :
    System Nat Unit String where
  initStates := init
  expand s := ⟨(next s).map ((), ·), (bad.filter (· == s)).map toString ++ (stuck.filter (· == s)).map toString⟩

/-- The same system, where a search checks only the invariant at its bound, as TLC does. -/
def graphTLC (init : List Nat) (next : Nat → List Nat) (bad : List Nat) (stuck : List Nat := []) :
    System Nat Unit String where
  initStates := init
  expand := (graph init next bad stuck).expand
  checkAtBound s := (bad.filter (· == s)).map toString
  checkAtBound_subset := by grind [graph]

/-! ### Single systems -/

-- `0 → 1 → 2 → 3`, where `3` has a violation. The states beyond the bound are not even looked at.
#eval check "chain" (graph [0] (fun s => [s + 1]) [3])
  [(some 0, .bounded 0 1), (some 1, .bounded 1 2), (some 2, .bounded 2 3), (some 3, .violation 3), (none, .violation 3)]

-- The chain ends at depth 3. Only a search that goes further knows that there is nothing left.
#eval check "end" (graph [0] (fun s => if s < 3 then [s + 1] else []) [])
  [(some 2, .bounded 2 3), (some 3, .bounded 3 4), (some 4, .normal 4), (none, .normal 4)]

-- A binary tree with a violation at each place of the layer at depth 2, however the workers share it.
#eval for bad in [3, 4, 5, 6] do
  check s!"tree {bad}" (graph [0] (fun s => [2 * s + 1, 2 * s + 2]) [bad])
    [(some 1, .bounded 1 3), (some 2, .violation 2), (some 3, .violation 2)]

-- The state at depth 2 has no successors, which a frontend reports as a deadlock.
#eval check "deadlock" (graph [0] (fun s => if s < 2 then [s + 1] else []) [] [2])
  [(some 1, .bounded 1 2), (some 2, .violation 2), (some 3, .violation 2)]

-- As in TLC, it takes one more layer to find the deadlock, but not to find a broken invariant.
#eval check "deadlock, as in TLC" (graphTLC [0] (fun s => if s < 2 then [s + 1] else []) [] [2])
  [(some 1, .bounded 1 2), (some 2, .bounded 2 3), (some 3, .violation 2), (none, .violation 2)]

#eval check "invariant, as in TLC" (graphTLC [0] (fun s => [s + 1]) [2])
  [(some 0, .bounded 0 1), (some 1, .bounded 1 2), (some 2, .violation 2), (some 3, .violation 2)]

#eval check "two initial states" (graph [0, 10] (fun s => [s + 1]) [10])
  [(some 0, .violation 0), (none, .violation 0)]

#eval check "no initial states" (graph [] (fun s => [s + 1]) [])
  [(some 0, .bounded 0 0), (some 1, .normal 0), (none, .normal 0)]

/-! ### Random graphs, compared with a naive search -/

/-- The states within depth `n`, computed layer by layer. -/
def within (init : List Nat) (next : Nat → List Nat) : Nat → List Nat
  | 0 => init.eraseDups
  | n + 1 => let prev := within init next n ; (prev ++ prev.flatMap next).eraseDups

/-- What a search has to say if it checks for `bad` states everywhere, and for `stuck` ones below the bound and,
if `atBound`, also there. -/
def reference (init : List Nat) (next : Nat → List Nat) (bad stuck : List Nat) (atBound : Bool) (size : Nat)
    (maxDepth : Option Nat) : Answer :=
  let depth := maxDepth.getD size
  match (List.range (depth + 1)).find? fun n => (within init next n).any fun s =>
      bad.contains s || stuck.contains s && (atBound || maxDepth != some n) with
  | some n => .violation n
  | none =>
    let states := (within init next depth).length
    match maxDepth with
    | some (n + 1) => if (within init next n).length = states then .normal states else .bounded (n + 1) states
    | some 0 => .bounded 0 states
    | none => .normal states

#eval show IO Unit from do
  let mut gen := mkStdGen 7
  for i in List.range 40 do
    let size := 12
    let mut edges : Array (List Nat) := #[]
    for _ in List.range size do
      let (a, g) := randNat gen 0 (size - 1)
      let (b, g) := randNat g 0 (size - 1)
      let (n, g) := randNat g 0 2
      gen := g
      edges := edges.push ([a, b].take n)
    let (bad, g) := randNat gen 0 (size + 3)
    let (stuck, g) := randNat g 0 (size + 3)
    gen := g
    let next s := edges.getD s []
    let bounds := none :: (List.range 7).map some
    check s!"random graph {i}" (graph [0, 1] next [bad] [stuck])
      (bounds.map fun b => (b, reference [0, 1] next [bad] [stuck] true size b))
    check s!"random graph {i}, as in TLC" (graphTLC [0, 1] next [bad] [stuck])
      (bounds.map fun b => (b, reference [0, 1] next [bad] [stuck] false size b))

/-! ### What the result proves -/

/-- If the view merges nothing, `stats.distinctStates` is the number of states within the bound. -/
example {sys : System Nat Unit String} (h : ResultSound (σₕ := Nat) sys (.reachedDepthBound bound stats) opts) :
    ∃ states : List Nat, states.Nodup ∧ (∀ s, s ∈ states ↔ sys.reachableIn (· ≤ bound) s) ∧
      stats.distinctStates = states.length := by
  obtain ⟨-, -, h_bound, rfl, -, expanded, last, h⟩ := h
  refine ⟨expanded ++ last, h.nodup, fun s => ⟨h.within _ h_bound s, ?_⟩, by simp [h.distinctStates]⟩
  rintro ⟨t, ht, hlen, rfl⟩
  have h_mem (s : Nat) (hs : s ∈ (expanded ++ last).map id) : s ∈ expanded ++ last := by simpa using hs
  cases t with
  | init i s => exact h_mem s (h.init s (List.mem_of_getElem? ht))
  | step pre i l v =>
    obtain ⟨_, hr, rfl⟩ := h.depth (.of_injectiveOn fun _ _ _ _ h => h) _ ⟨pre, ht.1, hlen, rfl⟩
    exact h_mem v ((h.closed _ hr).2 l v (List.mem_of_getElem? ht.2))

/-- The depth of a normal result is then that of the farthest reachable state. -/
example {sys : System Nat Unit String} (h : ResultSound (σₕ := Nat) sys (.normal stats) opts) :
    (∀ s, sys.reachable s → sys.reachableIn (· ≤ stats.depth) s) ∧
      (stats.depth ≠ 0 → ∃ s, sys.reachable s ∧ ¬ sys.reachableIn (· < stats.depth) s) := by
  obtain ⟨-, _, h⟩ := h
  refine ⟨fun s hs => h.expanded_depth s ((h.mem_iff fun _ _ _ _ h => h).mpr hs), fun h_ne => ?_⟩
  obtain ⟨s, hs, h_far⟩ := h.depth_reached (.of_injectiveOn fun _ _ _ _ h => h) h_ne
  exact ⟨s, h.reachable s hs, fun hs => h_far s hs rfl⟩

/-- A search of a system with a single state never says that it has got to a deeper bound. -/
example : ¬ ResultSound (σₕ := Nat) (graph [0] (fun _ => []) []) (.reachedDepthBound (n + 1) stats) opts := by
  rintro ⟨-, -, -, h_depth, -, _, _, h⟩
  obtain ⟨s, hs, h_far⟩ := h.depth_reached (.of_injectiveOn fun _ _ _ _ h => h) (by omega)
  have : s = 0 := by cases h.reachable s hs <;> simp_all [graph]
  exact h_far 0 ⟨.init 0 0, rfl, by simp [Trace.length, h_depth], rfl⟩ (this ▸ rfl)

/-- Two searches with the same options end in the same way and at the same depth, unless one is cancelled,
whatever `checkAtBound` is. -/
private theorem same_result_depth {sys : System Nat Unit String} {r r' : Result Nat Unit Nat String}
    (h : ResultSound sys r opts) (h' : ResultSound sys r' opts) :
    match r, r' with
    | .cancelled, _ | _, .cancelled => True
    | .foundViolation _ _ t, .foundViolation _ _ t' => t.length = t'.length
    | .normal s, .normal s' => s.depth = s'.depth
    | .reachedDepthBound n _, .reachedDepthBound n' _ => n = n'
    | _, _ => False := by
  have h_view {P check} : sys.ViewWithin Nat _ P check := .of_injectiveOn fun _ _ _ _ h => h
  cases r <;> cases r' <;> try trivial
  · exact Nat.le_antisymm (h.2.2.1 h_view _ h'.1 (List.ne_nil_of_mem h'.2.1))
      (h'.2.2.1 h_view _ h.1 (List.ne_nil_of_mem h.2.1))
  · exact h'.normal_foundViolation_incompatible h_view h
  · exact h'.reachedDepthBound_foundViolation_incompatible h_view h_view h
  · exact h.normal_foundViolation_incompatible h_view h'
  · obtain ⟨-, _, h⟩ := h ; obtain ⟨-, _, h'⟩ := h'
    exact Nat.le_antisymm (ReportSound.depth_le ⟨_, _, h⟩ h' h_view) (ReportSound.depth_le ⟨_, _, h'⟩ h h_view)
  · exact h.normal_reachedDepthBound_incompatible h_view h'
  · exact h.reachedDepthBound_foundViolation_incompatible h_view h_view h'
  · exact h'.normal_reachedDepthBound_incompatible h_view h
  · exact Option.some.inj (h.2.2.1.symm.trans h'.2.2.1)

/-- This system has infinitely many states. Those above `99` are bad. -/
def up : System Nat Unit String where
  initStates := [0]
  expand s := ⟨[((), s + 1)], if s < 100 then [] else ["high"]⟩

/-- The view is not injective on all states of `up`, but it is on those within depth `15`. -/
@[instance_reducible]
def mod16 : StateFingerprint Nat Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := s % 16

theorem le_of_reachableIn : up.reachableIn (· ≤ n) s → s ≤ n := by
  rintro ⟨t, ht, hlen, rfl⟩
  refine Nat.le_trans ?_ hlen ; clear hlen
  induction t <;> grind [up]

theorem mod16_injective : Lace.Function.InjectiveOn mod16.view (up.reachableIn (· ≤ 10)) := by
  intro s hs t ht h
  have := le_of_reachableIn hs ; have := le_of_reachableIn ht
  change s % 16 = t % 16 at h
  omega

/-- Whether `up` has no problem within depth `10`, with a proof. -/
def search (cfg : Option ParallelConfig) :
    Option (PLift (∀ s, up.reachableIn (· ≤ 10) s → (up.expand s).violations = [])) :=
  findReachableThen (fp := mod16) (ShardOf := fun V => Std.HashMap Nat V) (monitor := {})
    (opts := { maxDepth := some 10 }) up cfg fun
    | .reachedDepthBound 10 _, sound => some ⟨sound.1 (.of_injectiveOn (fp := mod16) mod16_injective)⟩
    | _, _ => none

theorem up_ok : ∀ s, up.reachableIn (· ≤ 10) s → (up.expand s).violations = [] :=
  ((search none).get (by native_decide)).down

theorem up_ok_parallel : ∀ s, up.reachableIn (· ≤ 10) s → (up.expand s).violations = [] :=
  ((search (some { numSubTasks := 3, thresholdToParallel := 1 })).get (by native_decide)).down

-- Besides Lean's standard axioms, there is only the one for running the search.
/--
info: 'DepthBound.up_ok_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 up_ok_parallel._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms up_ok_parallel

end DepthBound
