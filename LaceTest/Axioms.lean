module

public import Lace

-- Only the axioms matter here, so no code is generated.
public noncomputable section

/-! The guarantee of a search depends on Lean's standard axioms only.

The axioms of `findReachableThen` leave out the instances that it takes for the fingerprint and for
the shards of the seen set. So the searches below fix these to the ones that Lace provides. -/

open Lace

namespace Axioms

variable {σ κ ν : Type} [Hashable σ] [BEq κ] [Hashable κ]
  (sys : System σ κ ν) (cfg : Option ParallelConfig)

def searchHashMap : IO { result : Result σ κ UInt64 ν // ResultSound sys result } :=
  findReachableThen (ShardOf := fun V => Std.HashMap UInt64 V) (monitor := {}) sys cfg
    fun result sound => pure ⟨result, sound⟩

def searchTreeMap : IO { result : Result σ κ Nat ν // ResultSound sys result } :=
  findReachableThen (ShardOf := TreeMapShard Nat) (monitor := {}) sys cfg
    fun result sound => pure ⟨result, sound⟩

def searchHAMT : IO { result : Result σ κ Nat ν // ResultSound sys result } :=
  findReachableThen (ShardOf := HAMTMapShard Nat) (monitor := {}) sys cfg
    fun result sound => pure ⟨result, sound⟩

/-- info: 'Lace.findReachableThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findReachableThen

/-- info: 'Axioms.searchHashMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchHashMap

/-- info: 'Axioms.searchTreeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchTreeMap

/-- info: 'Axioms.searchHAMT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchHAMT

/-! So do the theorems that a search ends. -/

/--
info: 'Lace.breadthFirstSearchSequential.loop_initial_eq_repeat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms breadthFirstSearchSequential.loop_initial_eq_repeat

/-- info: 'Lace.breadthFirstSearchParallel.loop_eq_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms breadthFirstSearchParallel.loop_eq_repeat

/-- info: 'Lace.findReachableThen_eq_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findReachableThen_eq_finish

/-- info: 'Lace.findReachableThen_order_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms findReachableThen_order_irrel

end Axioms
