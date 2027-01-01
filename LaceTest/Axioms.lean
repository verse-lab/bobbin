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
  findReachableThen (ShardOf := fun V => Std.HashMap UInt64 V) (monitor := {}) (opts := {}) sys cfg
    fun result sound => pure ⟨result, sound⟩

def searchTreeMap : IO { result : Result σ κ Nat ν // ResultSound sys result } :=
  findReachableThen (ShardOf := TreeMapShard Nat) (monitor := {}) (opts := {}) sys cfg
    fun result sound => pure ⟨result, sound⟩

def searchHAMT : IO { result : Result σ κ Nat ν // ResultSound sys result } :=
  findReachableThen (ShardOf := HAMTMapShard Nat) (monitor := {}) (opts := {}) sys cfg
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

/-! So do the theorems about what a normal result and a report mean. -/

/-- info: 'Lace.ResultSound.violations_eq_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ResultSound.violations_eq_nil

/-- info: 'Lace.ResultSound.normal_reachedDepthBound_incompatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ResultSound.normal_reachedDepthBound_incompatible

/-- info: 'Lace.ResultSound.normal_foundViolation_incompatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ResultSound.normal_foundViolation_incompatible

/-- info: 'Lace.ResultSound.reachedDepthBound_foundViolation_incompatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ResultSound.reachedDepthBound_foundViolation_incompatible

/-- info: 'Lace.ReportSound.violations_eq_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReportSound.violations_eq_nil

/-- info: 'Lace.Explored.length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Explored.length_le

/-- info: 'Lace.Explored.length_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Explored.length_unique

/-- info: 'Lace.Explored.mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Explored.mem_iff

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
