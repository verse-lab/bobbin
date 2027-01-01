module

public import LaceTest.SafetyProof.FilterLock
meta import LaceTest.SafetyProof.FilterLock

public section

/-! The search of `FilterLock.lean` as machine code. The lakefile makes that file a library with
`precompileLibrary`, so Lean loads its machine code here. Without this setting the proof would still
work, but the interpreter would run the search. -/

namespace FilterLock

theorem exclusive_6 : ∀ s, (lock 6).reachable s → s.Exclusive :=
  ((prove (some { numSubTasks := 8 }) 6).get (by native_decide)).down

/--
info: 'FilterLock.exclusive_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 exclusive_6._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms exclusive_6

end FilterLock
