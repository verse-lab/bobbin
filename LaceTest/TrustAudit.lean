import Lean
import LaceTest.Axioms

/-! The proofs are about the definitions of the search, and its compiled code comes from the same
definitions, except where a function is marked `implemented_by`, `extern`, `init` or `csimp`. Then
something else runs, and `#print axioms` does not show it. This test pins the functions of this kind
that a search runs, leaving out Lean's own library. docs/trusted.md explains them.

This file is not a `module`, so that the audit sees the definitions that Lace does not expose. -/

open Lean Compiler

namespace TrustAudit

/-- Whether `n` is from Lean's own library. This goes by module and not by name, since Lace also has
functions in namespaces such as `Array`. -/
def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => [`Init, `Std, `Lean].contains env.header.moduleNames[idx]!.getRoot
  | none => false

structure State where
  seen : NameSet := {}
  found : Array Name := #[]

/-- Follow the code that `n` runs, and collect the functions that do not run their definition. -/
partial def visit (n : Name) : StateT State CoreM Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let collect : StateT State CoreM Unit := modify fun s => { s with found := s.found.push n }
  let env ← getEnv
  if let some e := (CSimp.ext.getState env).map.find? n then
    -- A theorem says that the replacement is equal, which settles it unless it needs another axiom.
    unless (← collectAxioms e.thmName).all [``propext, ``Classical.choice, ``Quot.sound].contains do
      collect
    visit e.toDeclName
  if isCore env n then return
  if let some impl := getImplementedBy? env n then
    -- Lean generates `T.ctorIdx` and its implementation for every inductive type `T`.
    unless n matches .str _ "ctorIdx" && impl == n.str "_impl" do collect
    visit impl
  else if isExtern env n || hasInitAttr env n then
    collect
  -- Like the compiler, this takes the code of a recursive function from its `_unsafe_rec`.
  else if let some info ← LCNF.getDeclInfo? n then
    -- Proofs do not run.
    unless info matches .thmInfo _ do
      (info.value? (allowOpaque := true)).forM (·.getUsedConstants.forM visit)

/-- The functions that `roots` run and that do not run their definition, except Lean's own. -/
def audit (roots : List Name) : CoreM (Array Name) := do
  return (← (roots.forM visit).run {}).2.found

/-- info: #[] -/
#guard_msgs in
#eval audit [``Lace.breadthFirstSearchSequential]

/-- info: #[`VectorUSize.umodify] -/
#guard_msgs in
#eval audit [``Axioms.searchHashMap, ``Axioms.searchTreeMap, ``Axioms.searchHAMT]

-- The searches do not call this function. Lace provides it for the label tables of frontends.
/-- info: #[`Array.modifyInBound] -/
#guard_msgs in
#eval audit [``Vector.modify]

/-! ### Controls

One function for each way of not running the definition, to show that the audit finds them. -/

namespace Control

def same (n : Nat) : Nat := n

@[implemented_by same] def byImplementedBy (n : Nat) : Nat := n

@[extern "lace_test_by_extern"] def byExtern (n : Nat) : Nat := n

def zero : IO Nat := pure 0
@[init zero] def byInit : Nat := 0

def byCsimp (n : Nat) : Nat := n
axiom unproved : @byCsimp = @same
@[csimp] theorem byCsimp_eq : @byCsimp = @same := unproved

def all : Nat := byImplementedBy (byExtern (byCsimp byInit))

end Control

/--
info: #[`TrustAudit.Control.byImplementedBy, `TrustAudit.Control.byExtern, `TrustAudit.Control.byCsimp,
  `TrustAudit.Control.byInit]
-/
#guard_msgs in
#eval audit [``Control.all]

end TrustAudit
