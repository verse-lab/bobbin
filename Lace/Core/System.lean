module

public import Lace.Util.Enumerable

@[expose] public section

namespace Lace

/-- The result of expanding a state. -/
structure Expansion (κ σ ν ρ : Type) where
  /-- The transitions from the state, as anything that a loop can go through (`Enumerable`). -/
  succs : ρ
  /-- What is wrong with the state, including what is derived, such as a deadlock. A search stops
  if there is any, and reports the first. -/
  violations : List ν
deriving Repr, Inhabited

/-- What a search explores: states `σ`, transitions labelled by `κ`, and violations `ν` of the
frontend's own type. `ρ` is the type in which it gives the transitions from a state. -/
structure System (σ κ ν : Type) (ρ : Type := List (κ × σ)) where
  initStates : List σ
  expand : σ → Expansion κ σ ν ρ
  /-- What a search checks in the states at its depth bound (`SearchOptions.maxDepth`), which it does not
  explore further. By default these are all violations, as in any other state. With only the violations that
  do not depend on the steps from the state, such as broken invariants, a bound works as in TLC, and the
  search does not have to expand these states. -/
  checkAtBound : σ → List ν := fun s => (expand s).violations
  /-- `checkAtBound` finds nothing that `expand` does not. -/
  checkAtBound_subset : ∀ s, ∀ v ∈ checkAtBound s, v ∈ (expand s).violations := by
    first | exact fun _ _ h => h | grind

variable {σ κ ν ρ : Type} [Enumerable ρ (κ × σ)] (sys : System σ κ ν ρ)

/-- The transitions from `s` as a list, for stating things. The searches only run the loop over
`(sys.expand s).succs`. *This definition is for proofs only.* -/
noncomputable def System.succs (s : σ) : List (κ × σ) :=
  Enumerable.toList (sys.expand s).succs

/-- To take one transition by its position, a loop suffices that ends there. -/
theorem System.get?_succs (s : σ) (i : Nat) :
    Enumerable.get? (sys.expand s).succs i = (sys.succs s)[i]? :=
  Enumerable.get?_eq _ i

theorem System.succs_eq_of_list (sys : System σ κ ν) (s : σ) : sys.succs s = (sys.expand s).succs := rfl

/-- What a search sees of the state `s` at the depth bound: it checks `s`, but does not go on from it. -/
-- This would slow down the search below the bound if it's inlined.
@[noinline] def System.expandAtBound (s : σ) : Expansion κ σ ν (List (κ × σ)) :=
  ⟨[], sys.checkAtBound s⟩

/-- What a search sees of the state `s`, with the transitions as a list: all of `expand` below the depth
bound, and `expandAtBound` at it. *This definition is for proofs only.* -/
noncomputable def System.visit (atBound : Bool) (s : σ) :
    Expansion κ σ ν (List (κ × σ)) :=
  if atBound then sys.expandAtBound s else ⟨sys.succs s, (sys.expand s).violations⟩

/-- Only below the bound does a search see successors. -/
theorem System.getElem?_visit_succs {atBound : Bool} {s : σ} {i : Nat} {x : κ × σ}
    (h : (sys.visit atBound s).succs[i]? = some x) :
    atBound = false ∧ (sys.succs s)[i]? = some x := by
  cases atBound
  · exact ⟨rfl, h⟩
  · simp [visit, expandAtBound] at h

theorem System.visit_violations_subset {atBound : Bool} {s : σ} :
    ∀ v ∈ (sys.visit atBound s).violations, v ∈ (sys.expand s).violations := by
  cases atBound
  · exact fun _ h => h
  · exact sys.checkAtBound_subset s

theorem System.checkAtBound_eq_nil_of_visit {atBound : Bool} {s : σ}
    (h : (sys.visit atBound s).violations = []) : sys.checkAtBound s = [] := by
  cases atBound
  · exact List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
      have := sys.checkAtBound_subset s v hv ; simp_all [visit]
  · exact h

inductive System.reachable (sys : System σ κ ν ρ) : σ → Prop where
  | init : ∀ (s : σ), s ∈ sys.initStates → sys.reachable s
  | step : ∀ (s s' : σ) {l : κ}, sys.reachable s → (l, s') ∈ sys.succs s → sys.reachable s'

-- Not on the declaration: there, `scoped` would mean the namespace `Lace.System`.
attribute [scoped grind] System.reachable
attribute [scoped simp, scoped grind =] System.get?_succs
attribute [scoped simp, scoped grind norm] System.succs_eq_of_list

end Lace
