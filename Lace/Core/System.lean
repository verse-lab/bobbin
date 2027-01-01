module

@[expose] public section

namespace Lace

/-- The result of expanding a state. -/
structure Expansion (κ σ ν : Type) where
  succs : List (κ × σ)
  /-- What is wrong with the state, including what is derived, such as a deadlock. A search stops
  if there is any, and reports the first. -/
  violations : List ν
deriving Repr, Inhabited

/-- What a search explores: states `σ`, transitions labelled by `κ`, and violations `ν` of the
frontend's own type. -/
structure System (σ κ ν : Type) where
  initStates : List σ
  expand : σ → Expansion κ σ ν
  /-- What a search checks in the states at its depth bound (`SearchOptions.maxDepth`), which it does not
  explore further. By default these are all violations, as in any other state. With only the violations that
  do not depend on the steps from the state, such as broken invariants, a bound works as in TLC, and the
  search does not have to expand these states. -/
  checkAtBound : σ → List ν := fun s => (expand s).violations
  /-- `checkAtBound` finds nothing that `expand` does not. -/
  checkAtBound_subset : ∀ s, ∀ v ∈ checkAtBound s, v ∈ (expand s).violations := by
    first | exact fun _ _ h => h | grind

/-- What a search sees of the state `s`: at the depth bound it checks `s`, but does not go on from it. -/
@[inline] def System.visit (sys : System σ κ ν) (atBound : Bool) (s : σ) : Expansion κ σ ν :=
  if atBound then last else sys.expand s
where
  -- This would slow down the search below the bound if it's inlined.
  @[noinline] last : Expansion κ σ ν := ⟨[], sys.checkAtBound s⟩

/-- Only below the bound does a search see successors. -/
theorem System.getElem?_visit_succs (sys : System σ κ ν) {atBound : Bool} {s : σ} {i : Nat} {x : κ × σ}
    (h : (sys.visit atBound s).succs[i]? = some x) :
    atBound = false ∧ (sys.expand s).succs[i]? = some x := by
  cases atBound
  · exact ⟨rfl, h⟩
  · simp [visit, visit.last] at h

theorem System.visit_violations_subset (sys : System σ κ ν) {atBound : Bool} {s : σ} :
    ∀ v ∈ (sys.visit atBound s).violations, v ∈ (sys.expand s).violations := by
  cases atBound
  · exact fun _ h => h
  · exact sys.checkAtBound_subset s

theorem System.checkAtBound_eq_nil_of_visit (sys : System σ κ ν) {atBound : Bool} {s : σ}
    (h : (sys.visit atBound s).violations = []) : sys.checkAtBound s = [] := by
  cases atBound
  · exact List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
      have := sys.checkAtBound_subset s v hv ; simp_all [visit]
  · exact h

inductive System.reachable (sys : System σ κ ν) : σ → Prop where
  | init : ∀ (s : σ), s ∈ sys.initStates → sys.reachable s
  | step : ∀ (s s' : σ) {l : κ}, sys.reachable s → (l, s') ∈ (sys.expand s).succs → sys.reachable s'

-- Not on the declaration: there, `scoped` would mean the namespace `Lace.System`.
attribute [scoped grind] System.reachable

end Lace
