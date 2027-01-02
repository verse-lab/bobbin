module

public import Lace.Core.System

@[expose] public section

namespace Lace

/-- A record of a finite execution. With each state comes its position in the system, as the log of
a search has it: in `initStates`, or in the `succs` of the state before. -/
inductive Trace (σ κ : Type) where
  | init (idx : Nat) (state : σ)
  /-- `pre`, then a transition labelled `label` to `state`. -/
  | step (pre : Trace σ κ) (idx : Nat) (label : κ) (state : σ)
deriving Repr, Inhabited

variable {σ κ ν ρ : Type} [Enumerable ρ (κ × σ)] {sys : System σ κ ν ρ}

namespace Trace

def lastState : Trace σ κ → σ
  | .init _ s | .step _ _ _ s => s

/-- The number of transitions. -/
def length : Trace σ κ → Nat
  | .init .. => 0
  | .step pre .. => pre.length + 1

/-- The trace is an execution of `sys`: at each recorded position, `sys` gives that state, with that label. -/
def isValid (t : Trace σ κ) (sys : System σ κ ν ρ) : Prop :=
  match t with
  | .init idx s => sys.initStates[idx]? = some s
  | .step pre idx l s => pre.isValid sys ∧ (sys.succs pre.lastState)[idx]? = some (l, s)

theorem isValid.reachable :
    ∀ {t : Trace σ κ}, t.isValid sys → sys.reachable t.lastState
  | .init .., h => .init _ (List.mem_of_getElem? h)
  | .step .., ⟨hpre, h⟩ => .step _ _ hpre.reachable (List.mem_of_getElem? h)

end Trace

attribute [scoped grind =] Trace.lastState Trace.length Trace.isValid

/-- The converse of `Trace.isValid.reachable`. -/
theorem System.reachable.exists_trace {s : σ} :
    sys.reachable s → ∃ t : Trace σ κ, t.isValid sys ∧ t.lastState = s
  | .init _ h =>
    have ⟨i, h⟩ := List.getElem?_of_mem h
    ⟨.init i _, h, rfl⟩
  | .step _ _ hs h =>
    have ⟨t, ht, hlast⟩ := hs.exists_trace
    have ⟨i, h⟩ := List.getElem?_of_mem h
    ⟨.step t i _ _, ⟨ht, hlast ▸ h⟩, rfl⟩

variable (sys) in
/-- Some valid trace to `s` has length satisfying `P`. For example, `sys.reachableIn (· < n) s`
means that `s` is reachable in fewer than `n` transitions. -/
def System.reachableIn (P : Nat → Prop) (s : σ) : Prop :=
  ∃ t : Trace σ κ, t.isValid sys ∧ P t.length ∧ t.lastState = s

theorem System.reachableIn.reachable {P : Nat → Prop} {s : σ} :
    sys.reachableIn P s → sys.reachable s
  | ⟨_, ht, _, h⟩ => h ▸ ht.reachable

theorem System.reachableIn.step {P : Nat → Prop} {s v : σ} {l : κ} :
    sys.reachableIn (P <| · + 1) s → (l, v) ∈ sys.succs s → sys.reachableIn P v
  | ⟨t, ht, hP, h⟩, hv => have ⟨i, hi⟩ := List.getElem?_of_mem hv ; ⟨.step t i l v, ⟨ht, h ▸ hi⟩, hP, rfl⟩

end Lace
