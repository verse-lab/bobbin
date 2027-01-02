module

public import Std.Internal.ForIn
public import Batteries.Data.List.Lemmas

@[expose] public section

namespace Lace

/-- Go through `l` until `f`, which also gets the position of each element, says `.done`. At the end
`finish` gets how many elements it has passed, counted from `i`, and the accumulator. -/
@[specialize] def List.loop (f : Nat → α → β → ForInStep β) (finish : Nat → β → γ) :
    List α → Nat → β → γ
  | [], i, b => finish i b
  | a :: l, i, b =>
    match f i a b with
    | .done b => finish (i + 1) b
    | .yield b => List.loop f finish l (i + 1) b

/-- A type whose values a loop can go through: `List α`, any type with a lawful `ForIn` instance, or
a type of descriptions from which the loop computes one element after the other. -/
class Enumerable (ρ : Type) (α : outParam Type) where
  /-- Go through the elements of `c` as `List.loop` does. -/
  loop {β γ : Type} (c : ρ) (init : β) (f : Nat → α → β → ForInStep β) (finish : Nat → β → γ) : γ
  /-- The elements that `loop` goes through, in this order. Only for stating things: it never runs. -/
  toList : ρ → List α
  loop_eq {β γ : Type} (c : ρ) (init : β) (f : Nat → α → β → ForInStep β) (finish : Nat → β → γ) :
    loop c init f finish = List.loop f finish (toList c) 0 init

instance : Enumerable (List α) α where
  loop l b f finish := List.loop f finish l 0 b
  toList l := l
  loop_eq _ _ _ _ := rfl

instance (priority := low) [ForIn Id ρ α] [Std.Internal.PureForIn Id ρ α] : Enumerable ρ α where
  loop c b f finish :=
    -- Not a `Prod`: if the elements are `Prod`s too, the compiler tries to reuse them, and each step allocates
    let ⟨i, b⟩ := Id.run <| forIn c (⟨0, b⟩ : MProd Nat _) fun a ⟨i, b⟩ =>
      match f i a b with
      | .done b => .done ⟨i + 1, b⟩
      | .yield b => .yield ⟨i + 1, b⟩
    finish i b
  toList := ForIn.toList
  loop_eq c b f finish := by
    rw [Std.Internal.PureForIn.forIn_eq (m := Id)]
    generalize ForIn.toList c = l ; generalize 0 = i
    induction l generalizing i b with
    | nil => rfl
    | cons a l ih =>
      rw [List.forIn_cons, List.loop, Id.run_bind] ; dsimp only
      cases f i a b with
      | done b => rfl
      | yield b => exact ih b (i + 1)

namespace Enumerable

variable {ρ α β γ : Type} [Enumerable ρ α]

/-- Fold over `c` with the position of each element. At the end `finish` gets how many there are
and the accumulator. -/
@[inline] def foldlIdx (f : Nat → β → α → β) (init : β) (finish : Nat → β → γ) (c : ρ) : γ :=
  loop c init (fun i a b => .yield (f i b a)) finish

/-- The element of `c` at position `i`. The loop ends there. -/
@[inline] def get? (c : ρ) (i : Nat) : Option α :=
  loop c none (fun j a _ => if j = i then .done (some a) else .yield none) fun _ a => a

theorem foldlIdx_eq (f : Nat → β → α → β) (init : β) (finish : Nat → β → γ) (c : ρ) :
    foldlIdx f init finish c = finish (toList c).length ((toList c).foldlIdx f init) := by
  unfold foldlIdx ; rw [loop_eq]
  generalize toList c = l
  suffices h : ∀ start, List.loop (fun i a b => .yield (f i b a)) finish l start init =
      finish (start + l.length) (l.foldlIdx f init start) by simpa using h 0
  intro start
  induction l generalizing init start with
  | nil => rfl
  | cons a l ih =>
    simp only [List.loop, List.foldlIdx_cons, List.length_cons, ih] ; congr 1 ; omega

theorem get?_eq (c : ρ) (i : Nat) : get? c i = (toList c)[i]? := by
  unfold get? ; rw [loop_eq]
  generalize toList c = l
  suffices h : ∀ start ≤ i, List.loop (fun j a _ => if j = i then .done (some a) else .yield none)
      (fun _ a => a) l start none = l[i - start]? by simpa using h 0 (by omega)
  intro start hs
  induction l generalizing start with
  | nil => rfl
  | cons a l ih =>
    rw [List.loop]
    by_cases h : start = i
    · simp [h]
    · simp only [h, ite_false]
      rw [ih _ (by omega), show i - start = (i - (start + 1)) + 1 by omega, List.getElem?_cons_succ]

end Enumerable

end Lace
