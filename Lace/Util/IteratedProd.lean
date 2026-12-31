module

public import Lace.Util.TaskSpawn

@[expose] public section

namespace Lace

/-- This always has a `Unit` at the end. -/
abbrev IteratedProd (ts : List Type) : Type :=
  ts.foldr Prod Unit

def IteratedProd.ofListM {m : Type → Type} [Monad m]
  {α : Type} {β : α → Type} (f : (a : α) → m (β a))
  : (as : List α) → m (IteratedProd (as.map β))
  | []      => pure ()
  | a :: as => do
    let b ← f a
    let bs ← ofListM f as
    pure (b, bs)

def IteratedProd.reverseAux :
  ∀ {ts ts' : List Type}, IteratedProd ts → IteratedProd ts' → IteratedProd (ts.reverseAux ts')
  | [], _, _, acc => acc
  | t :: _, ts', (b, bs), acc => reverseAux (ts' := t :: ts') bs (b, acc)

def IteratedProd.reverse {ts : List Type} (ip : IteratedProd ts) : IteratedProd (ts.reverse) :=
  reverseAux (ts' := []) ip ()

/-- Version of `ofListM` that provides membership proof to the callback function.
    This is useful when the callback needs to prove properties about list elements.
    We use this function to inject _proof_ in concurrent search algorithm. -/
@[inline]
def IteratedProd.ofListMWithMem {m : Type → Type} [Monad m]
  {α : Type} {β : α → Type} (as : List α) (f : (a : α) → a ∈ as → m (β a))
  : m (IteratedProd (as.map β)) :=
  let rec @[specialize] loop : ∀ {ts : List Type} (as' : List α), (∀ a ∈ as', a ∈ as) → IteratedProd ts → m (IteratedProd (ts.reverseAux <| as'.map β))
    | _, [], _, bs => pure <| IteratedProd.reverse bs
    | ts, a :: as', pf, bs => do
      let b ← f a (pf a (by simp))
      loop (ts := β a :: ts) as' (fun a ha => pf a (by simp ; right ; exact ha)) (b, bs)
  loop (ts := []) as (by simp) ()

@[inline]
def IteratedProd.mapM [Monad m] {as : List α} {T₁ T₂ : α → Type}
  (f : ∀ {a : α}, T₁ a → m (T₂ a)) : IteratedProd (as.map T₁) → m (IteratedProd (as.map T₂)) :=
  let rec @[specialize] loop : ∀ {ts : List Type} (as' : List α), IteratedProd ts → IteratedProd (as'.map T₁) → m (IteratedProd (ts.reverseAux <| as'.map T₂))
    | _, [], acc, _ => pure <| IteratedProd.reverse acc
    | ts, a :: as', acc, (x, xs) => do
      let y ← f x
      loop (ts := T₂ a :: ts) as' (y, acc) xs
  loop (ts := []) as ()

/-- If `k` succeeds on every value produced by `f`, then building the product with
`ofListMWithMem` and mapping `k` over it with indices `as.map g` both succeed. -/
theorem IteratedProd.ofListMWithMem_mapM_eq_some {α : Type} {γ : Type u} {g : α → γ}
    {T₁ T₂ : γ → Type} {as : List α} (f : (a : α) → a ∈ as → T₁ (g a))
    (k : ∀ {i}, T₁ i → Option (T₂ i)) (hk : ∀ a ha, ∃ y, k (f a ha) = some y) :
    ∃ xs, IteratedProd.ofListMWithMem as (fun a h => some (f a h)) = some xs ∧
      ∃ ys, IteratedProd.mapM (as := as.map g) (T₁ := T₁) (T₂ := T₂) k
        (by simp only [List.map_map] ; exact xs) = some ys := by
  suffices H : ∀ as' pf (ts : List Type) (acc : IteratedProd ts), ∃ xs,
      IteratedProd.ofListMWithMem.loop as (fun a h => some (f a h)) as' pf acc = some xs ∧
      ∃ rest : IteratedProd ((as'.map g).map T₁),
        HEq xs (IteratedProd.reverseAux acc rest) ∧
        ∀ (us : List Type) (ys : IteratedProd us), ∃ zs,
          IteratedProd.mapM.loop (T₁ := T₁) (T₂ := T₂) k (as'.map g) ys rest = some zs by
    obtain ⟨xs, h_xs, rest, h_rest, h_map⟩ := H as (fun _ h => h) [] ()
    refine ⟨xs, h_xs, ?_⟩
    have : rest = (by simp only [List.map_map] ; exact xs) :=
      eq_of_heq (h_rest.symm.trans (cast_heq _ _).symm)
    subst rest
    exact h_map [] ()
  intro as' ; induction as' with
  | nil => exact fun _ _ _ => ⟨_, rfl, (), .rfl, fun _ _ => ⟨_, rfl⟩⟩
  | cons a as' ih =>
    intro pf ts acc
    let x := f a (pf a (.head _))
    obtain ⟨xs, h_xs, rest, h_rest, h_map⟩ :=
      ih (fun b hb => pf b (.tail _ hb)) (_ :: ts) (x, acc)
    refine ⟨xs, h_xs, (x, rest), h_rest, fun us ys => ?_⟩
    obtain ⟨y, hy⟩ := hk a (pf a (.head _))
    obtain ⟨zs, hz⟩ := h_map (T₂ (g a) :: us) (y, ys)
    exact ⟨zs, Option.bind_eq_some_iff.mpr ⟨y, hy, hz⟩⟩

def IteratedProd.foldl {ts : List α} {T₁ : α → Type}
  (init : β)
  (prod : ∀ {a : α}, β → T₁ a → β)
  (elements : IteratedProd (ts.map T₁)) : β :=
  match ts, elements with
  | [], _ => init
  | _ :: _, (lis, elements) =>
    let res := prod init lis
    IteratedProd.foldl res prod elements

def IteratedProd.foldr {ts : List α} {T₁ : α → Type}
  (init : β)
  (prod : ∀ {a : α}, T₁ a → β → β)
  (elements : IteratedProd (ts.map T₁)) : β :=
  match ts, elements with
  | [], _ => init
  | _ :: _, (lis, elements) =>
    let res := IteratedProd.foldr init prod elements
    prod lis res

abbrev IteratedProd.subtypesToList {α : Type u} {β : Type} {as : List α} {p : α → β → Prop}
  (v : IteratedProd (as.map fun x => Subtype (p x))) : List β :=
  IteratedProd.foldr (elements := v) (init := []) fun r acc => r.val :: acc

theorem IteratedProd.externalize_proofs {α : Type u} {β : Type} {as : List α} {p : α → β → Prop}
  (v : IteratedProd (as.map fun x => Subtype (p x))) :
  let bs := IteratedProd.subtypesToList v
  bs.length = as.length ∧ ∀ x b, (x, b) ∈ as.zip bs → p x b := by
  dsimp [subtypesToList]
  induction as with
  | nil => simp [IteratedProd.foldr]
  | cons a as ih => rcases v with ⟨⟨b, _⟩, v⟩ ; simp [IteratedProd.foldr] ; grind

theorem IteratedProd.subtypesToList_foldl_eq_list_foldl {α : Type u} {β : Type} {as : List α} {p : α → β → Prop}
  {γ : Type w} (f : γ → β → γ) (f' : ∀ {a : α}, γ → Subtype (p a) → γ)
  (h : ∀ {a} c (b : Subtype (p a)), f c b.val = f' c b)
  (init : γ) (v : IteratedProd (as.map fun x => Subtype (p x))) :
  IteratedProd.foldl (elements := v) (init := init) f' =
  (IteratedProd.subtypesToList v |>.foldl (init := init) f) := by
  induction as generalizing init with
  | nil => simp [IteratedProd.foldl, IteratedProd.foldr, subtypesToList]
  | cons a as ih =>
    rcases v with ⟨⟨b, _⟩, v⟩
    simp [IteratedProd.foldl, IteratedProd.foldr, subtypesToList, ← h]
    grind

/-- A thin wrapper around `MonadTaskSpawn.spawn` to produce an `IteratedProd` of started tasks. -/
def IteratedProd.taskSplit {β : α → Type} [Monad m] [MonadTaskSpawn m]
  (as : List α) (f : (a : α) → a ∈ as → m (β a)) : m (IteratedProd <| as.map fun a => MonadTaskSpawn.Handle m (β a)) := do
  IteratedProd.ofListMWithMem (as := as) fun subArr h_subArr_in => MonadTaskSpawn.spawn fun () => f subArr h_subArr_in

/-- In `Option`, if each task returns `some`, starting the tasks and awaiting them
with indices `as.map g` both succeed. -/
theorem IteratedProd.taskSplit_await_eq_some {α : Type} {γ : Type u} {g : α → γ}
    {β : γ → Type} {as : List α} (f : (a : α) → a ∈ as → β (g a)) :
    ∃ tasks, IteratedProd.taskSplit as (fun a h => some (f a h)) = some tasks ∧
      ∃ ys, IteratedProd.mapM (m := Option) (as := as.map g) (T₂ := β) MonadTaskSpawn.await
        (by simp only [List.map_map] ; exact tasks) = some ys :=
  IteratedProd.ofListMWithMem_mapM_eq_some (g := g) (as := as)
    (T₁ := fun i => Task (Option (β i))) (T₂ := β)
    (fun a h => Task.pure (some (f a h))) Task.get (fun _ _ => ⟨_, rfl⟩)

end Lace
