/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.FinEnum
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.DeriveFintype
import PILean.Panel.Drawn

/-!
# The elements of a finite type, listed and named

A picture of a finite graph, order, group or automaton draws the elements of a type as the numbers
`0, …, n - 1` with names. This module gives both for a type of Mathlib or of the user.

* **The list.** Mathlib's class `FinEnum α` numbers the elements, by functions that run. The
  numbering is `nth α : Fin (FinEnum.card α) ≃ α`, which is the enumeration `e` that
  `FinPoset.ofOrder e`, `FinMagma.ofMul e` and their theorems take. The list of the elements is
  Mathlib's `FinEnum.toList α`, and `toList_getElem` says that its entry `i` is `nth α i`.
* **The names.** `PicName α` says how an element is written in a picture: `picName a` is a text of
  LaTeX. `enumNames α` has the names in the order of the numbers, as the argument `names` of the
  kinds of `PILean.Diagram` wants them.

## Which types work

Mathlib numbers `Fin n`, sums, products, `Option`, `Finset α`, subtypes with a decidable
property and functions between numbered types. This module adds `Bool`, `ZMod n`,
`DihedralGroup n`, `QuaternionGroup n`, `Equiv.Perm α`, the units `αˣ`, `Multiplicative α`,
`Additive α`, `αᵒᵈ`, a subgroup `H` with decidable membership, such as `alternatingGroup (Fin 4)`,
and the elements of a `Finset` of a linear order, such as `Nat.divisors 60`.
All of them have names too. For an inductive type of your own, one line is enough:

```
inductive Light | red | green | blue
deriving DecidableEq, FinEnum, PicName
```

For a type that is defined elsewhere, write `deriving instance FinEnum, PicName for Light`.
`FinEnum` can be derived for each type for which Mathlib derives `Fintype`, and it gives the
`Fintype` too. (With the Mathlib that this package pins, `deriving Fintype` fails for a type whose
constructors have no arguments, unless `backward.isDefEq.respectTransparency` is `false`; `FinEnum`
does not need that option.)

A `Fintype` alone does not number the elements by a function that runs, because its elements have no
order; `subtypeEnum` and Mathlib's `FinEnum.ofList` number them from a list.

## Names and braces

The text of a picture is LaTeX, where a brace groups and is not drawn. A name made from `toString`
goes through `escapeTeX`, which writes each sign of LaTeX so that it is drawn, and the name of a
finite set has the braces `\{` and `\}`. An instance of `PicName` that you write gives LaTeX, so a
formula `$x_1$` is possible; write `escapeTeX s` for a plain text `s`.

Names can be compared by the kernel: for a type with few elements,
`(by decide +kernel : Function.Injective (picName : α → String))` proves that different elements
have different names.

## Main definitions

* `escapeTeX`: a plain text as LaTeX that draws it.
* `PicName`, `picName`: the name of an element in a picture.
* `nth`, `enumNames`, `enumMarks`: the elements by number, their names, and the marks of the
  elements with a property.
* `subtypeEnum`: the elements with a property, numbered as in a list.
* `subsetEnum`: the finite sets with a property, numbered without comparing them with each other.

## Main results

* `toList_getElem`, `length_toList`: the list of the elements and the numbering agree.
* `getD_enumNames`: name `i` is the name of element `i`, in the form that `FinGraph.label`,
  `FinMagma.name` and `SetSystem.name` use.
* `getD_enumMarks`: mark `i` is set exactly when element `i` has the property.
* `toList_fin`, `val_nth_fin`: the numbering of `Fin n` is the order of `Fin n`.
-/

namespace PILean.Diagram

/-! ### Names -/

/-- A plain text as LaTeX that draws it: the signs `\ { } $ % & # _ ^ ~`, which are commands of
LaTeX, are written so that they are drawn. The signs `^` and `~` are written as formulas, because
LeAnTeX does not have the commands of LaTeX for them. -/
def escapeTeX (s : String) : String :=
  String.join (s.toList.map fun
    | '^' => "$\\hat{\\ }$"
    | '~' => "$\\sim$"
    | c => Canvas.Impl.latexChar c)

/-- How the elements of a type are written in a picture. -/
class PicName (α : Type*) where
  /-- The name of the element, a text of LaTeX (`escapeTeX` for a plain text). -/
  picName : α → String

export PicName (picName)

/-- The power `x ^ k` as a text, with the superscript signs of Unicode, which PILean sets as a
script: empty for `k = 0`, and `x` for `k = 1`. -/
def powerName (x : String) (k : ℤ) : String :=
  if k = 0 then "" else if k = 1 then x else x ++ Plot.superscript k

/-- The names between the texts `l` and `r`, with commas. -/
def listName (l r : String) (names : List String) : String := l ++ ",".intercalate names ++ r

section Names

variable {α β : Type*}

/-- The elements of a finite set of a linear order, in increasing order. It is the list
`s.sort (· ≤ ·)` of Mathlib (`sortedList_eq`), computed so that the kernel can compute it too. -/
def sortedList [LinearOrder α] (s : Finset α) : List α :=
  Quot.liftOn s.1 (List.insertionSort (· ≤ ·)) fun l₁ l₂ h =>
    ((List.perm_insertionSort _ l₁).trans
      (h.trans (List.perm_insertionSort _ l₂).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort _ l₁) (List.pairwise_insertionSort _ l₂)

/-- `sortedList` is Mathlib's sorted list of a finite set. -/
theorem sortedList_eq [LinearOrder α] (s : Finset α) : sortedList s = s.sort (· ≤ ·) := by
  obtain ⟨⟨l⟩, hl⟩ := s
  exact (List.mergeSort_eq_insertionSort (· ≤ ·) l).symm

/-- An element with a `toString` is written as that text, with the signs of LaTeX drawn. -/
instance (priority := 10) [ToString α] : PicName α := ⟨fun a => escapeTeX (toString a)⟩

instance [PicName α] [PicName β] : PicName (α × β) :=
  ⟨fun p => listName "(" ")" [picName p.1, picName p.2]⟩

/-- An element of the second type of a sum has a prime. -/
instance [PicName α] [PicName β] : PicName (α ⊕ β) :=
  ⟨Sum.elim picName fun b => picName b ++ "′"⟩

instance [PicName α] : PicName (Option α) := ⟨fun o => o.elim "none" picName⟩

instance {p : α → Prop} [PicName α] : PicName {x // p x} := ⟨fun x => picName x.1⟩

/-- A function on `Fin n` is written as the tuple of its values. -/
instance {n : ℕ} [PicName α] : PicName (Fin n → α) :=
  ⟨fun f => listName "(" ")" ((List.finRange n).map (picName <| f ·))⟩

/-- A finite set is written by its elements, in the order of the enumeration, between braces; the
empty set is `∅`. -/
instance [FinEnum α] [PicName α] : PicName (Finset α) :=
  ⟨fun s => if s = ∅ then "∅" else
    listName "\\{" "\\}" (((FinEnum.toList α).filter (· ∈ s)).map picName)⟩

/-- A finite set of a linear order is written by its elements in increasing order, between
braces; the empty set is `∅`. -/
instance (priority := 900) [LinearOrder α] [PicName α] : PicName (Finset α) :=
  ⟨fun s => if s = ∅ then "∅" else listName "\\{" "\\}" ((sortedList s).map picName)⟩

/-- A permutation is written by the images of the elements in the order of the enumeration
(one-line notation), with commas when a name has more than one sign. -/
instance [FinEnum α] [PicName α] : PicName (Equiv.Perm α) :=
  ⟨fun σ =>
    let names := (FinEnum.toList α).map (picName <| σ ·)
    if names.all (·.length = 1) then String.join names else ",".intercalate names⟩

instance {n : ℕ} : PicName (ZMod n) := ⟨fun k => toString (k.cast : ℤ)⟩

/-- The elements `1, r, r², …` and `s, sr, sr², …`. -/
instance {n : ℕ} : PicName (DihedralGroup n) :=
  ⟨fun
    | .r i => if i = 0 then "1" else powerName "r" i.cast
    | .sr i => "s" ++ powerName "r" i.cast⟩

/-- The elements `1, a, a², …` and `x, xa, xa², …`. -/
instance {n : ℕ} : PicName (QuaternionGroup n) :=
  ⟨fun
    | .a i => if i = 0 then "1" else powerName "a" i.cast
    | .xa i => "x" ++ powerName "a" i.cast⟩

instance [Monoid α] [PicName α] : PicName αˣ := ⟨fun u => picName (u : α)⟩
instance [PicName α] : PicName (Multiplicative α) := ⟨fun a => picName a.toAdd⟩
instance [PicName α] : PicName (Additive α) := ⟨fun a => picName a.toMul⟩
instance [PicName α] : PicName αᵒᵈ := ⟨fun a => picName (OrderDual.ofDual a)⟩

end Names

/-! ### Numberings -/

section FinEnum

variable {α : Type*}

instance : FinEnum Bool := .ofList [false, true] (by decide)

/-- The residues `0, …, n - 1`. -/
instance {n : ℕ} [NeZero n] : FinEnum (ZMod n) := .ofEquiv _ (ZMod.finEquiv n).symm.toEquiv

/-- The rotations `r 0, …, r (n - 1)`, then the reflections `sr 0, …, sr (n - 1)`. -/
instance {n : ℕ} [NeZero n] : FinEnum (DihedralGroup n) :=
  .ofEquiv (ZMod n ⊕ ZMod n)
    { toFun := fun | .r i => .inl i | .sr i => .inr i
      invFun := Sum.elim .r .sr
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

/-- The powers `a 0, …, a (2 n - 1)`, then `xa 0, …, xa (2 n - 1)`. -/
instance {n : ℕ} [NeZero n] : FinEnum (QuaternionGroup n) :=
  haveI : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  .ofEquiv (ZMod (2 * n) ⊕ ZMod (2 * n))
    { toFun := fun | .a i => .inl i | .xa i => .inr i
      invFun := Sum.elim .a .xa
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

/-- The permutations, the identity first. -/
instance [FinEnum α] : FinEnum (Equiv.Perm α) :=
  .ofNodupList (permsOfList (FinEnum.toList α))
    (fun _ => mem_permsOfList_of_mem fun _ _ => FinEnum.mem_toList _)
    (nodup_permsOfList FinEnum.nodup_toList)

instance [Monoid α] [FinEnum α] : FinEnum αˣ := .ofEquiv _ (unitsEquivProdSubtype α)
instance [FinEnum α] : FinEnum (Multiplicative α) := .ofEquiv α Multiplicative.toAdd
instance [FinEnum α] : FinEnum (Additive α) := .ofEquiv α Additive.toMul
instance [FinEnum α] : FinEnum αᵒᵈ := .ofEquiv α OrderDual.ofDual

/-- The elements of a subgroup with decidable membership. -/
instance {G : Type*} [Group G] [FinEnum G] (H : Subgroup G) [DecidablePred (· ∈ H)] : FinEnum H :=
  inferInstanceAs (FinEnum {x // x ∈ H})

instance [Fintype α] [DecidableEq α] : DecidablePred (· ∈ alternatingGroup α) := fun _ =>
  decidable_of_iff _ Equiv.Perm.mem_alternatingGroup.symm

/-- The elements with the property `p`, numbered as in a list that has each of them once. -/
@[instance_reducible]
def subtypeEnum [DecidableEq α] {p : α → Prop} (l : List α) (hl : l.Nodup)
    (h : ∀ a, a ∈ l ↔ p a) : FinEnum {a // p a} :=
  .ofNodupList (l.attach.map fun a => ⟨a.1, (h a.1).1 a.2⟩)
    (fun a => List.mem_map.2 ⟨⟨a.1, (h a.1).2 a.2⟩, List.mem_attach _ _, rfl⟩)
    ((List.nodup_attach.2 hl).map fun _ _ e => Subtype.ext (Subtype.mk.inj e))

/-- The elements of a finite set of a linear order, in increasing order. -/
instance (priority := 900) [LinearOrder α] (s : Finset α) : FinEnum {x // x ∈ s} :=
  subtypeEnum (sortedList s) (sortedList_eq s ▸ s.sort_nodup _) fun a => by
    rw [sortedList_eq, Finset.mem_sort]

/-- Mathlib's list of the finite sets of the elements of a list has each set once. -/
theorem nodup_finsetEnum [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → (FinEnum.Finset.enum l).Nodup
  | [], _ => by simp [FinEnum.Finset.enum]
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 h
    have hn : ∀ s ∈ FinEnum.Finset.enum l, x ∉ s := fun s hs hxs =>
      hx ((FinEnum.Finset.mem_enum s l).1 hs x hxs)
    simp only [FinEnum.Finset.enum, List.bind_eq_flatMap]
    refine List.nodup_flatMap.2 ⟨fun s hs => ?_, ?_⟩
    · have : s ≠ insert x s := fun e => hn s hs (e ▸ Finset.mem_insert_self x s)
      simpa using this
    · refine (nodup_finsetEnum hl).imp_of_mem fun {s t} hs ht hst => ?_
      have hs' := hn s hs
      have ht' := hn t ht
      have h1 : s ≠ insert x t := fun e => hs' (e ▸ Finset.mem_insert_self x t)
      have h2 : t ≠ insert x s := fun e => ht' (e ▸ Finset.mem_insert_self x s)
      have h3 : insert x s ≠ insert x t := fun e => hst (by
        rw [← Finset.erase_insert hs', e, Finset.erase_insert ht'])
      simp [List.disjoint_left, hst, h1, h2.symm, h3]

/-- The finite sets with the property `p`, numbered. Mathlib's numbering of this type compares each
set with every other one; this one does not, so it is the one to use for some thousand sets, such
as the sets of a group among which the subgroups are found. -/
@[instance_reducible]
def subsetEnum [FinEnum α] (p : Finset α → Prop) [DecidablePred p] :
    FinEnum {s : Finset α // p s} :=
  subtypeEnum ((FinEnum.Finset.enum (FinEnum.toList α)).filter (p ·))
    ((nodup_finsetEnum FinEnum.nodup_toList).filter _) fun s => by simp

end FinEnum

/-! ### The elements by number -/

section Nth

variable (α : Type*) [FinEnum α]

/-- Element `i` of a numbered type. -/
def nth : Fin (FinEnum.card α) ≃ α := FinEnum.equiv.symm

/-- The list of the elements has as many entries as the type has elements. -/
@[simp] theorem length_toList : (FinEnum.toList α).length = FinEnum.card α := by
  simp [FinEnum.toList]

/-- Entry `i` of the list of the elements is element `i`. -/
@[simp] theorem toList_getElem (i : ℕ) (h : i < (FinEnum.toList α).length) :
    (FinEnum.toList α)[i] = nth α ⟨i, length_toList α ▸ h⟩ := by
  simp [FinEnum.toList, nth]

/-- The names of the elements, in the order of their numbers. -/
def enumNames [PicName α] : Array String := ((FinEnum.toList α).map picName).toArray

/-- There are as many names as elements. -/
@[simp] theorem size_enumNames [PicName α] : (enumNames α).size = FinEnum.card α := by
  simp [enumNames]

/-- Name `i` is the name of element `i`, whatever the text for a missing name. -/
@[simp] theorem getD_enumNames [PicName α] (i : Fin (FinEnum.card α)) (missing : String) :
    (enumNames α).getD i missing = picName (nth α i) := by
  simp [enumNames, Array.getD_eq_getD_getElem?]

/-- The marks of the elements with the property `p`, in the order of their numbers: the field
`marked` of a graph or an order. -/
def enumMarks (p : α → Prop) [DecidablePred p] : Array Bool :=
  Array.ofFn fun i => decide (p (nth α i))

/-- Mark `i` is set exactly when element `i` has the property. -/
@[simp] theorem getD_enumMarks (p : α → Prop) [DecidablePred p] (i : Fin (FinEnum.card α)) :
    (enumMarks α p).getD i false = true ↔ p (nth α i) := by
  simp [enumMarks, Array.getD_eq_getD_getElem?]

/-- The list of `Fin n` is `0, …, n - 1`. -/
theorem toList_fin (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := by
  have h : (List.finRange n).dedup = List.finRange n := (List.nodup_finRange n).dedup
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [toList_getElem]
  exact (List.getElem_of_eq h _)

/-- Element `i` of `Fin n` is `i`. -/
@[simp] theorem val_nth_fin (n : ℕ) (i : Fin (FinEnum.card (Fin n))) : (nth (Fin n) i : ℕ) = i := by
  have h := toList_getElem (Fin n) i (by rw [length_toList]; exact i.2)
  simp only [toList_fin, List.getElem_finRange] at h
  exact (congrArg Fin.val h).symm

end Nth

/-! ### Deriving `FinEnum` and `PicName` -/

namespace Deriving

open Lean Elab Command Meta Parser.Term

/-- Derives `FinEnum` for an inductive type for which `proxy_equiv%` works, as Mathlib derives
`Fintype`: each type parameter gets a `FinEnum` instance, each `Prop` parameter a `Decidable`
instance. The elements are in the order of the constructors. -/
def mkFinEnum (declNames : Array Name) : CommandElabM Bool := do
  let #[declName] := declNames | return false
  let indVal ← getConstInfoInduct declName
  elabCommand <| ← liftTermElabM do
    let header ← Elab.Deriving.mkHeader ``FinEnum 0 indVal
    let decidable ← Elab.Deriving.mkInstImplicitBinders ``Decidable indVal header.argNames
    let binders := header.binders ++ decidable.map TSyntax.mk
    `(command| instance $binders:bracketedBinder* : FinEnum $header.targetType :=
      .ofEquiv _ (proxy_equiv% $header.targetType).symm)
  return true

/-- Derives `PicName` for an inductive type that is not recursive and has no indices: an element is
written as its constructor, followed by the names of the constructor's arguments in
parentheses; an element of a structure is written as the names of its fields in parentheses. -/
def mkPicName (declNames : Array Name) : CommandElabM Bool := do
  let #[declName] := declNames | return false
  let indVal ← getConstInfoInduct declName
  if indVal.isRec || indVal.numIndices != 0 then return false
  let isStruct := isStructure (← getEnv) declName
  elabCommand <| ← liftTermElabM do
    let header ← Elab.Deriving.mkHeader ``PicName 0 indVal
    let alts ← indVal.ctors.toArray.mapM fun ctor => do
      let info ← getConstInfoCtor ctor
      let text := quote (if isStruct then "" else escapeTeX ctor.getString!)
      forallTelescopeReducing info.type fun xs _ => do
        let mut pats : Array Term := .replicate indVal.numParams (← `(_))
        let mut names : Array Term := #[]
        for x in xs[indVal.numParams...*] do
          if (← isProof x) || !(← x.fvarId!.getBinderInfo).isExplicit then
            pats := pats.push (← `(_))
          else
            let a := mkIdent (← mkFreshUserName `a)
            pats := pats.push a
            names := names.push (← `(picName $a))
        let rhs ← if names.isEmpty then pure text else
          `($text ++ listName "(" ")" [$names,*])
        `(matchAltExpr| | @$(mkIdent ctor) $pats* => $rhs)
    `(command| instance $header.binders:bracketedBinder* : PicName $header.targetType :=
      ⟨fun x => match x with $alts:matchAlt*⟩)
  return true

initialize
  registerDerivingHandler ``FinEnum mkFinEnum
  registerDerivingHandler ``PicName mkPicName

end Deriving

end PILean.Diagram
