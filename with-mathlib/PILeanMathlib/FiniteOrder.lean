/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Cover
import Mathlib.Order.Hom.Basic
import PILean.Algebra.IndexLattice
import PILeanMathlib.Combinatorics
import PILeanMathlib.Enumeration
import PILeanMathlib.Group

/-!
# Finite orders and divisors as Hasse diagrams

Any partial order of Mathlib whose elements are numbered (`FinEnum`) and named (`PicName`) is drawn
by one call, in one of two ways:

* `FinPoset.of α` is a diagram with a dot for each element: `(FinPoset.of α).figure`.
* `IndexLattice.ofOrder α` is an element of a picture, with the names as nodes and, when wanted, a
  number at each line: `(IndexLattice.ofOrder α).draw (degrees := false)`. A number that has no free
  place beside its line is left out of the drawing, and `IndexLattice.omittedDegrees` lists the
  covers without one. A larger `rise` makes room.

```
/-- The order of the subsets of a set of four elements. -/
def subsets : IndexLattice := .ofOrder (Finset (Fin 4))

/-- Its picture. -/
def subsetsPicture : Picture Rat where
  elems := [subsets.draw (degrees := false)]
```

The order `≤` of `ℕ` on the divisors of a number is a chain, so the divisors ordered by divisibility
have a type of their own, `Divisor n`.

The covers are found by comparing each two elements with each third one. `FinPoset.figure` draws at
most `FinPoset.maxElements` elements. A picture that can be read has about thirty.

## Main definitions

* `FinPoset.of`, `IndexLattice.ofOrder`: the data of the two pictures of an order.
* `IndexLattice.Presents L e deg`: the members of `L` are the elements of the order numbered by `e`,
  its covers are exactly the covers `⋖` of Mathlib, and the number of each cover is `deg`. This is
  a statement about the data of `L`; which numbers the drawing has room for is the subject of
  `IndexLattice.omittedDegrees`.
* `formulaName`: a name as a formula, for the members of a lattice.
* `Divisor n`: the divisors of `n`, ordered by divisibility. `IndexLattice.divisors n`: their
  picture, with the quotient as the number of each line.

## Main results

* `FinPoset.of_mem_edges_figure`: in the picture `(FinPoset.of α).figure`, an edge joins `a` up to
  `b` exactly when `a ⋖ b`. `FinPoset.of_mem_edges` says this for each layout.
* `IndexLattice.presents_ofOrder`: `ofOrder α deg` presents `α` with the degrees `deg`.
* `IndexLattice.mem_covers_divisors`: a line with the number `p` joins the divisor `a` up to `b`
  exactly when `p` is prime and `b = a * p`.
* `IndexLattice.Presents.dual`: upside down, a picture shows the dual order.
* `IndexLattice.Presents.congr`: a picture of an order is a picture of each isomorphic order.
-/

namespace PILean.Algebra.IndexLattice

open PILean.Diagram

variable {α β : Type*} [PartialOrder α] [PartialOrder β] {m : ℕ}

/-- The data of the lattice `L` is the order `α` numbered by `e`, with the number `deg a b` for each
cover. -/
structure Presents (L : IndexLattice) (e : Fin m ≃ α) (deg : α → α → ℕ) : Prop where
  /-- There is one name for each element. -/
  size : L.size = m
  /-- The covers are between members. -/
  lt : ∀ c ∈ L.covers, c.1 < m ∧ c.2.1 < m
  /-- The data has a cover from `i` up to `j` with the number `d` exactly when element `j` covers
  element `i` and `d` is the degree. -/
  mem_covers : ∀ (i j : Fin m) (d : ℕ),
    ((i : ℕ), (j : ℕ), d) ∈ L.covers ↔ e i ⋖ e j ∧ d = deg (e i) (e j)

/-- Turning the picture over shows the dual order. -/
theorem Presents.dual {L : IndexLattice} {e : Fin m ≃ α} {deg : α → α → ℕ} (h : L.Presents e deg)
    {names : List String} (hn : names.length = m) (φ : α ≃o βᵒᵈ) (deg' : β → β → ℕ)
    (hd : ∀ a b : α, a ⋖ b → deg' (φ b).ofDual (φ a).ofDual = deg a b) :
    (L.dual names).Presents (e.trans (φ.toEquiv.trans OrderDual.ofDual)) deg' := by
  refine ⟨hn, ?_, fun i j d => ?_⟩
  · simp only [IndexLattice.dual, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    exact (h.lt c hc).symm
  · have : ((i : ℕ), (j : ℕ), d) ∈ (L.dual names).covers ↔ ((j : ℕ), (i : ℕ), d) ∈ L.covers := by
      simp only [IndexLattice.dual, List.mem_map]
      exact ⟨by rintro ⟨⟨a, b, c⟩, h, he⟩; cases he; exact h, fun h => ⟨_, h, rfl⟩⟩
    rw [this, h.mem_covers]
    have hcov : e j ⋖ e i ↔ (φ (e i)).ofDual ⋖ (φ (e j)).ofDual := by
      rw [← apply_covBy_apply_iff φ, ← ofDual_covBy_ofDual_iff]
    change _ ↔ (φ (e i)).ofDual ⋖ (φ (e j)).ofDual ∧ d = deg' (φ (e i)).ofDual (φ (e j)).ofDual
    rw [← hcov]
    exact and_congr_right fun h => by rw [hd _ _ h]

/-- A picture of an order is a picture of each order isomorphic to it. -/
theorem Presents.congr {L : IndexLattice} {e : Fin m ≃ α} {deg : α → α → ℕ} (h : L.Presents e deg)
    (φ : α ≃o β) (deg' : β → β → ℕ) (hd : ∀ a b : α, a ⋖ b → deg' (φ a) (φ b) = deg a b) :
    L.Presents (e.trans φ.toEquiv) deg' := by
  refine ⟨h.size, h.lt, fun i j d => ?_⟩
  rw [h.mem_covers]
  change _ ↔ φ (e i) ⋖ φ (e j) ∧ d = deg' (φ (e i)) (φ (e j))
  rw [apply_covBy_apply_iff φ]
  exact and_congr_right fun h => by rw [hd _ _ h]

/-- Two lattices that show the same order with the same degrees have the same covers. -/
theorem Presents.unique {L L' : IndexLattice} {e : Fin m ≃ α} {deg : α → α → ℕ}
    (h : L.Presents e deg) (h' : L'.Presents e deg) (c : ℕ × ℕ × ℕ) :
    c ∈ L.covers ↔ c ∈ L'.covers := by
  constructor <;> intro hc
  · obtain ⟨h1, h2⟩ := h.lt c hc
    exact (h'.mem_covers ⟨c.1, h1⟩ ⟨c.2.1, h2⟩ c.2.2).2
      ((h.mem_covers ⟨c.1, h1⟩ ⟨c.2.1, h2⟩ c.2.2).1 hc)
  · obtain ⟨h1, h2⟩ := h'.lt c hc
    exact (h.mem_covers ⟨c.1, h1⟩ ⟨c.2.1, h2⟩ c.2.2).2
      ((h'.mem_covers ⟨c.1, h1⟩ ⟨c.2.1, h2⟩ c.2.2).1 hc)

end PILean.Algebra.IndexLattice

/-! ### Names as formulas -/

namespace PILean.Diagram

/-- The digit or the sign that a superscript of Unicode stands for. -/
def superscriptSign (c : Char) : Option Char :=
  ("⁰¹²³⁴⁵⁶⁷⁸⁹⁻".toList.zip "0123456789-".toList).lookup c

/-- A name as a formula: the text of the name, with the superscripts of Unicode (`powerName`) as
superscripts of the formula. The name `r²` is the formula `\text{r}^{2}`. -/
def formulaName (name : String) : String :=
  let go := name.toList.foldl (init := ("\\text{", false)) fun (out, raised) c =>
    match superscriptSign c, raised with
    | some d, true => (out.push d, true)
    | some d, false => ((out ++ "}^{").push d, true)
    | none, true => ((out ++ "}\\text{").push c, false)
    | none, false => (out.push c, false)
  go.1 ++ "}"

end PILean.Diagram

/-! ### A numbered order -/

namespace PILean.Diagram.FinPoset

variable (α : Type*) [FinEnum α] [PicName α] [PartialOrder α] [DecidableLE α]

/-- The Hasse diagram of a numbered partial order: element `i` is `nth α i`, with its name
(`picName`). The elements with the property `marked` have a dot in color. Each element and each
comparison is computed once. -/
def of (marked : α → Prop := fun _ => False) [DecidablePred marked] : FinPoset :=
  let f := Vector.ofFn (nth α)
  let le := Vector.ofFn fun i => Vector.ofFn fun j => decide (f[i] ≤ f[j])
  ⟨FinEnum.card α, fun i j => le[i][j], enumNames α, enumMarks α marked⟩

variable (marked : α → Prop) [DecidablePred marked]

/-- `of α` is `ofOrder` for the numbering `nth α`. -/
theorem of_eq : of α marked =
    { ofOrder (nth α) (enumNames α) with marked := enumMarks α marked } := by
  simp [of, ofOrder]

/-- A pair is a cover of the data exactly when it is a cover of the order. -/
theorem of_mem_coverPairs (a b : Fin (FinEnum.card α)) :
    ((a : ℕ), (b : ℕ)) ∈ (of α marked).coverPairs ↔ nth α a ⋖ nth α b := by
  rw [of_eq]
  exact ofOrder_mem_coverPairs (nth α) (enumNames α) a b

/-- **The Hasse diagram draws the order**: an edge joins element `a` up to element `b` exactly when
`a ⋖ b` in Mathlib's order. -/
theorem of_mem_edges (L : Layout) (a b : Fin (FinEnum.card α)) :
    ((a : ℕ), (b : ℕ)) ∈ ((of α marked).draw L).edges ↔ nth α a ⋖ nth α b := by
  rw [((of α marked).draw_faithful L).1]
  exact of_mem_coverPairs α marked a b

/-- **The picture `(FinPoset.of α).figure` draws the order**, for at most `maxElements` elements: an
edge joins element `a` up to element `b` exactly when `a ⋖ b`. -/
theorem of_mem_edges_figure (h : FinEnum.card α ≤ maxElements) (a b : Fin (FinEnum.card α)) :
    ((a : ℕ), (b : ℕ)) ∈ (of α marked).figure.edges ↔ nth α a ⋖ nth α b := by
  rw [((of α marked).builder_faithful h).1]
  exact of_mem_coverPairs α marked a b

/-- Element `a` is written as its name. -/
theorem of_label (a : Fin (FinEnum.card α)) :
    (of α marked).toFinGraph.label a = picName (nth α a) :=
  getD_enumNames α a _

/-- The dot of element `a` is in color exactly when the element is marked. -/
theorem of_marked (a : Fin (FinEnum.card α)) :
    (of α marked).marked.getD a false = true ↔ marked (nth α a) :=
  getD_enumMarks α marked a

end PILean.Diagram.FinPoset

namespace PILean.Algebra.IndexLattice

open PILean.Diagram

variable (α : Type*) [FinEnum α] [PicName α] [PartialOrder α] [DecidableLE α]

/-- The picture data of a numbered partial order: the names of the elements (`picName`), a line for
each cover with the number `deg a b`, and the elements with the property `marked` in color. A name
is LaTeX text, and `formulaName` makes the formula of it. -/
def ofOrder (deg : α → α → ℕ := fun _ _ => 1) (marked : α → Prop := fun _ => False)
    [DecidablePred marked] : IndexLattice where
  names := (FinEnum.toList α).map fun a => formulaName (picName a)
  covers := (FinPoset.of α).coverPairs.filterMap fun (i, j) =>
    if h : i < FinEnum.card α ∧ j < FinEnum.card α then
      some (i, j, deg (nth α ⟨i, h.1⟩) (nth α ⟨j, h.2⟩)) else none
  marked := ((List.finRange (FinEnum.card α)).filter fun i => marked (nth α i)).map Fin.val

variable (deg : α → α → ℕ) (marked : α → Prop) [DecidablePred marked]

/-- **The picture shows the order**: a line joins two elements exactly when the upper one covers the
lower one (`⋖`), with the number `deg`. -/
theorem presents_ofOrder : (ofOrder α deg marked).Presents (nth α) deg := by
  have hmem : ∀ c, c ∈ (ofOrder α deg marked).covers ↔ ∃ i j : Fin (FinEnum.card α),
      nth α i ⋖ nth α j ∧ c = ((i : ℕ), (j : ℕ), deg (nth α i) (nth α j)) := by
    intro c
    simp only [ofOrder, List.mem_filterMap]
    constructor
    · rintro ⟨⟨i, j⟩, hp, h⟩
      split_ifs at h with hij
      exact ⟨⟨i, hij.1⟩, ⟨j, hij.2⟩, (FinPoset.of_mem_coverPairs α _ ⟨i, hij.1⟩ ⟨j, hij.2⟩).1 hp,
        (Option.some.inj h).symm⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨(i, j), (FinPoset.of_mem_coverPairs α _ i j).2 hij, by simp⟩
  refine ⟨by simp [size, ofOrder], fun c hc => ?_, fun i j d => ?_⟩
  · obtain ⟨i, j, -, rfl⟩ := (hmem c).1 hc
    exact ⟨i.2, j.2⟩
  · rw [hmem]
    constructor
    · rintro ⟨i', j', h, he⟩
      simp only [Prod.mk.injEq, Fin.val_inj] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨i, j, h, rfl⟩

/-- Member `i` is written as its name. -/
theorem names_ofOrder (i : Fin (FinEnum.card α)) :
    (ofOrder α deg marked).names[(i : ℕ)]? = some (formulaName (picName (nth α i))) := by
  simp [ofOrder]

/-- Member `i` is in color exactly when the element is marked. -/
theorem mem_marked_ofOrder (i : Fin (FinEnum.card α)) :
    (i : ℕ) ∈ (ofOrder α deg marked).marked ↔ marked (nth α i) := by
  simp [ofOrder, Fin.val_inj]

end PILean.Algebra.IndexLattice

/-! ### Divisors -/

namespace PILean.Diagram

/-- The divisors of `n`, ordered by divisibility. -/
def Divisor (n : ℕ) : Type := {d : ℕ // d ∈ n.divisors}

namespace Divisor

variable {n : ℕ}

/-- `a ≤ b` says that `a` divides `b`. -/
instance : PartialOrder (Divisor n) where
  le a b := a.1 ∣ b.1
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Subtype.ext (Nat.dvd_antisymm h h')

instance : DecidableLE (Divisor n) := fun a b => inferInstanceAs (Decidable (a.1 ∣ b.1))

instance : DecidableLT (Divisor n) := decidableLTOfDecidableLE

/-- The divisors in increasing order. -/
instance : FinEnum (Divisor n) := inferInstanceAs (FinEnum {d : ℕ // d ∈ n.divisors})

instance : PicName (Divisor n) := ⟨fun d => picName d.1⟩

theorem le_def (a b : Divisor n) : a ≤ b ↔ a.1 ∣ b.1 := .rfl

/-- One divisor covers another one exactly when the quotient is prime. -/
theorem covBy_iff (a b : Divisor n) : a ⋖ b ↔ ∃ p, p.Prime ∧ b.1 = a.1 * p := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have ha₀ : 0 < a := Nat.pos_of_mem_divisors ha
  simp only
  constructor
  · rintro ⟨hlt, hno⟩
    obtain ⟨⟨k, hk⟩, hne⟩ := lt_iff_le_and_ne.1 hlt
    simp only at hk
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hne (Subtype.ext (by simpa using hk.symm))
    obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hk1
    have h1 : a * p ∣ b := ⟨q, by rw [hk, Nat.mul_assoc]⟩
    refine ⟨p, hp, ?_⟩
    by_contra hcon
    refine hno (c := ⟨a * p, Nat.mem_divisors.2
      ⟨h1.trans (Nat.dvd_of_mem_divisors hb), (Nat.mem_divisors.1 hb).2⟩⟩) ?_ ?_
    · refine lt_iff_le_and_ne.2 ⟨Nat.dvd_mul_right .., fun h => hp.one_lt.ne ?_⟩
      exact (Nat.mul_right_inj ha₀.ne').1 (by simpa using congrArg Subtype.val h)
    · exact lt_iff_le_and_ne.2 ⟨h1, fun h => hcon (congrArg Subtype.val h).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨lt_iff_le_and_ne.2 ⟨Nat.dvd_mul_right .., fun h => hp.one_lt.ne ?_⟩, ?_⟩
    · exact (Nat.mul_right_inj ha₀.ne').1 (by simpa using congrArg Subtype.val h)
    · rintro ⟨c, hc⟩ h1 h2
      obtain ⟨⟨k, hk⟩, h1⟩ := lt_iff_le_and_ne.1 h1
      obtain ⟨h2, h3⟩ := lt_iff_le_and_ne.1 h2
      simp only at hk
      subst hk
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mul_dvd_mul_left ha₀ h2) with rfl | rfl
      · exact h1 (Subtype.ext (by simp))
      · exact h3 rfl

end Divisor

end PILean.Diagram

namespace PILean.Algebra.IndexLattice

open PILean.Diagram

/-- The divisors of `n`, with the quotient, a prime number, as the number of each line. The divisors
with the property `marked` are in color. -/
def divisors (n : ℕ) (marked : ℕ → Prop := fun _ => False) [DecidablePred marked] : IndexLattice :=
  ofOrder (Divisor n) (fun a b => b.1 / a.1) (fun a => marked a.1)

/-- **The picture shows divisibility**: a line with the number `p` joins two divisors of `n` exactly
when `p` is prime and the upper one is `p` times the lower one. -/
theorem mem_covers_divisors (n : ℕ) (marked : ℕ → Prop) [DecidablePred marked]
    (i j : Fin (FinEnum.card (Divisor n))) (p : ℕ) :
    ((i : ℕ), (j : ℕ), p) ∈ (divisors n marked).covers ↔
      p.Prime ∧ (nth (Divisor n) j).1 = (nth (Divisor n) i).1 * p := by
  rw [divisors, (presents_ofOrder _ _ _).mem_covers, Divisor.covBy_iff]
  have hi : 0 < (nth (Divisor n) i).1 := Nat.pos_of_mem_divisors (nth (Divisor n) i).2
  constructor
  · rintro ⟨⟨q, hq, h⟩, rfl⟩
    rw [h, Nat.mul_div_cancel_left _ hi]
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨p, hp, h⟩, by rw [h, Nat.mul_div_cancel_left _ hi]⟩

end PILean.Algebra.IndexLattice
