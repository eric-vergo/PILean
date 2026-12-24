/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Quandle
import Mathlib.Data.ZMod.Basic
import PILean.Topology.Link

/-!
# Colorings of a link diagram by a quandle

`d.drawColoring ink f` draws the link diagram `d` with the arc number `i` in the ink of its color
`f i`, an element of a quandle of Mathlib. `d.IsColoring f` says that `f` obeys the law of the
quandle at each crossing: the arc after the crossing has the color `f o ◃ f i`, where `i` is the arc
before it and `o` the arc that goes over. The colorings by `Quandle.Dihedral 3`, whose law is
`a ◃ b = 2 * a - b` in `ZMod 3`, are the colorings by three colors: at each crossing the three
colors are equal or all different (`PILean.Topology.LinkDiagram.isColoring_dihedral_three`).

The statements are about the diagram as it is drawn. No theorem here says that the colorings of two
diagrams of one knot correspond to each other.

## Main definitions

* `Arc.GoesOver`, `Arc.EndsAt`, `Arc.StartsAt`: how an arc is at a crossing.
* `LinkDiagram.IsColoring`: a coloring by a quandle. It can be decided.
* `LinkDiagram.dihedral n colors`: the colors of a list of numbers, as elements of `Dihedral n`.
* `LinkDiagram.drawColoring`: the drawing.
-/

namespace PILean.Topology

open Quandle PILean.Picture
open scoped Quandles

/-- The arc goes over at the crossing `c`. -/
def Arc.GoesOver (a : Arc) (c : Crossing) : Prop := ∃ p ∈ a.passes, p.at_ = c.at_ ∧ p.level = .over

/-- The arc ends under the crossing `c`. -/
def Arc.EndsAt (a : Arc) (c : Crossing) : Prop :=
  ∃ p ∈ a.passes.getLast?, p.at_ = c.at_ ∧ p.level = .under

/-- The arc starts under the crossing `c`. -/
def Arc.StartsAt (a : Arc) (c : Crossing) : Prop :=
  ∃ p ∈ a.passes.head?, p.at_ = c.at_ ∧ p.level = .under

instance {α : Type*} (o : Option α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ o, p x) :=
  match o with
  | none => isFalse (by simp)
  | some a => decidable_of_iff (p a) (by simp)

instance (a : Arc) (c : Crossing) : Decidable (a.GoesOver c) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

instance (a : Arc) (c : Crossing) : Decidable (a.EndsAt c) :=
  inferInstanceAs (Decidable (∃ x ∈ _, _))

instance (a : Arc) (c : Crossing) : Decidable (a.StartsAt c) :=
  inferInstanceAs (Decidable (∃ x ∈ _, _))

/-- The dihedral quandle is `ZMod n`, so equality is decidable. -/
instance (n : ℕ) : DecidableEq (Dihedral n) := inferInstanceAs (DecidableEq (ZMod n))

namespace LinkDiagram

variable {Q : Type*} [Quandle Q]

/-- `f` colors the arcs of the diagram, by their numbers in `d.arcs`, with elements of a quandle: at
each crossing there are an arc `o` that goes over, an arc `i` that ends and an arc `j` that starts
under it, and `f j = f o ◃ f i` at a positive crossing and `f i = f o ◃ f j` at a negative one. -/
def IsColoring (d : LinkDiagram) (f : ℕ → Q) : Prop :=
  ∀ c ∈ d.crossings, ∃ o i j : Fin d.arcs.length,
    d.arcs[o].GoesOver c ∧ d.arcs[i].EndsAt c ∧ d.arcs[j].StartsAt c ∧
      if 0 < c.sign then f j = f o ◃ f i else f i = f o ◃ f j

instance [DecidableEq Q] (d : LinkDiagram) (f : ℕ → Q) : Decidable (d.IsColoring f) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- Whether `f` is a coloring depends on the colors of the arcs alone. -/
theorem IsColoring.congr {d : LinkDiagram} {f g : ℕ → Q} (hf : d.IsColoring f)
    (h : ∀ i < d.arcs.length, f i = g i) : d.IsColoring g := by
  intro c hc
  obtain ⟨o, i, j, ho, hi, hj, e⟩ := hf c hc
  refine ⟨o, i, j, ho, hi, hj, ?_⟩
  rwa [← h o o.2, ← h i i.2, ← h j j.2]

/-- The colors of a list as elements of the dihedral quandle: arc `i` has the color number `i` of
the list modulo `n`. -/
def dihedral (n : ℕ) (colors : List ℕ) (i : ℕ) : Dihedral n := ((colors.getD i 0 : ℕ) : ZMod n)

/-- The color of an arc is the number in the list, when the numbers are less than `n`. -/
theorem val_dihedral {n : ℕ} (hn : 0 < n) {colors : List ℕ} (h : ∀ c ∈ colors, c < n) (i : ℕ) :
    ZMod.val (dihedral n colors i : ZMod n) = colors.getD i 0 := by
  refine ZMod.val_natCast_of_lt ?_
  rw [List.getD_eq_getElem?_getD]
  cases hc : colors[i]? with
  | none => exact hn
  | some c => exact h c (List.mem_of_getElem? hc)

/-- The law of the dihedral quandle does not depend on the direction of the lower strand. -/
theorem dihedral_act_eq_iff {n : ℕ} (a b c : Dihedral n) : b = a ◃ c ↔ c = a ◃ b := by
  constructor <;> rintro rfl
  · exact (dihedralAct.inv n a _).symm
  · exact (dihedralAct.inv n a _).symm

/-- In the dihedral quandle with three elements, `c = a ◃ b` says that `a`, `b`, `c` are equal or
all different. -/
theorem dihedral_three_iff (a b c : Dihedral 3) :
    c = a ◃ b ↔ (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  revert a b c
  change ∀ a b c : ZMod 3, c = 2 * a - b ↔ (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c)
  decide

/-- A coloring by the dihedral quandle with three elements is a coloring by three colors: at each
crossing the three arcs have one color or three. -/
theorem isColoring_dihedral_three (d : LinkDiagram) (f : ℕ → Dihedral 3) :
    d.IsColoring f ↔ ∀ c ∈ d.crossings, ∃ o i j : Fin d.arcs.length,
      d.arcs[o].GoesOver c ∧ d.arcs[i].EndsAt c ∧ d.arcs[j].StartsAt c ∧
        ((f o = f i ∧ f i = f j) ∨ (f o ≠ f i ∧ f i ≠ f j ∧ f o ≠ f j)) := by
  have key : ∀ (c : Crossing) (x y z : Dihedral 3),
      (if 0 < c.sign then z = x ◃ y else y = x ◃ z) ↔
        (x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ x ≠ z) := by
    intro c x y z
    split_ifs
    · exact dihedral_three_iff x y z
    · rw [dihedral_act_eq_iff]
      exact dihedral_three_iff x y z
  simp only [IsColoring, key]

/-- The diagram with each arc in the ink of its color. -/
def drawColoring {K Q : Type} [Scalar K] (d : LinkDiagram) (ink : Q → Ink) (f : ℕ → Q)
    (gap : Rat := 7 / 2) : Elem K :=
  d.drawColored (fun i => ink (f i)) gap

/-- The drawing of a coloring by numbers less than `n` is that of the coloring by the dihedral
quandle, with the ink of the number. -/
theorem drawColoring_dihedral {K : Type} [Scalar K] (d : LinkDiagram) {n : ℕ} (hn : 0 < n)
    (ink : ℕ → Ink) {colors : List ℕ} (h : ∀ c ∈ colors, c < n) (gap : Rat) :
    d.drawColoring (K := K) (Q := Dihedral n) (fun q => ink (ZMod.val (q : ZMod n)))
      (dihedral n colors) gap = d.drawColored (fun i => ink (colors.getD i 0)) gap := by
  simp only [drawColoring, val_dihedral hn h]

end LinkDiagram

end PILean.Topology
