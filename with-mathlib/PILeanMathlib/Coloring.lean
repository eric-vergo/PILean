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
before it and `o` the arc that goes over. `Quandle.Dihedral 3` has the law `a ◃ b = 2 * a - b` in
`ZMod 3`: at each crossing the three colors are equal or all different. `drawColoring` does not ask
for this law, and `decide (d.IsColoring f)` tests it.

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
under it, and `f j = f o ◃ f i` at a positive crossing and `f i = f o ◃ f j` at a negative one.

This is a statement about the crossings that the data of the diagram gives. So it is meant for a
diagram without problems (`d.problems = []`): a diagram without a crossing has each `f` as a
coloring. -/
def IsColoring (d : LinkDiagram) (f : ℕ → Q) : Prop :=
  ∀ c ∈ d.crossings, ∃ o i j : Fin d.arcs.length,
    d.arcs[o].GoesOver c ∧ d.arcs[i].EndsAt c ∧ d.arcs[j].StartsAt c ∧
      if 0 < c.sign then f j = f o ◃ f i else f i = f o ◃ f j

instance [DecidableEq Q] (d : LinkDiagram) (f : ℕ → Q) : Decidable (d.IsColoring f) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The colors of a list as elements of the dihedral quandle: arc `i` has the color number `i` of
the list modulo `n`. -/
def dihedral (n : ℕ) (colors : List ℕ) (i : ℕ) : Dihedral n := ((colors.getD i 0 : ℕ) : ZMod n)

/-- The diagram with each arc in the ink of its color. -/
def drawColoring {K Q : Type} [Scalar K] (d : LinkDiagram) (ink : Q → Ink) (f : ℕ → Q)
    (gap : Rat := 7 / 2) : Elem K :=
  d.drawColored (fun i => ink (f i)) gap

end LinkDiagram

end PILean.Topology
