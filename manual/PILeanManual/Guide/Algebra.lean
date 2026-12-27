/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Algebra and Categories" =>
%%%
tag := "algebra"
%%%

```lean -show
namespace PILeanManual.AlgebraGuide
```

The modules `PILean.Diagram.CommDiagram`, `PILean.Diagram.Group` and `PILean.Diagram.Quiver` draw
commutative diagrams, Cayley tables and graphs of finite groups, and quivers from their data.
They work as the diagrams of {ref "combinatorics"}[Combinatorics and Order] do. They have marks at
exact rational positions, with tags for the parts that they show.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Diagram
```

The second import is for `@[figure]`, which records a figure
({ref "trust-build"}[Builds, Fingerprints and Checks]). You do not need it for a picture alone.

# Commutative Diagrams
%%%
tag := "algebra-commutative"
%%%

A {name}`PILean.Diagram.CommDiagram` has these parts:

* objects, which are labels at exact positions, one unit between neighbors on a grid
* arrows ({name}`PILean.Diagram.CDArrow`: source, target, label, style, bend)
* 2-cells, which are optional
* pairs of paths (`paths`). Each pair has two paths of arrows from one object, which the author
  says have the same composite.

The styles ({name}`PILean.Diagram.ArrowStyle`) are the conventions of the subject:

* `↣` for a monomorphism, with a second tip at the tail
* `↠` for an epimorphism, with two tips
* `≅` written next to an isomorphism
* a hook `↪` for an inclusion
* a dashed arrow
* a double line for an equality
* a bar `↦`
* a line without a tip.

The body of an arrow uses the segment between the centers of the objects. It starts where the
segment leaves the box of the first label. It ends where the segment goes into the box of the
second label. A bent arrow is a quadratic Bézier curve, and a loop is a cubic Bézier curve.
They are both sampled at exact rational parameters. Parallel straight arrows are side by side.
The label is written next to the middle of the body, on the left side of the arrow, or on the
right side with `swap`.

For maps between finite sets given by their tables, two functions check the data of a diagram:

* {name}`PILean.Diagram.FinMaps.Commutes`: the maps fit the arrows, and the two paths of each pair
  agree at each element.
* {name}`PILean.Diagram.FinMaps.StylesHold`: the styles agree with the maps. An arrow with the
  style `↣` or `↪` is injective, `↠` is surjective, `≅` is bijective, and `=` is the identity.

That a diagram commutes is a statement about the object, and the picture does not show it.

```lean
/-- Reduction modulo `m` on `{0, …, n - 1}`, as a table. -/
def reduction (n m : Nat) : Array Nat :=
  ((List.range n).map (· % m)).toArray

/-- The square of reductions of `ℤ/12`. -/
def square : CommDiagram where
  objects := #["ℤ/12", "ℤ/6", "ℤ/4", "ℤ/2"]
  pos := #[(0, 0), (1, 0), (0, -1), (1, -1)]
  arrows := [{ src := 0, tgt := 1, label := "π₆", style := .epi },
    { src := 0, tgt := 2, label := "π₄", style := .epi, swap := true },
    { src := 1, tgt := 3, label := "π₂", style := .epi },
    { src := 2, tgt := 3, label := "π₂", style := .epi, swap := true }]
  paths := [(0, [0, 2], [1, 3])]

/-- The reductions. -/
def maps : FinMaps where
  card := #[12, 6, 4, 2]
  fn := #[reduction 12 6, reduction 12 4, reduction 6 2, reduction 4 2]

/-- The square as a plane figure. -/
@[figure]
def squareFigure : Plane.Figure := square.figure.toPlane

#guard maps.Commutes square && maps.StylesHold square
```

:::figure PILeanManual.AlgebraGuide.squareFigure (alt := "A square. ℤ/12 is at the top left, with two-headed arrows to ℤ/6 on its right and ℤ/4 below it. Both have two-headed arrows to ℤ/2 at the bottom right. The arrows are labeled π₆, π₄, π₂ and π₂.")
:::

# Finite Groups
%%%
tag := "algebra-groups"
%%%

A {name}`PILean.Diagram.FinMagma` is a binary operation on `Fin n`, given by its table. The
library checks if it is a group, and does not assume it. {name}`PILean.Diagram.FinMagma.isGroup`
decides associativity, an identity and inverses on the table.
{name}`PILean.Diagram.FinMagma.isCommutative` and {name}`PILean.Diagram.FinMagma.centre` decide
the other properties that a table shows.

* The Cayley table ({name}`PILean.Diagram.FinMagma.table`) writes the name of `a * b` in cell
  `(a, b)`. The cell is tinted in the color of `a * b`, which is one of twelve series colors,
  light and dark.
* The Cayley graph ({name}`PILean.Diagram.FinMagma.cayley`) for a list of generators is a
  commutative diagram. It has an arrow `g → g * s` in the color of each generator `s`. For an
  involution, it has one line without a tip for each pair `{g, g s}`.

```lean
/-- `ℤ/5` under addition. -/
def z5 : FinMagma :=
  { n := 5
    mul := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩ }

/-- Its Cayley table. -/
@[figure]
def z5Table : Plane.Figure := z5.tableFigure.toPlane

#guard z5.isGroup && z5.isCommutative
```

:::figure PILeanManual.AlgebraGuide.z5Table (alt := "The addition table of the integers modulo 5, with headings 0 to 4 along the top and the left. Each cell holds the sum modulo 5, tinted in the color of the sum. Thus the colors run in diagonal bands.")
:::

A lattice of subgroups is a Hasse diagram ({ref "diagram-hasse"}[Hasse Diagrams]) whose order is
inclusion. A {name}`PILean.Diagram.FinPoset` can mark elements. The dots of marked elements are
drawn in an accent color. The package `pilean-mathlib` marks the normal subgroups in this way.

# Quivers
%%%
tag := "algebra-quivers"
%%%

A {name}`PILean.Diagram.FinQuiver` has vertices and arrows. There can be more than one arrow
between two vertices, and loops. A quiver can also have a dimension vector. Then each vertex has
its dimension as its label.

A quiver is drawn as a commutative diagram without pairs of paths. Parallel arrows are side by side,
with their labels on the outer side. Loops become larger one after the other, and they hang down
at vertices below the middle.

# Mathlib's Objects
%%%
tag := "algebra-mathlib"
%%%

For a group enumerated by `e : Fin n ≃ G`, the package `pilean-mathlib` makes the table of `G`: the
cell `(a, b)` holds the name of `e a * e b`.

The gallery of the package draws the Cayley table, a Cayley graph and the lattice of subgroups
of the dihedral group of order 8. In the lattice, a dot in the accent color is a normal subgroup.

{ref "mathlib-objects-groups"}[Drawing Mathlib Objects] shows how to draw your own group.

# Limits
%%%
tag := "algebra-limits"
%%%

* The box of a label is estimated from the length of the label. For a long label, look at the
  picture: an arrow can come too near to it.
* The layout checks of plane figures ({ref "plane-checks"}[Checks]) find parts that are too close
  together, in the two themes.

```lean -show
end PILeanManual.AlgebraGuide
```
