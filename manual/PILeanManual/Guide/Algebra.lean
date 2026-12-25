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
They work as the diagrams of {ref "combinatorics"}[Combinatorics and Order] do. They have exact
marks with tags for the parts that they show, a decidable `Faithful` predicate, and a theorem
that the builder satisfies the predicate.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Diagram
```

The second import is for `@[figure]` and `figure_links`, which record a figure and the theorem
about it ({ref "trust"}[Trust and Proofs]). You do not need it for a picture alone.

These kinds account for each mark *by class*. The predicate takes the marks of each class of
part: objects, arrows and 2-cells, or cells, entries, headings and decorations. Each
list must be exactly the list of the builder, with the shape, the exact position and the
color role. It refuses a mark of all other parts.

# Commutative Diagrams
%%%
tag := "algebra-commutative"
%%%

A {name}`PILean.Diagram.CommDiagram` has these parts:

* objects, which are labels at exact positions, one unit between neighbors on a grid
* arrows ({name}`PILean.Diagram.CDArrow`: source, target, label, style, bend)
* 2-cells, which are optional
* *claims*. A claim is a pair of paths of arrows from one object, which the author says have
  the same composite.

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

* {name}`PILean.Diagram.CommDiagram.draw_faithful`: the drawn arrow bodies
  ({name}`PILean.Diagram.Diagram.arrows`) are exactly `(k, src, tgt)` for the arrows of the data,
  in order. The texts of the arrows are exactly their labels. Each tip, hook, bar, 2-cell and
  object label is the mark of the builder, at its exact position.
* {name}`PILean.Diagram.FinMaps.Commutes`: for maps between finite sets given by their tables,
  this predicate decides if the maps fit the arrows. It also decides if the two paths of each
  claim agree at each element.
* {name}`PILean.Diagram.FinMaps.StylesHold`: this decides if the marks of the styles are true of
  the maps. An arrow drawn `↣` or `↪` is injective, `↠` is surjective, `≅` is bijective, and `=`
  is the identity.

That a diagram commutes is a statement about the object. The picture gives it only through the
claims, which these predicates decide. The package `pilean-mathlib` states the two predicates
for morphisms of a category ({ref "algebra-mathlib"}[below]):

* The drawn square commutes exactly when it is a `CommSq`.
* The drawing `0 → A ↣ B ↠ C → 0` of a short complex has correct marks, and the complex is
  exact, exactly when the complex is `ShortExact`.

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

/-- The figure is the square's diagram, whose arrows are written out. The
reductions commute and are surjective, as their tips say.
The statement begins with the figure written out, with the definitions it is
built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem squareFigure_spec :
    square = ({
      objects := #["ℤ/12", "ℤ/6", "ℤ/4", "ℤ/2"]
      pos := #[(0, 0), (1, 0), (0, -1), (1, -1)]
      arrows := [{ src := 0, tgt := 1, label := "π₆", style := .epi },
        { src := 0, tgt := 2, label := "π₄", style := .epi, swap := true },
        { src := 1, tgt := 3, label := "π₂", style := .epi },
        { src := 2, tgt := 3, label := "π₂", style := .epi, swap := true }]
      paths := [(0, [0, 2], [1, 3])] } : CommDiagram) ∧
    (squareFigure = square.figure.toPlane ∧
    square.figure.arrows = [(0, 0, 1), (1, 0, 2), (2, 1, 3), (3, 2, 3)] ∧
    maps.Commutes square = true ∧ maps.StylesHold square = true) := by
  refine ⟨rfl, ?_⟩
  exact ⟨rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

figure_links squareFigure squareFigure_spec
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
  light and dark. {name}`PILean.Diagram.FinMagma.entries_table`: the entry of cell `(a, b)` is
  the name of `a * b`, and each cell has its entry. {name}`PILean.Diagram.FinMagma.FaithfulTable`
  accounts for the cells, their colors, the entries, the headings and the two rules.
* The Cayley graph ({name}`PILean.Diagram.FinMagma.cayley`) for a list of generators is a
  commutative diagram. It has an arrow `g → g * s` in the color of each generator `s`. For an
  involution, it has one line without a tip for each pair `{g, g s}`.
  {name}`PILean.Diagram.FinMagma.mem_cayleyArrows` says which arrows the data has.

```lean
/-- `ℤ/5` under addition. -/
def z5 : FinMagma :=
  { n := 5
    mul := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩ }

/-- Its Cayley table. -/
@[figure]
def z5Table : Plane.Figure := z5.tableFigure.toPlane

/-- The table is a group, commutative, and its entries are the sums.
The statement begins with the figure written out, with the definitions it is
built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem z5Table_spec :
    z5 = ({
      n := 5
      mul := fun a b =>
        ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩ } : FinMagma) ∧
    (z5Table = z5.tableFigure.toPlane ∧
    z5.isGroup = true ∧ z5.isCommutative = true ∧
    z5.FaithfulTable z5.tableFigure) := by
  refine ⟨rfl, ?_⟩
  exact ⟨rfl, by decide +kernel, by decide +kernel,
    z5.tableFigure_faithful (by decide)⟩

figure_links z5Table z5Table_spec
```

:::figure PILeanManual.AlgebraGuide.z5Table (alt := "The addition table of the integers modulo 5, with headings 0 to 4 along the top and the left. Each cell holds the sum modulo 5, tinted in the color of the sum. Thus the colors run in diagonal bands.")
:::

A lattice of subgroups is a Hasse diagram ({ref "diagram-hasse"}[Hasse Diagrams]) whose order is
inclusion. A {name}`PILean.Diagram.FinPoset` can mark elements. The dots of marked elements are
drawn in an accent color ({name}`PILean.Diagram.FinGraph.ink_of_faithful`). The package
`pilean-mathlib` connects that mark to `Subgroup.Normal`.

# Quivers
%%%
tag := "algebra-quivers"
%%%

A {name}`PILean.Diagram.FinQuiver` has vertices and arrows. There can be more than one arrow
between two vertices, and loops. A quiver can also have a dimension vector. Then each vertex has
its dimension as its label.

A quiver is drawn as a commutative diagram without claims. Parallel arrows are side by side,
with their labels on the outer side. Loops become larger one after the other, and they hang down
at vertices below the middle. {name}`PILean.Diagram.FinQuiver.arrows_toCommDiagram`: the drawn
arrows are the arrows of the quiver.

# Mathlib's Objects
%%%
tag := "algebra-mathlib"
%%%

The package `pilean-mathlib` realizes a commutative diagram in a category. A realization has an
object for each object of the diagram and, for each arrow, a morphism between the objects of its
ends. For such a realization:

* `Commutes` says that the composites of the two paths of each claim are equal.
* `StylesHold` says that `↣` and `↪` are `Mono`, `↠` is `Epi`, `≅` is `IsIso` and `=` is an
  identity.
* The drawn square of `f`, `g`, `h`, `i` commutes exactly when `CommSq f g h i`.
* The triangle commutes exactly when `f ≫ g = h`.
* The drawing `0 → A ↣ B ↠ C → 0` of a short complex `S` has correct marks, and `S` is exact,
  exactly when `S.ShortExact`.

For a group enumerated by `e : Fin n ≃ G`, the cell `(a, b)` of the table holds `e a * e b`.
The table is a group. It is symmetric exactly when `G` is commutative, and its center is
`Subgroup.center G`.

The gallery of the package draws the Cayley table, a Cayley graph and the lattice of subgroups
of the dihedral group of order 8. Its theorem says these things:

* The ten drawn subgroups are all its subgroups, each one time.
* The edges are the covers `⋖`.
* A dot has the accent color exactly when its subgroup is normal.

{ref "mathlib-objects-groups"}[Drawing Mathlib Objects] shows how to draw your own group.

# What Is Proved and What Is Tested
%%%
tag := "algebra-proved"
%%%

These facts are proved:

* which marks are drawn, of which part, in which order, at which exact rational positions, and
  with which color role
* that the texts are the labels and the names of the products
* on finite data, commutation, the marks of the styles of the arrows, and the group axioms
* in `pilean-mathlib`, the same facts for the morphisms and the groups of Mathlib.

These properties are tested:

* that the pictures are good: arrows away from the labels, parallel arrows apart, and the layout
  checks of plane figures in the two themes
* the estimate of the box of a label from its length
* the text itself: the typesetting of LeAnTeX, or the lettering
* the values of the colors, floating point and the pixels.

```lean -show
end PILeanManual.AlgebraGuide
```
