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

#doc (Manual) "Combinatorics and Order" =>
%%%
tag := "combinatorics"
%%%

```lean -show
namespace PILeanManual.CombinatoricsGuide
```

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

# Diagrams Built from the Object
%%%
tag := "diagram-model"
%%%

The modules `PILean.Diagram.*` draw finite combinatorial objects from the object: graphs,
orders, Young diagrams and tableaux, permutations, trees, set systems and lattice paths. Each
kind has these parts:

* plain data, which is the mathematical content. Examples are a relation on `Fin n` for a graph
  or an order, and a list of row lengths for a Young diagram. Another example is the one-line
  notation of a permutation.
* a pure layout, which gives exact rational positions.
* a builder, which draws a {name}`PILean.Diagram.Diagram`. A diagram is a list of marks. Each
  mark is an exact shape (a dot, a segment, a rectangle, a circle, a text). It has a tag for the
  part of the object that it shows ({name}`PILean.Diagram.Part`). A part is a
  vertex `i`, an edge `(i, j)` or a cell `(i, j)`. It can also be the entry of a cell, the strand
  of a value, a set or a step.

A diagram is drawn as a plane figure ({name}`PILean.Diagram.Diagram.toPlane`), with one plane
item for each mark, in order, from the exact points of the mark. Thus the diagram has the same
house style, themes, labels from the text engine, SVG and PNG as plane figures.

The functions {name}`PILean.Diagram.Diagram.edges`, {name}`PILean.Diagram.Diagram.cells` and
{name}`PILean.Diagram.Diagram.entries` list the parts of a diagram. You can use them in a test of
your own picture. The code below has an example.

# Graphs
%%%
tag := "diagram-graphs"
%%%

A {name}`PILean.Diagram.FinGraph` is an adjacency relation on `Fin n`, directed or not. The pairs
that it draws are {name}`PILean.Diagram.FinGraph.edgePairs`:

* for a directed graph, each `(i, j)` with `adj i j`. An arrow goes to `j`, also for a loop.
* for an undirected graph, each `(i, j)` with `i ≤ j`, and `adj i j` or `adj j i`.

A loop is a narrow curve on a free side of its vertex, and the name of the vertex is on another
side. On a circle, a loop points away from the center. The field `loopDir` of a
{name}`PILean.Diagram.Layout` gives another direction.

The exact layouts are the circle, the grid and given positions. The circle
({name}`PILean.Diagram.Layout.circular`) uses rational points exactly on the circle, near the
equally spaced angles.

```lean
/-- The cycle graph on seven vertices. -/
def cycle7 : FinGraph :=
  { n := 7
    adj := fun i j =>
      (i.val + 1) % 7 == j.val || (j.val + 1) % 7 == i.val }

/-- Its diagram, on a circle. -/
def cycle7Diagram : Diagram := cycle7.figure

/-- The diagram as a plane figure. -/
@[figure]
def heptagon : Plane.Figure := cycle7Diagram.toPlane
```

:::figure PILeanManual.CombinatoricsGuide.heptagon (alt := "Seven dots on a circle, labeled 0 to 6. Gray segments join each dot to its two neighbors, so they form a heptagon.")
:::

# Hasse Diagrams
%%%
tag := "diagram-hasse"
%%%

A {name}`PILean.Diagram.FinPoset` is a relation `le` on `Fin n`. Its diagram draws an edge from
`i` up to `j` exactly when `j` covers `i` ({name}`PILean.Diagram.FinPoset.covers`: `i < j` and
nothing strictly between). The elements are in layers by height, with the lowest at the bottom.
Each layer is in the order of the mean position of the elements that it covers.

The subsets of a set with three elements, as the bits of a number. The names are LaTeX, so a brace
that is drawn has a backslash before it, which is two backslashes in a string of Lean:

```lean
/-- The subsets of `{1, 2, 3}`, ordered by inclusion. -/
def subsets : FinPoset where
  n := 8
  le i j := i.val &&& j.val == i.val
  names := #["∅", "\\{1\\}", "\\{2\\}", "\\{1,2\\}",
    "\\{3\\}", "\\{1,3\\}", "\\{2,3\\}", "\\{1,2,3\\}"]

@[figure]
def subsetsFigure : Diagram :=
  { subsets.figure with title := "Subsets of {1, 2, 3}", width := 300 }

#guard subsetsFigure.edges.length == 12
```

:::figure PILeanManual.CombinatoricsGuide.subsetsFigure (alt := "A cube on its corner. The empty set is at the bottom, then the three sets with one element, the three sets with two elements, and the full set at the top. Twelve lines go up from a set to each set with one more element.") (width := "50%")
The eight subsets of `{1, 2, 3}` ordered by inclusion: each line joins a set to a set with one more
element.
:::

For a partial order, `i < j` exactly when a chain of covers goes from `i` to `j`. Thus the covers
are sufficient to give the order. That each edge goes up the page is a property of the layout, and
it is tested.

# Young Diagrams and Tableaux
%%%
tag := "diagram-young"
%%%

A {name}`PILean.Diagram.YoungShape` is a list of row lengths `λ` and a convention. The convention
is English or French. In English, row 0 is at the top, and cell `(i, j)` is the unit square
`[j, j + 1] × [-(i + 1), -i]`. In French, row 0 is at the bottom. A
{name}`PILean.Diagram.Tableau` is a filling, row by row.

```lean
/-- A Young diagram in the English convention. -/
def shape : YoungShape := { rows := [5, 3, 3, 1] }

@[figure]
def shapeFigure : Diagram :=
  { shape.figure with
    title := "The Young diagram of (5, 3, 3, 1)", width := 220 }

/-- A semistandard tableau in the French convention. -/
def filling : Tableau :=
  { entries := [[1, 1, 2, 4], [2, 3, 4], [4]], convention := .french }

@[figure]
def fillingFigure : Diagram :=
  { filling.figure with
    title := "A tableau of shape (4, 3, 1)", width := 200 }
```

:::figure PILeanManual.CombinatoricsGuide.shapeFigure (alt := "Rows of 5, 3, 3 and 1 unit squares from the top to the bottom, with their left ends in line.") (width := "40%")
The Young diagram of the partition `(5, 3, 3, 1)` of 12, in the English convention.
:::

:::figure PILeanManual.CombinatoricsGuide.fillingFigure (alt := "Three rows of squares, with the longest at the bottom. The entries are 1, 1, 2, 4 in the bottom row, 2, 3, 4 above it, and 4 at the top.") (width := "40%")
A semistandard tableau of shape `(4, 3, 1)` in the French convention: the entries do not decrease
along a row, and increase up a column.
:::

{name}`PILean.Diagram.Tableau.IsSemistandard` and {name}`PILean.Diagram.Tableau.IsStandard` check a
filling:

```lean (name := tableauCheck)
#eval decide filling.IsSemistandard
#eval decide filling.IsStandard
```

```leanResult tableauCheck
```

# Permutations
%%%
tag := "diagram-permutations"
%%%

A {name}`PILean.Diagram.FinPerm` is a permutation in one-line notation. It is drawn in five ways:

* one-line notation
* two-line notation
* the permutation matrix
* the cycle diagram, which is the functional graph on a circle, cycle by cycle
* the wiring diagram, with strand `i` from `(i, 2)` to `(σ i, 0)`.

```lean
/-- The permutation 42513. Its values start at 0. -/
def perm : FinPerm := { values := [3, 1, 4, 0, 2] }

@[figure]
def wiring : Diagram :=
  { perm.figure FinPerm.wiring with title := "The wiring of 42513" }

@[figure]
def cycles : Diagram :=
  { perm.figure FinPerm.cycles with
    title := "The cycles of 42513", width := 260 }
```

:::figure PILeanManual.CombinatoricsGuide.wiring (alt := "Five strands from the numbers 1 to 5 at the top to the numbers 1 to 5 at the bottom. Each pair of strands crosses at most one time.") (width := "60%")
The permutation 42513 as strands from each position to its value; the six crossings are its six
inversions.
:::

:::figure PILeanManual.CombinatoricsGuide.cycles (alt := "The numbers 1 to 5 on a circle. Arrows go from 1 to 4 and back, and from 3 to 5 and back. The number 2 has a loop.") (width := "50%")
The cycles of the permutation 42513: 1 and 4 change places, 3 and 5 change places, and 2 is fixed.
:::

# Trees
%%%
tag := "diagram-trees"
%%%

A {name}`PILean.Diagram.Forest` gives each vertex its parent. A {name}`PILean.Diagram.BinTree`
gives each vertex its left and right child. The two are drawn with the tidy layout of Reingold
and Tilford ({name}`PILean.Diagram.tidy`), in exact rationals:

* Subtrees are side by side, at least 1 apart.
* Each parent is centered over its first and its last child.
* A binary child without a sibling is to the side of its parent.

```lean
/-- The parent of each vertex. The vertex 0 is the root. -/
def parents : List (Option Nat) :=
  [none, some 0, some 0, some 0, some 1, some 1, some 2, some 3, some 3,
    some 3, some 7, some 7]

/-- The tree with these parents. -/
def rooted : Forest where
  n := 12
  parent v := parents.getD v none

@[figure]
def tree : Diagram := { rooted.figure with title := "A rooted tree" }
```

:::figure PILeanManual.CombinatoricsGuide.tree (alt := "A tree with the root 0 at the top and twelve vertices on four levels. Each parent is centered above its children.") (width := "70%")
A rooted tree with twelve vertices, where each edge joins a parent to its child.
:::

# Set Systems
%%%
tag := "diagram-sets"
%%%

A {name}`PILean.Diagram.SetSystem` is drawn as a Venn diagram of one to three sets, or as an
incidence drawing of any number of sets.

```lean
/-- The multiples of 2, of 3 and of 5 among the numbers 1 to 12. -/
def multiples : SetSystem where
  n := 12
  sets := [2, 3, 5].map fun m =>
    (List.range 12).filter fun x => (x + 1) % m == 0
  names := ((List.range 12).map fun x => toString (x + 1)).toArray
  setNames := #["2ℤ", "3ℤ", "5ℤ"]

@[figure]
def venn : Diagram :=
  { multiples.vennFigure with title := "Multiples of 2, 3 and 5" }
```

:::figure PILeanManual.CombinatoricsGuide.venn (alt := "Three circles that overlap, for the multiples of 2, of 3 and of 5. The numbers 6 and 12 are in the first two circles and 10 is in the first and the third. The numbers 1, 7 and 11 are outside all circles.") (width := "70%")
The numbers 1 to 12, sorted by whether 2, 3 or 5 divides them.
:::

The place of a name in a Venn diagram is a point in exactly the circles of the sets that have the
element. In an incidence drawing, a line goes from an element to each set that has it.

# Lattice Paths and Boards
%%%
tag := "diagram-paths"
%%%

A {name}`PILean.Diagram.LatticePath` is a list of integer steps. A Dyck path has the steps
`(1, ±1)`. A {name}`PILean.Diagram.Polyomino` is a list of cells. A Ferrers board is the
polyomino of a partition.

```lean
/-- The Dyck path UUDUUDDDUD, where `true` is a step up. -/
def path : LatticePath :=
  .ofDyck [true, true, false, true, true, false, false, false,
    true, false]

@[figure]
def dyck : Diagram :=
  { path.figure with title := "The Dyck path UUDUUDDDUD" }
```

:::figure PILeanManual.CombinatoricsGuide.dyck (alt := "A blue path of ten diagonal steps on a grid. It goes up two, down one, up two, down three to the start level, up one and down one.") (width := "70%")
A Dyck path with five up steps and five down steps: it ends at the level where it starts and never
goes below it.
:::

# Mathlib's Objects
%%%
tag := "diagram-mathlib"
%%%

The package `pilean-mathlib` draws the objects of Mathlib with these kinds:

* a simple graph (`SimpleGraph`) and a digraph (`Digraph`)
* a finite partial order, with its covers (`⋖`)
* a Young diagram (`YoungDiagram`) and a semistandard tableau
* a permutation (`Equiv.Perm`)
* a Dyck word (`DyckWord`)
* finsets, as sets of a Venn diagram.

The gallery of the package has a figure of each kind.
{ref "mathlib-objects-graphs"}[Drawing Mathlib Objects] shows how to draw your own object.

```lean -show
end PILeanManual.CombinatoricsGuide
```
