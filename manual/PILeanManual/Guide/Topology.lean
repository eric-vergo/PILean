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

#doc (Manual) "Knots, Surfaces and Complexes" =>
%%%
tag := "topology"
%%%

```lean -show
namespace PILeanManual.TopologyGuide
```

The modules `PILean.Topology.*` draw the objects of low-dimensional topology: knots, links and
braids, polygons with identified edges, surfaces, cobordisms, covering spaces and simplicial
complexes.

Each object is combinatorial data. The function `draw` of the object gives an element of a
picture ({ref "pictures"}[Pictures]). Thus you can put it beside each other element of a picture,
and move it, turn it or change its style. A color or a line width that you give to the element
applies to all its lines.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture PILean.Topology
```

The second import is for `@[figure]` and `figure_links`, which record a figure and the theorem
about it ({ref "trust"}[Trust and Proofs]). You do not need it for a picture alone.

The data is exact, and the kernel decides statements about it. The curves are drawn for the
reader. Each section tells you which part is which.

With the package `pilean-mathlib`, you can draw a braid or a relation from an element of a
`FreeGroup`, and a covering from permutations
({ref "mathlib-objects-categories"}[Drawing Mathlib Objects]).

# Knots and Links
%%%
tag := "topology-knots"
%%%

{name}`PILean.Topology.knot` gives a diagram of the table of knots, by its name.
{name}`PILean.Topology.link` gives a diagram of the table of links: `link 6 3 2` is the link 6³₂.
A name that is not in the table is an error when you compile the file.
{name}`PILean.Topology.trefoil`, {name}`PILean.Topology.figureEight`,
{name}`PILean.Topology.hopfLink`, {name}`PILean.Topology.whiteheadLink` and
{name}`PILean.Topology.borromeanRings` have names of their own.

```lean
/-- The knot 6₂. -/
def sixTwo : LinkDiagram := knot 6 2

/-- Three knots. -/
@[figure]
def knots : Picture Rat where
  title := "Three knots"
  description := "The trefoil, the figure-eight knot and the knot 6₂."
  elems :=
    [ trefoil.draw,
      figureEight.draw (arrows := true) |>.shift (5, 0),
      sixTwo.draw |>.shift (10, 0) |>.accent 0 ]

/-- The figure is written out, with its last knot. The trefoil is
positive, and the other two diagrams have 4 and 6 crossings. -/
theorem knots_spec :
    knots = {
      title := "Three knots"
      description := "The trefoil, the figure-eight knot and the knot 6₂."
      elems :=
        [ trefoil.draw,
          figureEight.draw (arrows := true) |>.shift (5, 0),
          sixTwo.draw |>.shift (10, 0) |>.accent 0 ] } ∧
    sixTwo = knot 6 2 ∧
    trefoil.signs = [1, 1, 1] ∧
    trefoil.jones.terms = [(2, 1), (6, 1), (8, -1)] ∧
    figureEight.crossingNumber = 4 ∧
    sixTwo.crossingNumber = 6 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links knots knots_spec
```

:::figure PILeanManual.TopologyGuide.knots (alt := "Three knot diagrams in a row: the trefoil with three crossings, the figure-eight knot with four crossings and an arrow, and in blue the knot 6₂ with six crossings. At each crossing the strand below has a gap.")
:::

The table has the 14 prime knots with three to seven crossings, and 18 links with two to seven
crossings. {name}`PILean.Topology.linkTable` is the full table.

You write a diagram of your own as the points that each strand goes through.
{name}`PILean.Topology.over` and {name}`PILean.Topology.under` are the two strands at a crossing,
and {name}`PILean.Topology.thru` is a point without a crossing.

```lean
/-- Two circles that are linked. -/
def hopf : LinkDiagram :=
  ⟨[.loop [over 0 1, thru (-2) 0, under 0 (-1), thru 1 0],
    .loop [under 0 1, thru (-1) 0, over 0 (-1), thru 2 0]]⟩

example : hopf.problems = [] ∧ hopf.linking 0 1 = 1 := by
  decide +kernel
```

{name}`PILean.Topology.LinkDiagram.problems` lists the errors in the data. An example is a crossing
with two strands over.

The line of the strand below stops near the crossing. Nothing with the color of the page is drawn
there. Thus the lines of the picture are the arcs of the diagram
({name}`PILean.Topology.Strand.arcs_curves`), and the background can have each color.

These are computed from the data, and the kernel can decide statements about them:

* the crossings and their signs ({name}`PILean.Topology.LinkDiagram.crossings`,
  {name}`PILean.Topology.LinkDiagram.signs`)
* the writhe and the linking numbers ({name}`PILean.Topology.LinkDiagram.writhe`,
  {name}`PILean.Topology.LinkDiagram.linking`)
* the Gauss code ({name}`PILean.Topology.LinkDiagram.gauss`)
* the Kauffman bracket and the Jones polynomial ({name}`PILean.Topology.LinkDiagram.bracket`,
  {name}`PILean.Topology.LinkDiagram.jones`).

The Jones polynomial has the exponents of the square root of `t`: the term `(2, 1)` is `t`.

These facts are not theorems:

* That the diagram with a name has the type of the knot with this name. The tests compare the Jones
  polynomials of the knots and the determinants of the links with the known values. The links 7²₃ and
  7²₄ have one determinant, and the tests compare their components.
* That the strands meet at the crossings alone.
  {name}`PILean.Topology.LinkDiagram.strayMeetings` examines the exact curves, and the tests run it
  for the table.

# Reidemeister Moves
%%%
tag := "topology-moves"
%%%

{name}`PILean.Topology.reidemeister1`, {name}`PILean.Topology.reidemeister2` and
{name}`PILean.Topology.reidemeister3` are pairs of diagrams with open strands.
{name}`PILean.Topology.Move.mirror` exchanges over and under.

```lean
/-- The second and the third move. -/
@[figure]
def moves : Picture Rat where
  title := "Two Reidemeister moves"
  elems :=
    [ reidemeister2.draw (palette := strandInks),
      reidemeister3.draw (palette := strandInks)
        |>.shift (7, 0) ]

/-- The figure is written out, and the two moves keep the
Kauffman bracket. -/
theorem moves_spec :
    moves = {
      title := "Two Reidemeister moves"
      elems :=
        [ reidemeister2.draw (palette := strandInks),
          reidemeister3.draw (palette := strandInks)
            |>.shift (7, 0) ] } ∧
    reidemeister2.before.tangleBracket =
      reidemeister2.after.tangleBracket ∧
    reidemeister3.before.tangleBracket =
      reidemeister3.after.tangleBracket :=
  ⟨rfl, reidemeister2_bracket.1, reidemeister3_bracket.1⟩

figure_links moves moves_spec
```

:::figure PILeanManual.TopologyGuide.moves (alt := "Two pairs of diagrams, each with an arrow in both directions between its two sides. On the left, a blue strand crosses over an orange strand two times, and then the strands are apart. On the right, a green strand is on the left of a crossing, and then on its right.")
:::

{name}`PILean.Topology.reidemeister_sameEnds` states that the two sides of each move have the same
ends. {name}`PILean.Topology.reidemeister1_bracket` gives the factor of the first move. The curves
between the ends are illustrations.

# Braids
%%%
tag := "topology-braids"
%%%

A {name}`PILean.Topology.BraidWord` is a word in the generators `σ i` and their inverses. You write
it as a product, or with {name}`PILean.Topology.braid` as a list of numbers: `braid 3 [1, -2]` is
`σ 1 * (σ 2)⁻¹`. The strands go down the page. In `σ i` the strand that goes to the left is over.

```lean
/-- A braid of three strands with four letters. -/
def word : BraidWord 3 := (σ 1 * (σ 2)⁻¹) ^ 2

/-- A braid and its closure. -/
@[figure]
def braids : Picture Rat where
  title := "A braid and its closure"
  elems :=
    [ word.draw (palette := strandInks),
      word.closure.draw |>.shift (9 / 2, 0) ]

/-- The figure is written out with the letters of the word. The
closure has a crossing for each letter, with the sign of the letter,
and the Jones polynomial of the figure-eight knot. -/
theorem braids_spec :
    braids = {
      title := "A braid and its closure"
      elems :=
        [ word.draw (palette := strandInks),
          word.closure.draw |>.shift (9 / 2, 0) ] } ∧
    word = braid 3 [1, -2, 1, -2] ∧
    word.HasCrossings word.closure ∧
    word.perm = [1, 2, 0] ∧
    word.closure.jones = figureEight.jones := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links braids braids_spec
```

:::figure PILeanManual.TopologyGuide.braids (alt := "On the left a braid of three strands in three colors with four crossings. On the right the same braid in black, with three nested arcs that go round the right side and join the bottom to the top.")
:::

{name}`PILean.Topology.BraidWord.closure` puts the arcs on the right side.
{name}`PILean.Topology.BraidWord.ring` puts the strands round a center.

These facts are proved:

* The crossing of a letter has the sign of its exponent
  ({name}`PILean.Topology.Letter.crossing_sign`).
* The permutation of a product, of an inverse, and of the two sides of each relation of the braid
  group ({name}`PILean.Topology.BraidWord.place_mul`,
  {name}`PILean.Topology.BraidWord.place_mul_inv`, {name}`PILean.Topology.BraidWord.place_comm`,
  {name}`PILean.Topology.BraidWord.place_braid`).
* The writhe of a product and of an inverse ({name}`PILean.Topology.BraidWord.writhe_mul`,
  {name}`PILean.Topology.BraidWord.writhe_inv`).

{name}`PILean.Topology.BraidWord.HasCrossings` is a decidable statement about one word. No function
decides if two words are the same braid.

{name}`PILean.Topology.torusKnot` draws the torus knot of type `(p, q)`, as you see a curve on a
torus from above.

```lean
/-- The torus knot (3, 5). -/
def torus35 : LinkDiagram := torusKnot 3 5

/-- The torus link (3, 3). -/
def torus33 : LinkDiagram := torusKnot 3 3

/-- A torus knot and a torus link. -/
@[figure]
def torusKnots : Picture Rat where
  title := "The torus knot (3, 5) and the torus link (3, 3)"
  elems :=
    [ torus35.draw,
      torus33.draw (palette := strandInks)
        |>.shift (15 / 2, 0) ]

/-- The figure is written out, with its diagrams. The knot has 10
positive crossings, and two components of the link have the linking
number 1. -/
theorem torusKnots_spec :
    torusKnots = {
      title := "The torus knot (3, 5) and the torus link (3, 3)"
      elems :=
        [ torus35.draw,
          torus33.draw (palette := strandInks)
            |>.shift (15 / 2, 0) ] } ∧
    torus35 = torusKnot 3 5 ∧ torus33 = torusKnot 3 3 ∧
    torus35.signs = List.replicate 10 1 ∧
    torus33.linking 0 1 = 1 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide +kernel

figure_links torusKnots torusKnots_spec
```

:::figure PILeanManual.TopologyGuide.torusKnots (alt := "On the left a closed curve with five lobes that goes three times round a center. On the right three closed curves in three colors, each linked with the other two, with three lobes.")
:::

# Polygons With Identified Edges
%%%
tag := "topology-polygons"
%%%

An {name}`PILean.Topology.EdgeWord` gives the names of the edges of a polygon, counterclockwise from
the bottom. An inverse has its arrow in the opposite direction.

```lean
/-- The word of a square whose edges are glued to a Klein bottle. -/
def kleinWord : EdgeWord :=
  side "a" * side "b" * (side "a")⁻¹ * side "b"

/-- The square with its glued edges. -/
@[figure]
def klein : Picture Rat where
  title := "The Klein bottle"
  width := 160
  elems := [kleinWord.draw (tint := some .faint)]

/-- The figure is written out, with its word. The surface has one
vertex and the Euler characteristic 0, and it has no orientation. -/
theorem klein_spec :
    klein = {
      title := "The Klein bottle"
      width := 160
      elems := [kleinWord.draw (tint := some .faint)] } ∧
    kleinWord = side "a" * side "b" * (side "a")⁻¹ * side "b" ∧
    kleinWord = EdgeWord.kleinBottle ∧
    kleinWord.vertices = 1 ∧ kleinWord.euler = 0 ∧
    kleinWord.orientable = false ∧
    kleinWord.surface? = some ⟨0, 2⟩ := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links klein klein_spec
```

:::figure PILeanManual.TopologyGuide.klein (alt := "A gray square. The bottom and the top edge are blue with the name a and arrows to the right. The right edge is orange with the name b and an arrow up, and the left edge is orange with the name b and an arrow down.")
:::

{name}`PILean.Topology.EdgeWord.torus`, {name}`PILean.Topology.EdgeWord.kleinBottle`,
{name}`PILean.Topology.EdgeWord.projectivePlane` and {name}`PILean.Topology.EdgeWord.sphere` have
names of their own. {name}`PILean.Topology.EdgeWord.orientableWord` and
{name}`PILean.Topology.EdgeWord.nonorientableWord` give the words of the other closed surfaces.

Edges that are identified have one name, one color and one kind of line. A word with
at most three names has the accent colors, and a word with more names has six colors. From the
seventh name on, the colors repeat with dashed lines, and from the 13th name on with dotted lines.
After 18 names only the names decide. The corners that are identified have one mark: a dot in one of five colors, and from the
sixth class on a ring in one of these colors. After ten classes the marks repeat.

The word is the data. The classes of the corners, the Euler
characteristic and the orientation are computed from the word, and the kernel decides statements
about them. That the glued polygon is the surface of
{name}`PILean.Topology.EdgeWord.surface?` is the classification of surfaces. This library does not
prove it.

# Surfaces
%%%
tag := "topology-surfaces"
%%%

A {name}`PILean.Topology.ClosedSurface` is a sphere with handles and crosscaps.
{name}`PILean.Topology.genus` gives the orientable surface of a genus.

```lean
/-- The surface of genus 2. -/
def genusTwo : ClosedSurface := genus 2

/-- A torus with its two curves, and a surface of genus 2. -/
@[figure]
def surfaces : Picture Rat where
  title := "The torus and the surface of genus 2"
  elems :=
    [ torusSurface.draw (curves := true),
      genusTwo.draw |>.shift (5, 0) ]

/-- The figure is written out, with its surfaces. They have one and
two holes, and the Euler characteristics 0 and -2. -/
theorem surfaces_spec :
    surfaces = {
      title := "The torus and the surface of genus 2"
      elems :=
        [ torusSurface.draw (curves := true),
          genusTwo.draw |>.shift (5, 0) ] } ∧
    genusTwo = genus 2 ∧
    torusSurface.holes.length = 1 ∧ torusSurface.euler = 0 ∧
    genusTwo.holes.length = 2 ∧ genusTwo.euler = -2 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links surfaces surfaces_spec
```

:::figure PILeanManual.TopologyGuide.surfaces (alt := "Line drawings of two surfaces. The torus has one hole, an orange curve round the hole and a blue curve round the tube, dashed behind. The surface of genus 2 has two holes and a waist between them.")
:::

{name}`PILean.Topology.ClosedSurface.holes_length` states that there is one hole for each handle and
one mark for each crosscap. The lines are the usual drawing of the surface. They are not a
projection that is computed from a surface in space.

# Cobordisms
%%%
tag := "topology-cobordisms"
%%%

A {name}`PILean.Topology.Cobordism` is a surface between circles at the top and circles at the
bottom. It is made from six pieces: {name}`PILean.Topology.cylinder`, {name}`PILean.Topology.birth`,
{name}`PILean.Topology.death`, {name}`PILean.Topology.merge`, {name}`PILean.Topology.split` and
{name}`PILean.Topology.swap`. The surface `f >>> g` has `g` below `f`, and `f + g` has `g` on the
right of `f`. The type has the numbers of circles. Thus `split >>> death` is an error.

```lean
/-- A circle that splits and joins again. -/
def handle : Cobordism 1 1 := split >>> merge

/-- The left circle splits, and its right part joins the right
circle. -/
def shifted : Cobordism 2 2 :=
  (split + cylinder) >>> (cylinder + merge)

/-- Two circles that change places and then join. -/
def crossed : Cobordism 2 1 := swap >>> merge

/-- Three surfaces from pieces. -/
@[figure]
def cobordisms : Picture Rat where
  title := "Cobordisms"
  elems :=
    [ handle.draw,
      shifted.draw (cuts := true) |>.shift (5, 0),
      crossed.draw |>.shift (10, 0) ]

/-- The figure is written out, with its surfaces. The first one has
the genus 1, and the other two have the genus 0. -/
theorem cobordisms_spec :
    cobordisms = {
      title := "Cobordisms"
      elems :=
        [ handle.draw,
          shifted.draw (cuts := true) |>.shift (5, 0),
          crossed.draw |>.shift (10, 0) ] } ∧
    handle = split >>> merge ∧
    shifted = (split + cylinder) >>> (cylinder + merge) ∧
    crossed = swap >>> merge ∧
    handle.genus? = some 1 ∧ shifted.genus? = some 0 ∧
    crossed.genus? = some 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links cobordisms cobordisms_spec
```

:::figure PILeanManual.TopologyGuide.cobordisms (alt := "Three line drawings of surfaces between circles. The first one goes from one circle to one circle and has a hole. The second one goes from two circles to two circles. In the third one two tubes cross, the left one in front, and then join.")
:::

{name}`PILean.Topology.Cobordism.rows_fit` states that each row of pieces starts with the circles
with which the row above ends. The Euler characteristic, the components
({name}`PILean.Topology.Cobordism.components`) and the genus
({name}`PILean.Topology.Cobordism.genus?`) are computed from the expression. The shape of the lines
is an illustration.

# Covering Spaces
%%%
tag := "topology-coverings"
%%%

A {name}`PILean.Topology.RoseCover` is a finite covering of a wedge of circles. For each circle you
give the permutation of the sheets.

```lean
/-- A covering of the figure eight with three sheets. -/
def cover : RoseCover where
  sheets := 3
  perms := [[1, 2, 0], [0, 2, 1]]

/-- The covering above the wedge of two circles. -/
@[figure]
def covering : Picture Rat where
  title := "A covering of a wedge of two circles"
  width := 200
  elems := [cover.draw]

/-- The figure is written out, with its data. The data is a
connected covering, and the identity is its only deck
transformation. -/
theorem covering_spec :
    covering = {
      title := "A covering of a wedge of two circles"
      width := 200
      elems := [cover.draw] } ∧
    cover = { sheets := 3, perms := [[1, 2, 0], [0, 2, 1]] } ∧
    cover.IsCovering ∧ cover.connected ∧
    cover.deck = [[0, 1, 2]] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links covering covering_spec
```

:::figure PILeanManual.TopologyGuide.covering (alt := "A graph with three vertices above a wedge of two circles, with an arrow p down. The blue arrows make a triangle. The orange arrows are a loop at the top vertex and two arrows between the other two vertices.")
:::

{name}`PILean.Topology.RoseCover.mem_lifts` states which edges the graph has.
{name}`PILean.Topology.RoseCover.IsCovering`, {name}`PILean.Topology.RoseCover.connected`,
{name}`PILean.Topology.RoseCover.deck` and {name}`PILean.Topology.RoseCover.regular` are decidable.
The lifts of each circle have a color of their own and a bend of their own
({name}`PILean.Topology.RoseCover.bendFactor_ne`). With more than four circles the colors repeat,
with dashed lines. The tip of a lift is at its middle. When the middles of the lifts of a circle are
nearly at one place, the tips are nearer to the start ({name}`PILean.Topology.RoseCover.tipsEarly`).
The circles have the names `a`, `b`, `c` and so on, and the parameter `names` gives others.

{name}`PILean.Topology.drawCircleCover`, {name}`PILean.Topology.drawHelix` and
{name}`PILean.Topology.drawEvenlyCovered` draw the coverings of the circle and an evenly covered
disk. They are illustrations: only the number of sheets or turns is data. The curve of
{name}`PILean.Topology.circleCover` is one closed curve with exact points.

```lean
/-- The coverings of the circle, and an evenly covered disk. -/
@[figure illustration]
def circleCovers : Picture Rat where
  title := "Coverings of the circle, and an evenly covered disk"
  elems :=
    [ drawCircleCover 2,
      drawHelix 3 |>.shift (5, -2),
      drawEvenlyCovered 3 |>.shift (9, -2) ]
```

:::figure PILeanManual.TopologyGuide.circleCovers (alt := "On the left a closed curve that goes two times round, above a circle. In the middle a helix with three turns above a circle. On the right a stack of three disks above a disk with the name U. Each part has an arrow p down.")
:::

# Simplicial Complexes
%%%
tag := "topology-complexes"
%%%

A {name}`PILean.Topology.SimplicialComplex` has a point for each vertex, and a list of facets. A
facet is the increasing list of its vertices. The faces are all nonempty parts of the facets. Thus
the complex contains the faces of its simplices
({name}`PILean.Topology.SimplicialComplex.face_of_face`).

```lean
/-- Two triangles with a common edge, and one more edge. -/
def complex : SimplicialComplex where
  points := [(0, 0), (3, 0), (3 / 2, 5 / 2), (9 / 2, 5 / 2), (6, 0)]
  facets := [[0, 1, 2], [1, 2, 3], [3, 4]]
  names := ["$v_0$", "$v_1$", "$v_2$", "$v_3$", "$v_4$"]

/-- The complex and its barycentric subdivision. -/
@[figure]
def subdivision : Picture Rat where
  title := "A simplicial complex and its barycentric subdivision"
  elems := [complex.barycentric.draw |>.shift (8, 0), complex.draw]

/-- The figure and the complex are written out. The two complexes
have one Euler characteristic, and no two facets overlap. -/
theorem subdivision_spec :
    subdivision = {
      title := "A simplicial complex and its barycentric subdivision"
      elems :=
        [complex.barycentric.draw |>.shift (8, 0), complex.draw] } ∧
    complex = {
      points :=
        [(0, 0), (3, 0), (3 / 2, 5 / 2), (9 / 2, 5 / 2), (6, 0)]
      facets := [[0, 1, 2], [1, 2, 3], [3, 4]]
      names := ["$v_0$", "$v_1$", "$v_2$", "$v_3$", "$v_4$"] } ∧
    complex.fVector = [5, 6, 2] ∧
    complex.barycentric.fVector = [13, 24, 12] ∧
    complex.euler = 1 ∧ complex.barycentric.euler = 1 ∧
    complex.overlaps = [] ∧ complex.barycentric.overlaps = [] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

figure_links subdivision subdivision_spec
```

:::figure PILeanManual.TopologyGuide.subdivision (alt := "On the left two blue triangles with a common edge and an edge on the right, with five named vertices. On the right the same shape, where each triangle is cut into six triangles and the edge into two edges.")
:::

{name}`PILean.Topology.SimplicialComplex.star`, {name}`PILean.Topology.SimplicialComplex.closedStar`
and {name}`PILean.Topology.SimplicialComplex.linkOf` give the star and the link of a simplex. The
theorems {name}`PILean.Topology.SimplicialComplex.mem_star` and
{name}`PILean.Topology.SimplicialComplex.mem_linkOf` state which simplices they have. `draw` can
draw such a list of simplices in a color. With `vertices := false` it draws no dots: the thick
colored edges that meet at a vertex would cover its dot.

```lean
/-- The closed star and the link of a vertex. -/
@[figure]
def starAndLink : Picture Rat where
  title := "The star and the link of the vertex v₁"
  width := 260
  elems :=
    [ complex.draw [(complex.closedStar [1], .accent 0),
        (complex.linkOf [1], .accent 1)] (vertices := false) ]

/-- The figure and the complex are written out, and the link is a
path with two edges. -/
theorem starAndLink_spec :
    starAndLink = {
      title := "The star and the link of the vertex v₁"
      width := 260
      elems :=
        [ complex.draw [(complex.closedStar [1], .accent 0),
            (complex.linkOf [1], .accent 1)]
            (vertices := false) ] } ∧
    complex = {
      points :=
        [(0, 0), (3, 0), (3 / 2, 5 / 2), (9 / 2, 5 / 2), (6, 0)]
      facets := [[0, 1, 2], [1, 2, 3], [3, 4]]
      names := ["$v_0$", "$v_1$", "$v_2$", "$v_3$", "$v_4$"] } ∧
    complex.linkOf [1] = [[0], [2], [3], [0, 2], [2, 3]] := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

figure_links starAndLink starAndLink_spec
```

:::figure PILeanManual.TopologyGuide.starAndLink (alt := "The complex with two triangles and an edge. The two triangles and the edges at the vertex v₁ are blue. The two edges opposite to v₁ are orange. The vertices have names and no dots.")
:::

Each simplex is drawn one time, in the color of the last list that has it
({name}`PILean.Topology.SimplicialComplex.lastOnly_pairwise`). The triangles in no list are gray.
A picture with triangles of two colors has two regions side by side, and the check of what a picture
can hide compares only their boxes. Link such a picture with `figure_links_weak`
({ref "trust"}[Trust and Proofs]).

{name}`PILean.Topology.SimplicialComplex.overlaps` finds two facets that meet in more than a common
face. It does not examine facets with more than three vertices.
{name}`PILean.Topology.SimplicialComplex.problems` lists the errors in the data, for example two
vertices at one point, a triangle whose points are on one line, or a facet that is in the list two
times. If `problems` and `overlaps` are both empty and no facet has more than three vertices, the
picture shows the complex as a subset of the plane. The two lists are computed exactly. This
conclusion from them is not a theorem of the library.

```lean -show
end PILeanManual.TopologyGuide
```
