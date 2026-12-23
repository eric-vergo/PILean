# The picture core: design

This note gives the design of PILean's general picture type as it is built in
`PILean/Picture/`. It has two halves. The exact half is the authored picture, the resolution of
names, the exact marks, the exact geometry, and the statements that are proved of every picture
(sections 1 to 13). The drawing half makes the floating-point canvas from the resolved picture:
places, tips, decorations, patterns, Boolean operations on any outlines, and the SVG, PDF and
PNG writers (section 14). The text of a node is measured and shaped by the text engine of the
options (`DrawOptions.engine`): LeAnTeX by default (`TextEngine.tex`), whose measure is opaque to
the kernel (`docs/design/text.md`).

| Module | Contents |
|---|---|
| `PILean.Picture.Scalar` | `Turn`, `deg`, the class `Scalar` with its instances for `Rat`, `QSqrt d` and `Float`, vectors |
| `PILean.Picture.Lawful` | `LawfulScalar`: the laws of a field for the numbers, and the constructions proved under them |
| `PILean.Picture.Geometry` | constructions on points in any field: feet, meets, reflections, turns, centers, circles |
| `PILean.Picture.Name` | the grammar of names, keys, the table of names (`Trie`) |
| `PILean.Picture.Style` | inks, paints, patterns, shadings, dashes, tips, decorations, node shapes, layers, `StyleDelta` |
| `PILean.Picture.Basic` | `Anchor`, `Coord`, `Seg`, `Path`, `Xform`, `Leaf`, `Scope`, `Elem`, `Picture` |
| `PILean.Picture.Build` | the builders and the modifiers |
| `PILean.Picture.Page` | offsets on the page as linear forms (`Lin`, `Page`) |
| `PILean.Picture.Meet` | exact meeting points of paths, in a stated order |
| `PILean.Picture.Length` | exact lengths and points at a fraction of a length |
| `PILean.Picture.Resolve` | `Measure`, `Pos`, `Loc`, `Mark`, `Problem`, `Picture.plan`, `Picture.resolve` |
| `PILean.Picture.Marks` | `Picture.marks`, the read-backs, `Picture.inexact`, `Picture.find?`, `Picture.modify` |
| `PILean.Picture.Boolean` | the exact outlines of Boolean operations, for disks and convex polygons |
| `PILean.Picture.Faithful` | the statements proved of every picture |
| `PILean.Picture.Curve` | floating: the pieces of an outline, lengths, the part between two lengths, arcs, conics, rounded corners |
| `PILean.Picture.Intersect` | floating: the meeting points of any two outlines |
| `PILean.Picture.Region` | floating: union, intersection, difference and symmetric difference of any two outlines |
| `PILean.Picture.Theme` | `Theme` (colors of the roles, widths, dashes, metrics, named styles), `Theme.measure`, `plainText` |
| `PILean.Picture.Place` | `Approx`, `Layout`, `Layout.place`, `Picture.placed` and its statements; `NodeGeom`; the evaluation of the locations that are left to the renderer |
| `PILean.Picture.Tips` | the outlines of the arrow tips and their places at the ends of a path |
| `PILean.Picture.Decorate` | the outlines of the decorations |
| `PILean.Picture.Pattern` | patterns and shadings |
| `PILean.Picture.Render` | `Picture.drawWith`, `Picture.drawing`, `Drawing`, `Picture.toSvg`, `toPdf`, `toPng` |
| `PILean.Picture.Floating` | `Picture.pathLength`, `Picture.pointAt`: opaque, with their implementations |

`import PILean.Picture` gives all of them. The six sample pictures are in
`PILeanTest/PictureSamples.lean`, each with a theorem that states what it is; their drawings in
the light and in the dark theme are the files `examples/picture-*.svg`, `.pdf` and `.png`, with
five pictures of the range of the drawing (`picture-range-paths`, `picture-range-nodes`,
`picture-range-tips`, `picture-range-decorations`, `picture-range-fills`).

## 1. The three levels

| Level | Type | What it is | Who speaks about it |
|---|---|---|---|
| Authored picture | `Picture K` | A value. It has no function inside, so pictures are compared with `=`, and a theorem can write one out. | A theorem (`fig = value`) |
| Exact marks | `Plan K` from `Picture.plan`; `List (Mark K)` from `Picture.marks pic m` | The picture resolved and flattened: names looked up, styles inherited, scopes composed, node boxes measured. | A theorem, for one measure or for all |
| Drawing | `Placed K` from `Picture.placed`; `Drawing` from `Picture.drawWith` | Fit to the page, colors, glyph outlines, tips, decorations, patterns, writers. Floating point. | Theorems state that the places are the resolved positions (section 14); the rest is tested |

## 2. Numbers, angles and coordinates

### The parameter is the field of numbers

`Picture K` is a picture over the numbers `K`. A world point is a pair `K × K`. World coordinates
have `y` up. `Picture Rat` is an exact picture; `Picture Float` is a floating picture.

```lean
class Scalar (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K where
  ofRat : Rat → K
  isZero : K → Bool
  pos : K → Bool                                  -- greater than zero
  sqrt? : K → Option K := fun _ => none          -- the square roots that the field holds
  unit? : Turn → Option (K × K) := fun _ => none -- the directions that the field holds
  floating : Bool := false
```

`sqrt?` and `unit?` are the capabilities. A construction that needs a root or a direction that
the field does not hold is not refused and not approximated in silence: its location is left to
the renderer, with the reason, and `Picture.inexact` lists it (section 12).

| Field | Square roots | Directions |
|---|---|---|
| `Rat` | of squares of rationals (`ratSqrt?`) | the quarter turns |
| `QSqrt d` (`d` not a square) | those that the field holds, found by the norm and checked by squaring | the quarter turns; the eighth turns for `d = 2`; the twelfth turns for `d = 3` |
| `Float` | every number that is not negative | every turn, by a power series (additions and multiplications only) |
| `RealCyc m` | those that `sqrt?` finds: `r² P` for a rational `r` and a product `P` of different odd primes that divide `m` (with the prime 2 only when 8 divides `m`) | the multiples of the turn `1 / m`, when 4 divides `m` |

`PolygonField n` is the `RealCyc` that holds the vertices of the regular `n`-gon. Another field is a
type with a `Scalar` instance.

No function of the core calls the mathematics library of the platform. The integer square root
(`natSqrt`) is a structural recursion on the bits, so the kernel evaluates it.

A picture over an exact field also needs `DecidableEq K`, for `decide`.

### Angles

An angle is a `Turn`: a rational fraction of a full turn, counterclockwise. `deg d` is the turn of
`d` degrees: `deg 90 = 1 / 4`, `deg 22.5 = 1 / 16`. An angle that is not a rational fraction of a
turn cannot be written in an exact picture. A rotation by a turn that the field does not hold
makes the part floating (reason `turn`).

### Lengths on the page

A length on the page (a line width, a gap between a label and its point, the size of a node from
its text, an arrow tip) is a `Rat` in points, with `y` up. It does not change with the scale of
the picture.

### Coordinates

```lean
inductive Coord (K : Type)
  | pt (p : K × K)                              -- a point of the scope
  | anchor (node : String) (a : Anchor := .center)
  | border (node : String) (toward : Coord K)   -- where the ray from the center leaves the border
  | shift (c : Coord K) (v : K × K)             -- by a vector of the scope (world units)
  | nudge (c : Coord K) (d : Rat × Rat)         -- by points on the page
  | between (a b : Coord K) (t : Rat)           -- the point t of the way
  | corner (a b : Coord K)                      -- abscissa of a, ordinate of b
  | polar (c : Coord K) (r : K) (t : Turn)      -- by a length in a direction
  | foot (p a b : Coord K)                      -- the foot of the perpendicular
  | lineMeet (a b c d : Coord K)                -- where two lines meet
  | meet (p q : String) (k : Nat := 0)          -- intersection k of two named paths
  | along (path : String) (t : Rat)             -- at a fraction of a path's length
```

A point `K × K` and a name coerce to a coordinate, so `segment A B` and `arrow "P" "A"` need no
constructor. A point with a meaning is a Lean `let` with its type: `let A : QPoint := (0, 0)`.

Where a coordinate is expected and the point has no name, the form is `at(x, y)`:
`segment at(0, 0) at(1, 1 / 2)`. It is a notation of the namespace `PILean.Picture` for
`Coord.pt (x, y)`. The numerals are numbers of the field of the picture, so `1 / 2` is one half.
`at` is a reserved word of Lean: no variable and no function can have this name, so the notation
changes the meaning of no other text (a notation `p(x, y)` would break a variable `p` before a
parenthesis). The word for a move in world units is `shift` everywhere (`Coord.shift`,
`Elem.shift`, `Xform.Step.shift`); the word for an offset on the page is `nudge`
(`Coord.nudge`). Five other forms were tried and not taken:

| Form | Result |
|---|---|
| a plain pair `(0, 0)` with the coercion | Lean reads the numerals as natural numbers before it knows the field, and then refuses the pair |
| a coercion from pairs of natural numbers | accepted, but `(1, 1 / 2)` is then the point `(1, 0)`: a wrong picture without an error |
| the anonymous constructor `⟨0, 0⟩` | refused: `Coord` has more than one constructor |
| a function `pt 0 0` | works, and is not shorter than `.pt (0, 0)` |
| the notation `p(x, y)` | works, but `p(` becomes one token where the namespace is open, which breaks a variable or a function with the name `p` before a parenthesis |

A wrong number of arguments in `at( )` is a syntax error at the place, and a value of the type
`Float` in a `Picture Rat` is a type error that names `Float` and `Rat`. A decimal numeral is a
rational number there: `at(1.5, 2)` is the point `(3 / 2, 2)`. Numerals are numbers of every
field of the core: in a `Picture (QSqrt 2)`, `at(0, 0)` and `rightOf "P" 2` are accepted.

Opening `PILean.Picture` brings the types, the builders and the modifiers into scope, and no
general helper: the vectors are in `PILean.Picture.Vec`, the constructions of geometry in
`PILean.Picture.Geo` (`Geo.foot`, `Geo.midpoint`), and the helpers of the implementation in
`PILean.Picture.Impl`. A file that imports Mathlib and opens `PILean.Picture` has no clash with
Mathlib's `Path` and `midpoint` (`with-mathlib/PILeanMathlib/PictureNames.lean` checks it).

## 3. Names and resolution

A reference to an element is a string: `"P"`, `"q0"`, `"w.outline"`.

* A name that an author gives to an element is one **segment**: a string that is not empty, has
  no `.` in it and does not start with `#` (`validSegment`). Another text is the problem
  `badName`, and the element then has no name.
* The **id** of an element is its name under the names of the named scopes around it, joined with
  `.`: `w.outline`. An element without a name has the id `#i` under the id of its scope, where
  `i` is its number in its scope: `#3`, `w.#1`, `#2.#0`. A label number `k` of the element `e`
  has the id `e.#lk`. Thus every mark has an id.
* The id of a named element does not depend on the scopes without a name around it, and not on
  its style (`Elem.idsRev_scope_singleton`, `Elem.idsRev_mapStyle`).
* The bytes of segments without a separator, joined with the separator, are injective
  (`joinBytes_inj`). This is proved for the model `joinBytes`; that `joinId` gives those bytes is
  tested.
* A positional id is not a reference that an author writes: it changes when an element is put
  in front. Give an element a name to refer to it.
* A **reference** is a name, or names of scopes and a name joined with `.`. It stands for the
  element of that name in the innermost named scope around the reference in which the picture
  declares the name, anywhere, else for the element of that name at the top. The scope is chosen
  by what the whole picture declares, not by what comes before the reference; so a reference
  does not change its meaning when another element is added. When the chosen element comes after
  the reference, the reference is the problem `forwardReference`. A positional id (`#3`) in a
  reference is the problem `badName`.

`Picture.plan` is one pass in the order of the picture. It is total.

* A reference must come after the element that it names. The first element of a name keeps the
  name (`Picture.plan_names_mono`).
* Nothing is guessed. A failure is a `Problem`, and the location is left to the renderer with the
  reason `unresolved`.

| Problem | When |
|---|---|
| `unknownName` | a reference to a name that no element has (also the baseline of the picture, `Picture.baseline`) |
| `forwardReference` | a reference to a name that only a later element has |
| `duplicateName` | a second element of one name |
| `badName` | a text that is not a name |
| `misused` | a modifier on an element that it does not apply to (`dot A |>.bend`, a label of a scope, the style of a node on a path, a transformation of an element with a named end that is not an exact position); told once for an element and a modifier |
| `wrongKind` | a reference to an element of a kind that the coordinate cannot use (also a baseline that is not a node or a coordinate, and a box that fits around a scope) |
| `falseMark` | a mark of geometry that the exact coordinates contradict (a right angle that is not right). Without offsets on the page the check is in the coordinates of the picture; with constant offsets in points it is on the page, when the picture fixes the length of its unit there (`unit`, or a view and a width; `pageScale?`). A mark whose check needs a measure, a scale that only the renderer gives, or a location left to the renderer is not checked and has the reason `unchecked` |
| `noMeet` | an intersection number `k` of two paths that have fewer intersections |
| `degenerate` | a construction without a result (parallel lines, a line through one point) |
| `undefined` | a small picture (a pattern tile, a marking), a node shape or a named anchor that the picture does not define (a named anchor also on a node whose place is left to the renderer) |
| `styleCycle` | a named style that refers to itself, in the picture or by a change of a scope (`restyle`) |
| `tooDeep` | a scope nested deeper than `maxDepth` (256); its elements are not resolved |

The problems do not depend on a measure (`Picture.problems`). `Picture.problemTexts` tells each problem with
the kind, the id and the text of its element.

### The table of names

The kernel of Lean compares two strings in about a third of a millisecond, and turns a string
literal into its bytes in about one millisecond and a half. So resolution turns each name into a
key once (the bits of its UTF-8 bytes) and keeps the names in a binary trie. A lookup takes a
time in proportion to the length of the name. The lists of marks and problems are built in
reverse. Resolution is linear in the size of the picture.

The meeting points of a pair of named paths are computed once for the picture: resolution keeps
them by the ids of the two paths (`St.meets`), and a named coordinate, the place of a node, a mark
of geometry and a corner of an image read them (`Coord.meet`). For two polylines of 1,000
segments each and two coordinates at their meets, resolution takes 12 s, which is one
computation of the pair; a computation for each coordinate takes 50 s. A coordinate of a path
computes them each time. Every kept entry is the direct computation for two named paths of the
picture (`Picture.planUpTo_meets`: resolution only adds pairs of a key and `Impl.meetResult` of
the two paths that a lookup gives under the ids of the key). The statements about the place of a
node (`Picture.center?_node`, `Picture.center?_node_anchor`) are in the context that resolution
reads (`Picture.ctxAt`), so they apply to a node placed at an intersection.

## 4. Positions, measures and the plan

A resolved position is a point of the picture and an offset on the page:

```lean
structure Pos (K : Type) where
  world : K × K
  page : Rat × Rat := (0, 0)
```

The anchor of a node is the position of its center, moved on the page by half its box. The two
parts are kept apart, so the position is exact for every scale of the picture.

The box of a node comes from a parameter, the measure:

```lean
structure Measure where
  text : String → Option Rat → Option Rat → TextBox   -- text, size, width of its lines
  innerSep : Rat
  dotRadius : Rat
  exHeight : Option Rat → Rat
```

Resolution does not need the measure. In a plan, an offset on the page is a **linear form** in
the dimensions of the boxes of the nodes (`Lin`, `Page`): a rational constant and rational
multiples of atoms, where the atom `5 k + j` is dimension `j` of the box of node number `k` (half
width, half height, axis, height of the anchor `mid`, half width of the text). The forms are kept
in a normal form, so they are compared as values.

* `Picture.plan pic : Plan K` is the picture resolved for every measure.
* `Picture.resolve pic m : Resolved K` is the plan with every form evaluated and every box
  measured by `m` (`Plan.apply`). `Picture.marks pic m` is its marks.

So a statement for every measure follows from a statement about the plan, which has no variable
and which the kernel decides:

```lean
theorem Picture.center?_of_plan (h : pic.plan.center? id = some (.exact ⟨w, 0⟩)) (m : Measure) :
    (pic.resolve m).center? id = some (.exact { world := w })

theorem pullback_C : ∀ m, (pullback.resolve m).center? "C" = some (.exact { world := (2, -1) }) :=
  Picture.center?_of_plan (by decide +kernel)
```

A position that depends on sizes is stated in the plan too. In the automaton sample, the second
state is 48 points and two half widths to the right of the first:

```lean
automaton.plan.center? "q1" = some (.exact ⟨(0, 0), ⟨⟨48, [(0, 1), (5, 1)]⟩, 0⟩⟩)
```

`Picture.resolve` and `Picture.marks` take the measure as an argument. `Theme.measure` is the
measure of a theme with a text engine: with LeAnTeX (`TextEngine.tex`), the exact boxes of
LeAnTeX, through constants that the kernel cannot unfold (`docs/design/text.md`). So a theorem
about a picture holds for every measure, and no proof depends on how LeAnTeX sets a text.

### Boxes of nodes

`nodeBox m spec` is the bounding box of the outline of a node. The box of a text is its measured
size with the inner separation, not less than the least size. A circle, an ellipse and a diamond
have rational sizes that hold that box: the radius `max + 0.41422 min` of the half sizes for a
circle (`0.41422` is above `√2 - 1`), `1.4143` times the half sizes for an ellipse, and the half
diagonals `w + a h` and `h + w / a` for a diamond of the aspect `a`.

### Anchors

`Anchor` has the center, the eight compass points, `base`, `mid` and their ends on the border,
`text`, a point of the border at a `Turn`, and an anchor that the node's shape names.
`anchorOffset?` gives the offset of an anchor as a linear form where the box gives it exactly: all
of them for a rectangle; the four sides, `base`, `mid` and `text` for a circle and an ellipse; the
corners of a diamond as the middles of its sides; the quarter turns of `angle`; the named anchors
of a `ShapeDef`. Another anchor is left to the renderer with the reason `outline`, which is a
convention of drawing.

A node is upright: the transformation of its scope moves its center and does not turn or scale
its box. There is no option to turn a node with its scope. When the center of a node is left to
the renderer, the mark has the anchor that is placed (`Mark.ShapeOf.node`), so the renderer needs
nothing else to place the node.

## 5. Relative placement

Relative placement is a coordinate built from other coordinates; there is no second mechanism.

* `node "A" "$A$" |>.rightOf "P" 2` puts the center two world units to the right of the center of
  `P` (`leftOf`, `aboveOf`, `belowOf` likewise; the default distance is one unit). Centers placed
  so are on a grid, and their positions do not depend on the size of any label
  (`Picture.center?_rightOf`).
* `|>.beside "q0" .right 48` puts the node beside another, 48 points from border to border,
  whatever the scale.
* `|>.pos c a` puts the anchor `a` of the node at any coordinate `c`.

## 6. Paths

```lean
inductive Seg (C : Type)
  | move (c) | line (c) | hv (c) | vh (c)
  | quad (c1 c) | cubic (c1 c2 c) | conic (c1 c) (w : Rat)
  | bend (c) (by_ : Rat) | outIn (c) (out in_ : Turn) (loose : Rat := 1)
  | arc (center to : C) (ccw : Bool := true) | arcBy (center : C) (sweep : Turn)
  | circle (center through : C) | ellipse (center a b : C)
  | close

inductive Path (C : Type)
  | segs (ss : List (Seg C)) (rule : FillRule := .nonzero)
  | ofName (n : String)               -- the outline of a named path, the border of a named node
  | op (o : BoolOp) (p q : Path C)    -- union, inter, diff, xor
```

`C` is the type of the coordinates: `Coord K` in an authored picture and a location in a mark.
One type serves both levels.

* A circle is given by its center and a point on it, and an arc by its center and the point that
  its end is toward. These are exact data in every field. `arcBy` turns by a `Turn`.
  `Path.disk A 5` is the circle about a coordinate (a point, a node) with a radius in the field.
* `conic` is a rational quadratic curve: it gives arcs of ellipses, parabolas and hyperbolas
  exactly. An arc of a parabola is one `quad`.
* `bend` curves a line by a rational fraction of its chord. `outIn` gives the directions at the
  two ends as turns.
* The fill rule is part of the path (`nonzero`, `evenOdd`).
* The Boolean operations are constructors, with the notation of sets: `a ∪ b`, `a ∩ b`, `a \ b`,
  and `Path.xor`. The mark keeps the operation and its two resolved operands.

A path is built with `Path.start A |>.lineTo B |>.quadTo c B' |>.close`, or with `Path.segment`,
`Path.polyline`, `Path.polygon`, `Path.circle`, `Path.ellipse`, `Path.rect`, `Path.disk`.

## 7. Elements

```lean
inductive Leaf (K : Type)
  | path (name) (path : Path (Coord K)) (style := {}) (labels : List Label := [])
  | node (name) (pos : Coord K) (text : String) (anchor := .center) (style := {})
      (labels : List Label := []) (parts : List (String × StyleDelta) := [])
  | coord (name) (c : Coord K)
  | fit (name) (around : List String) (sep : Rat := 4) (style := {})
  | annot (name) (a : Annot (Coord K)) (style := {})   -- right angle, angle, pullback corner
  | raster (name) (lo hi : Coord K) (image : Pixels)
  | misused (modifier : String) (l : Leaf K)

inductive Elem (K : Type)
  | leaf (l : Leaf K)
  | scope (s : Scope K) (body : List (Elem K))

structure Picture (K : Type) where
  elems : List (Elem K)
  styles : List (String × StyleDelta) := []
  shapes : List (String × ShapeDef) := []
  pics : List (String × PicDef) := []          -- small pictures for patterns and markings
  width : Rat := 360
  unit : Option Rat := none                     -- none: fit to the width
  view : Option ((K × K) × (K × K)) := none
  scaleLengths : Bool := false                  -- lengths in points scale with the view
  baseline : String := ""
  frame : Option StyleDelta := none
  lenses : List (Lens K) := []                  -- second views, in boxes of the page
  pinned : Option (Pinned K) := none            -- marks that keep their place on the page
  title : String := ""
  description : String := ""
```

Every builder (`node`, `dot`, `state`, `coord`, `fit`, `segment`, `polyline`, `polygon`, `circle`,
`ellipse`, `rect`, `disk`, `draw`, `fill`, `edge`, `arrow`, `loop`, `brace`, `grid`, `raster`,
`rightAngle`, `angleMark`, `cornerMark`, `scope`) returns an `Elem K`. Every modifier is a function
on `Elem K`, used with `|>.`. A picture is a structure instance, usually with `where`.

A small picture that is used again is a Lean function that returns an element (`axes`, `petal` in
the samples). A repetition is `List.map`.

A label (`Label`) is a text on a path at a fraction of its length, on its left (the convention of
tikz-cd; `mirror` puts it on the right), or beside a node; with `pin` it stands at a distance with
a line or an arrow to the node, which is how `initial` marks the start state of an automaton.

`parts` of a node are changes of style for named parts of its text. A part has the id of its
node, a `.`, and its name; `Picture.modifyPart` changes the style of one part, and
`Picture.partIds` lists the parts. The names of the parts come
from the typesetter, which is not in these modules.

## 8. Styles, inheritance and themes

A `StyleDelta` is a change of style: every field is an `Option`, and `none` leaves the inherited
value. The fields are the stroke ink, the fill (`Paint`), the fill rule, the line width, the cap,
the join and the miter limit, the dash, the opacities (all, fill, text), the double line and its
ink, the halo, rounded corners, the tips, the lengths cut from the ends, the part drawn (`trim`),
the decoration, the layer, the shadow, and for nodes the outline, the separations, the least size,
and the size, ink, width and alignment of the text.

An element takes the theme's values, then the changes of its scopes from the outside in, then its
own. In one change, the named styles of `use` apply first, in order, then the fields.
`StyleDelta.over` is this merge; it is associative with the empty change as its unit
(`StyleDelta.over_assoc`, `over_empty`, `empty_over`).

Named styles are data: `Picture.styles` defines them for the picture, and a scope can change one
for its own elements (`Scope.styles`, the modifier `restyle`). Resolution puts the picture's
named styles in place. A name that the picture does not define stays in the mark, for the theme
(`thick`, `thin`).

The named styles `every node`, `every path` and `every edge` apply to every node (and fitted
box), every path, and every edge made by `edge`, `arrow` and `loop`, before every other style:
define them in `Picture.styles`, change them in a scope with `restyle`, or leave them to the
theme. `stroked := some false` (`noStroke`) is a region without a line; `strokeOpacity` and
`fillOpacity` are apart.

A color is an `Ink`: a role of the theme (`Role`: `ink`, `faint`, `page`, `accent k`, `series k`,
`named n`), a fixed `rgba`, or a mixture. Roles stay roles in the marks, so one picture serves the
light and the dark theme.

## 9. Scopes, transformations, clips, layers

A `Scope` has a name, a transformation, a clip path (clipped to the inside or to the outside), an
opacity of the scope as a whole, a change of style, its named styles, and an optional declaration
that its elements are an illustration.

### The algebra of the modifiers

Modifiers apply in the order written.

* A modifier that moves, clips, restyles or fades an element that is not a scope puts it in a
  scope, a *wrapper* (`Scope.wrapper`). A modifier of the element itself (`named`, `label`,
  `pin`, `pos`, `rightOf` and the other placements, `beside`, `bend`, `mirror`, `part`, every
  style) that comes afterwards reaches the element inside its wrappers. So the place of a
  modifier of the element among the wrappers does not matter:
  `node "A" "a" |>.shift v |>.named "B"` names the node.
* A transformation after a clip moves the clipped element and the clip region together. A clip
  after a transformation clips the moved element to a region in the coordinates around it:
  `e |>.clip r |>.shift v` and `e |>.shift v |>.clip r` are different pictures.
* On a scope that the author made, a style is inherited by its elements and `named` names the
  scope. `label`, `pin`, `pos`, the placements, `bend`, `mirror` and `part` do not apply to a
  scope: each is the problem `misused`. A style of nodes on a path (`shape`, `innerSep`,
  `outerSep`, `minSize`, `textWidth`) and a style of paths on a node (`tips`, `shorten`, `trim`,
  `decorate`) are `misused` too. No modifier is dropped in silence.
* A transformation of an element that is not a scope (`shift`, `rotate`, `scale`, `scaleXY`,
  `reflect`, `matrix`, `placedAt`) moves the whole element. An end that the element takes from a
  name is the named location under the transformation: `segment "a" "b" |>.shift v` is the
  segment between the two named points, moved by `v`, and `node "X" "x" |>.rightOf "B" |>.shift v`
  is placed from `B` and then moved. The offset on the page of a named location stays.
* A named end that is not an exact position cannot be moved, and the transformation is then
  `misused`: a cut at the border of a node (an arrow between two nodes: the nodes decide it), an
  anchor on a curved outline, a point of a fitted box, a floating location, and every named end
  under a rotation that the field does not hold. The outline of a named element (`Path.ofName`)
  and a box that fits around elements (`fit`) in a transformed element are `misused` too.
* A transformation of a scope that the author made is a transformation of its coordinates. A name
  of an element inside the scope moves with the scope. A name of an element outside it keeps its
  place, so an element that takes a location from such a name would not move with the scope, and
  it is `misused` (`Ctx.ownScope`): `scope [segment "a" "b"] |>.shift v` is refused, and
  `segment "a" "b" |>.shift v` moves the segment. A scope placed by `placedAt` at a named point
  takes that name for its own origin, which is not one of its elements.

An `Xform` is a list of steps: `shift`, `scale`, `rotate (t : Turn) (about)`, `reflect`, `matrix`,
and `origin c`, which puts the origin of the scope at a coordinate. The modifiers `shift`,
`rotate`, `scale`, `scaleXY`, `reflect`, `matrix`, `placedAt`, `clip`, `clipOut` and
`groupOpacity` put an element in a scope, or change the scope that it is.

**An exact location is in the coordinates of the picture.** Resolution composes the steps of the
scopes into one affine map (`Aff`) and applies it. So a reference to an element inside a turned
scope gives the turned position. For a named end of a transformed element, resolution carries
the map of the wrappers to the coordinates of the picture through the map of the scope around
(`Ctx.moved`): the end is the image of the named location. Outside every transformation no
arithmetic is done on a point: a point that is written is the point of the mark. The conventions
are:

* `corner`, `hv` and `vh` use the coordinates of the picture. A rectangle (`Path.rect`) whose two
  corners are points takes its other two corners as points of its scope, so it turns with the
  scope as a polygon through its four corners does; with a corner given by a name, the other
  corners are `corner` coordinates. A `corner` of a location given by a name, alone or as a
  corner of a rectangle, under a map that is not diagonal (that does not keep each axis on
  itself: a turn, a swap of the axes, a shear) or that the field does not hold, is `misused`
  (`Impl.slantedCorner`): the corner in the coordinates of the picture is not the corner of the
  transformed element. Under a slanted map a rectangle through it would collapse; under a quarter
  turn or a swap of the axes the corner is the opposite one, and the rectangle is traced the
  other way. Under a diagonal map (a translation, a scaling along the axes, a reflection in an
  axis) the corner of the images is the image of the corner.
* An `origin` step whose coordinate takes a location from a name places its scope at the named
  location as the name gives it. Inside a wrapper with steps around the scope (`Ctx.moved` is
  not `fixed`), the wrapper would move that location, which the renderer cannot do in its
  frames: the scope is then `misused` (`Scope.originProblems`). Every `origin` step of a scope is
  checked, not only the last one that places it: the problems of each coordinate are reported. The scene core puts the place of
  an object on a path as the last step of the object's own scope, after its pose.
* A scope that turns the plane over (a reflection) turns every construction with a sense the
  other way: a bend, an arc, a sweep, and a circle (`Seg.circle` has its sense), so `along` on a
  circle and the order of meeting points follow the mirror image. An angle mark shows the same angle
  in a mirror image: its two rays change places.
* A map that is not a similarity makes an ellipse of a circle given by two world points. A bend,
  an arc and a circle given otherwise are then left to the renderer (reason `frame`).
* A rotation by a turn that the field does not hold leaves every location of the scope to the
  renderer (reason `turn`). The mark keeps the steps (`Mark.frame`), and a deferred location
  keeps the frame in which its coordinate is written.

A scope with a clip or an opacity is a group: `Plan.groups` has its resolved clip path, and each
mark lists the ids of its groups from the outside in.

A `Layer` is an integer rank with three named values, `background`, `main` and `foreground`. The
layer is a field of the style. `Picture.marks` is in the order of the picture.
`Picture.drawOrder` is the marks by layer, and in the order of the picture inside a layer
(`Picture.drawOrder_perm`, `Picture.drawOrder_sorted`).

## 10. Tips, decorations, patterns

These are choices recorded as data. Their outlines are the renderer's work
(`PILean.Picture.Tips`, `Decorate`, `Pattern`; section 14).

* `Tips` has a list of `Tip`s at the start (`tail`) and at the end (`head`). `TipKind` has the
  tips of TikZ's `arrows.meta`: barbs, the tips of mathematics, the geometric tips, the caps,
  and rays (no tip is taken from a glyph of a font). A `Tip` has its length, width and inset, a scale, and the options hollow,
  fill, ink, line width, round, slant, arc, reversed, half (a harpoon), swapped, separation, and
  how it follows a curve.
* `Decoration` has a kind (zigzag, straight zigzag, saw, snake, coil, bumps, bent, brace, ticks,
  border, waves, expanding waves, crosses, triangles, shapes, markings at fractions of the
  length, text along the path) and the amplitude, the segment length, the aspect, the angle, the
  lengths not decorated at the two ends, the side and the distance from the path.
* `Paint` is `flat`, `pattern` or `shade`. A `Pattern` is lines, a grid, dots, stars, bricks, a
  checkerboard, or a small picture of the picture repeated with its period. A `Shading` is along
  an axis, radial, or the ball.

The random-steps and footprints decorations are not supported. A label of a path stands on the
left of the path, and on its right when the decoration of the path is mirrored (`Elem.label`), so
the label of a brace is at the point of the brace. The label keeps the side `auto` in the
picture, and the renderer decides from the decoration that the path has in the end, so the order
of the modifiers does not matter. A loop of a node (`loop`) goes clockwise, so its label is
outside it.

## 11. Exact geometry

`PILean.Picture.Geometry` (the namespace `PILean.Picture.Geo`) works in any field: `quadPoint`
and `cubicPoint` (the point of a Bézier curve at a parameter), `midpoint`, `between`, `foot`, `perpThrough`,
`parallelThrough`, `lineMeet?`, `reflectPoint`, `reflectLine`, `homothety`, `quarterTurn`,
`rotate?`, `centroid`, `circumcenter`, `orthocenter`, `lineCircle?`, `circleCircle?`,
`tangentPoints?`.

| Operation | Exact when |
|---|---|
| midpoint, point between, foot, perpendicular, parallel, reflection in a point or a line, homothety, centroid, circumcenter, orthocenter | always |
| the point where two lines meet | the lines are not parallel |
| a quarter turn | always |
| a turn by `t` | the field holds the direction of `t` |
| a line with a circle; two circles; tangent points | the discriminant has a square root in the field |
| two named paths (`Coord.meet`) | both are made of straight segments, circles and circular arcs with world points, and each meeting point has its root in the field |
| a path with a Bézier curve, a conic or an ellipse | never: the meet is floating |
| a point at a fraction of a length (`Coord.along`) | on one segment; on straight segments whose lengths the field holds; on one circle or one `arcBy`, when the field holds the direction |

The order of meeting points is fixed:

* a line with a circle: in the direction of the line;
* two circles: first the point on the left of the direction from the first center to the second;
* two paths (`Path.meets?`): in the order of the first path, piece by piece, and on one piece from
  its start to its end (on a circle, from its starting point in its sense); a point found
  twice is given once. `Coord.meet p q k` is element `k` of that list. The order is tested, not
  proved. An arc through a turn or more (`arcBy`) is its whole circle once, and the path goes on
  from the end of the arc.

In the lens sample the circles about `(0, 0)` and `(6, 0)` with the radius 5 meet at `(3, 4)`
first, and `lens.inexact = []`.

A length is kept as a straight part in the field and arcs, each a radius and a turn
(`PathLength`), because the length of an arc has the factor `2π`.

### Boolean operations

`Path.outline?` gives the outline of an operation as an exact path for two disks (all four
operations) and for the intersection of two convex polygons (`Boolean.diskDisk?`,
`Boolean.convexInter`). What is proved is modest: when two circles meet at two points, the arcs
that `diskDisk?` gives end at those points (`Boolean.diskDisk?_inter`, `_union`, `_diff`), and a
vertex of a clipped polygon is a vertex of the polygon or a point where the clipping line meets a
side (`Boolean.mem_clipPairs`). That the outline holds exactly the points of the result is
tested, not proved. A clip polygon without an inside gives the empty intersection. For every
other case the operation stays data in the mark, and the renderer computes the outline of the
result in floating point for any two operands, curved or not (`Region.combine`, section 14).

## 12. What a theorem can pin

A theorem can state:

* the picture value (`fig = { elems := [...] }`);
* the plan and any read-back of it (`center?`, `anchor?`, `pathOf?`, `textOf?`, `mark?`), and by
  `Picture.center?_of_plan` the same for every measure;
* the marks for one measure, and `Picture.MarksExactly` for all: a statement of the marks only,
  which does not see the clips and opacities of scopes, the view, the unit, the width, the frame,
  the named styles or the small pictures; `Picture.SameDrawing` compares the whole plan and those
  fields (two segments clipped to different windows have the same marks and differ there);
* that the picture has no problem and no floating part.

A closed statement is checked with `decide +kernel`. The module `PILeanTest.PictureKernel` holds a
picture of 449 elements with four such statements; the kernel checks each in one to two seconds,
most of which is the conversion of the names to keys.

No theorem speaks about what the drawing shows beyond the places of the exact positions
(section 14).

What a theorem linked to a picture can state about a part that the renderer shapes:

| Part | A theorem can state | The renderer's, in floating point |
|---|---|---|
| A path with tips | the path of the mark with its exact ends, and the `Tips` of its style: which end has which tips, in which order | the outline and the size of a tip, the length cut from the line under it, the turn of a tip on a curve |
| `shorten`, `trim` | the lengths and the fractions, as data of the style | the part of the line that is drawn |
| A decorated path | the path of the mark (the path that is decorated) and the `Decoration` of its style | the outline of the decoration; the number of its periods |
| A mark or a label at a fraction of a path | its place when the picture holds it (`alongWhy` has no reason); else the part is floating, with the reason `length` | its place on a curve by length |
| A pattern, a flat fill | the path of the region and the `Paint` of its style | the lines and the figures of the pattern, the colors of the theme |
| A shading | the path of the region and the `Shading` | everything that the shading shows |
| A Boolean operation | the operation and its two resolved operands; the exact outline for two disks and for two convex polygons (`Path.outline?`) | the outline of every other result |
| An intersection of paths | the exact point (`Coord.meet`, `Path.meets?`) for straight segments, circles and arcs whose roots the field holds | every other meeting point: the part is floating (`meet`, `root`), and the point is found by `Intersect.meets` |
| A raster image | its two corners; the pixels as data | what it shows (the part is floating, `raster`) |
| A node | its center, its box as a function of the measure, its shape and its text | the outline, the glyphs |

None of these parts makes a location exact that resolution left to the renderer, and none hides
a reason: tips, decorations, patterns, shadings and Boolean operations are fields of the style
or constructors of the path of a mark, which a theorem states as they are, and they add no
location to a mark. So `Picture.inexact` has no entry for them. This holds for locations only: a
coordinate that is computed from such a part (an intersection with the outline of a Boolean
operation, a point at a fraction of the length of a curve) is floating by the rules above. It
says nothing about what a reader of the drawing sees.

### What a style can hide or add: input for the trust package

`Picture.inexact` and the statements of section 13 are about locations. A picture with exact
marks can still be drawn so that an exact mark is not seen, or so that a thing is seen that no
mark of the statement has. Each route is data of the picture or of the options of the drawing,
so a rule can read it. `Picture.hidden` (`PILean/Picture/Hiding.lean`) lists each use of such a
feature that its rules find, with its route and its place; the trust package refuses the class
`linked` for a picture whose list the kernel does not compute to be empty (`docs/TRUST.md`, "What
a picture can hide", has the rule and the bounds of each route). The rules judge the effective
value: an ink by its contrast with the page of each theme after every opacity on the way to it, a
mark by the size that its scopes' transformations give it, a location by its place in the view, a
text by its commands. The routes:

1. a clip of a scope (`clip`) that leaves a mark outside;
2. an inverse clip (`clipOut`) that covers a mark;
3. a low opacity, as the product of the opacities of the scopes (`groupOpacity`) and of the
   element (`opacity`, `strokeOpacity`, `fillOpacity`, `textOpacity`);
4. an ink that differs too little from the page: its luma against the page's, times its alpha and
   its opacity, in the light and the dark theme (the role `page`, a near-page or transparent fixed
   color, a mixture that comes near the page, a role that a site's theme names);
5. a line width of zero;
6. a dash pattern that draws almost nothing (a long gap, a phase);
7. a mark on a later place of the order or on a higher layer that covers another mark;
8. `trim` and `shorten` that cut a line to nothing, or draw it past its end (a negative
   `shorten`, a `trim` outside the path);
9. a decoration that draws no line: a text decoration with an empty text, markings without a
   marking, and a decoration that replaces the line by marks;
10. `raise` of a decoration, which moves the line away from its path, and a large amplitude;
11. a shadow, which draws a second copy of an element at another place;
12. a double line, whose middle is the color of the page;
13. a halo, which paints the color of the page over the marks under it;
14. a very large radius of rounded corners, which changes an outline;
15. a view (`Picture.view`) that leaves marks outside the page, and a very small unit
    (`Picture.unit`) that makes the picture a point;
16. a sharp corner of a wide line, whose miter is far from the path;
17. a small picture (`Picture.pics`) as a pattern tile or as a marking (`Marking.pic`), which
    draws elements that are no marks of the picture;
18. a node shape of the picture (`ShapeDef`) with offsets in points, whose outline can be
    anywhere on the page;
19. a tip that is very large or of a scale not above zero (`Tip.length`, `Tip.scale`) or filled
    with an ink near the page, and a reversed tip, which points the other way;
20. the distance of a label (`Label.distance`), either way, and a long pin (`Label.pin`), which
    put a text far from its element;
21. the style of the frame of the picture (`Picture.frame`), which can fill the page over
    nothing or in a color;
22. a transformation of a scope that makes a mark too small to see (a small or zero scaling,
    `scaleXY 1 0`, a matrix of a small determinant);
23. a text command that moves, covers, hides, colors or resizes ink (`\rule`, `\kern`, `\quad`,
    `\raisebox`, `\phantom`, the lap commands, `\color`, `\tiny`, a macro definition), refused
    by a list of the commands that a text may use, and more than eight spaces;
24. a line too wide for the drawing;
25. a text too large, or with a glyph that fills a block;
26. a mark drawn on an earlier fill of too close a color;
27. a change of a scope (`Scope.change`: a morph, a writing, or moved parts of a text), which draws
    other shapes than its elements;

and, where the typesetter decides it, the ink of a text away from its box or its place, or
outside the view, which the build checks for a figure of a trusted standing
(`Drawing.inkProblems`). Behind the list is a render check (`Picture.visibility`): the picture is
drawn in both themes at native and quadruple resolution. The audit repeats the compiled check.
A fixed pixel count can come from a short exposed end. A fraction alone can come from a single
pixel or from antialiasing at a common edge. Require both absolute and relative area and luma
changes (see `docs/TRUST.md`). A point on several curves can change at least half the pixels
but only a third of the isolated luma sum, as in the dark lens drawing. The area threshold is
one half and the luma threshold is 30 percent. Identical strokes a tenth of a point wide
can each supply both through antialiasing. Require each mark to supply more luma change
than the other ink together on at least one fifth of its isolated pixels.
The independent text comparison prevents a visible outline from standing for a covered
label. The page bounds test uses the ink before the view clip, without allocating an image
large enough to include off-page coordinates.

The options of the drawing and the instances are open too: the theme (`DrawOptions.theme`: its
colors, widths, named styles and lengths), the text engine (`DrawOptions.engine`), the measure
of `Picture.drawWith`, and an instance of `Scalar K` or `Approx K` for a field of a user (an
`Approx` instance decides where every exact position of that field is drawn).

### Locations: exact, or left to the renderer with a reason

```lean
inductive LocOf (P K : Type)
  | exact (p : P)
  | deferred (why : Reason) (c : Coord K) (frame : Xform K := {})
```

`Loc K` is a location of a resolved picture and `SLoc K` a location of a plan. A deferred location
keeps the authored coordinate with its names made full ids.

| Reason | Meaning | A convention of drawing |
|---|---|---|
| `border` | an end cut at the border of a node | yes |
| `outline` | an anchor on a curved outline | yes |
| `fit` | a point of a box that fits around other elements | yes |
| `floating` | the numbers of the picture are floating point | no |
| `turn` | a direction that the field does not hold | no |
| `root` | a square root that the field does not hold | no |
| `meet` | an intersection of curves | no |
| `length` | a position by a length that is not in the field | no |
| `mixed` | a construction on positions with offsets on the page | no |
| `frame` | a segment that the transformation does not carry to its kind | no |
| `derived` | computed from a location that only the renderer gives | no |
| `raster` | a raster image | no |
| `declared` | the author declared the part an illustration | no |
| `unresolved` | the picture has a problem here | no |
| `unchecked` | a mark of geometry whose property (a right angle) depends on a measure, on a scale that only the renderer gives, or on a location left to the renderer: it is not checked | no |

**The rule.** A location that only the renderer gives (a cut at the border of a node, an anchor
on a curved outline, a point of a fitted box) is a convention of drawing only when it is itself
the end of a straight or bent edge, the place of a marker or a label put exactly there, or such
a point moved on the page by a number of points (`nudge`; also as a control point of a bent edge
between two such ends, the loop of a node). Every other use computes from it and is floating,
with the reason `derived`: the center of an arc or the point that an arc is toward, a circle or
an ellipse about it or through it, a control point of a quadratic or cubic curve, the corner of
`hvTo` and `vhTo`, an arc that starts at it, a point between two cuts, a foot from it, a box
that fits around it, a scope placed at it. A reason that is not a convention stays through every
construction.

Three cases of the rule, as they are:

* An edge is the drawing of a relation between two nodes, so a line, a bend, a curve by
  directions (`outIn`) and a quadratic or cubic curve whose control points are exact points of the
  picture, between two cuts, are conventions. So is a label or a marking on an edge whose first or
  last location the renderer gives, also on a bent edge or a loop: the renderer puts it on the
  edge that it cuts, and the theorem states which edge and which text. This reads the rule above
  ("a point between two cuts" is `derived`) for edges: these conventions are kept, since otherwise
  nearly every diagram with a labelled edge would be floating. The control points
  of a loop are nudged from its node, the stated exception of the rule.
* A node whose place is such a location keeps the reason of the location: `dot (.border "A" "B")`
  is a convention.
* A node that is placed by an anchor on its own curved outline at an exact point is `derived`:
  the point is exact and only the offset on the page is the renderer's, but a location has no
  form for that.

**Positions along a path.** A label (`pos`) or a marking at a fraction of the length of a path
is exact on one straight segment, at the middle of one bent segment, and where the field holds
the point (`Path.pointAt?`: straight segments whose lengths the field holds, a circle or an arc
at a turn that the field holds). Elsewhere it is floating, with the reason `length`: the label
has the reason (its mark has its own id), and a path with a marking has it (`alongWhy`).

### Floating parts

`Picture.inexact : Picture K → List (String × List Reason)` lists every part that has a reason that
is not a convention. It is a function of the plan, and it has three sources, which together are
every place where resolution can leave the field:

* the marks: the locations of each mark, its own reasons (`Mark.why`: an arc or a curve by
  directions whose end the field does not hold, a curve computed from a point that the renderer
  gives, a label or a marking at a length that the field does not hold, a box that fits around
  a floating element), a transformation that the field does not hold, a raster, a declared
  illustration, floating numbers;
* the groups: the locations and the arcs of each clip path;
* the notes (`Plan.notes`): each named coordinate that is floating (it has no mark), and each
  floating part of a small picture (`Picture.pics`), which is resolved as a picture over the
  rationals; its problems are problems of the picture, with ids under its name and `/`.

`Picture.inexact_sound` states what an empty list means for every measure, for the marks, the
clip paths and the notes. One of its parts is that `Mark.why` is empty. What that means for a
path is proved for each segment: the reasons of a path are those of its segments in order
(`segsWhy_cons`), and an arc or a curve by directions with no reason, about a center that is not
floating itself, starts, turns and ends at points of the field (`segStep_arcBy`, `segStep_arc`,
`segStep_outIn`). For a fitted box, a label and a marking, that resolution puts the reason in
`Mark.why` is by construction and test. A picture with a problem has no standing, whatever this
list is.

The trust package decides the standing of a picture with floating parts: a picture whose list the
kernel does not show to be empty, with a theorem of the class `linked`, has the standing
`linked-floating` (`docs/TRUST.md`, "Pictures").

A picture over a field whose numbers are floating point (`Scalar.floating`) has the entry
`#picture` with the reason `floating`, whatever marks it has: a picture of one named coordinate
over `Float` is floating too. `Picture.inexact_sound` states `Scalar.floating K = false` outside the
statements about the marks.

There is no `Float` inside a `Picture K` over an exact field. A sampled curve is a polyline
through exact points inside a scope declared an illustration (`Elem.illustration`).

## 13. The statements proved of every picture

All are in `PILean.Picture.Faithful`, without `sorry` and with the standard axioms only.

| Statement | Content |
|---|---|
| `Picture.marks_ids` | the ids of the marks are `Picture.ids`, in order, for every measure |
| `Elem.idsRev_mapStyle`, `Elem.idsRev_onElement`, `Where.idOf_named`, `Where.enter_id_of_unnamed`, `Elem.idsRev_scope_singleton` | a change of style, and scopes without a name, do not change an id |
| `joinBytes_inj` (in `Name`) | the joined bytes of segments are injective (a model of the ids; the bridge to `joinId` is tested) |
| `Picture.resolve_problems` | the problems do not depend on the measure |
| `Picture.center?_resolve`, `pathOf?_resolve`, `textOf?_resolve`, `Picture.center?_of_plan` | a read-back for a measure is the read-back of the plan with the measure applied |
| `Picture.inexact_eq_nil_iff`, `Picture.inexact_sound`, `MarkOf.sound`, `GroupOf.sound`, `MarkOf.inexact_map` | what "no floating part" means, for every measure: marks, clip paths, named coordinates, small pictures |
| `segsWhy_cons`, `segStep_arcBy`, `segStep_arc`, `segStep_outIn` | the reasons of a path are those of its segments in order; an arc or a curve by directions with no reason, about a center that is not floating itself, starts, turns and ends at points of the field |
| `Coord.eval_pt`, `Coord.eval_shift`, `Coord.eval_nudge`, `Coord.eval_between`, `Coord.eval_corner`, `Coord.eval_anchor_center`, `Coord.eval_anchor` | the locations of the basic coordinates; the statements for a name (`eval_anchor_center`, `eval_anchor`) hold where the element is not itself transformed (`ctx.moved = .fixed`): a transformed element moves its named ends |
| `Picture.pathOf?_path`, `Picture.textOf?_node`, `Plan.anchor?_node`, `Picture.center?_node_anchor`, `St.addLeaf_node_find?` | read-backs: a named path is its resolved path; the text of a node is its text; an anchor is the center moved by its offset; a node placed by an anchor; a node in any scope |
| `Geo.between_collinear`, `Geo.foot_collinear`, `Geo.foot_perp`, `Geo.reflectPoint_opposite`, `Geo.reflectLine_opposite`, `Geo.lineMeet?_collinear` (in `Lawful`) | for every lawful field: the point between is on the line; the foot is on the line and its segment is perpendicular; a reflection is opposite about its center or its foot; the meeting point of two lines is on both |
| `Picture.plan_names_mono` | an element keeps what its name stands for |
| `Picture.center?_coord_pt`, `Picture.center?_node_pt`, `Picture.center?_node` | an element placed at a point is there, for every measure; a node is at the location of its coordinate in the context that resolution reads (`Picture.ctxAt`), also at an intersection of two named paths |
| `Picture.center?_moved`, `center?_rightOf`, `center?_leftOf`, `center?_aboveOf`, `center?_belowOf` | a node placed from a node by a vector is at that node's center moved by the vector, whatever its style and labels (outside every scope; `pos` with an anchor is `Picture.center?_node_anchor`; a node in a scope is `St.addLeaf_node_find?`) |
| `Coord.eval_meet` | outside named scopes and where the element is not itself transformed (`ctx.moved = .fixed`), intersection `k` is element `k` of `Path.meets?` (its order is tested) |
| `Picture.planUpTo_meets`, `Picture.ctxAt_meets`, `Elem.resolveInto_meetsFrom`, `St.cacheMeets_meetsFrom` | every kept meeting point is `Impl.meetResult` of two named paths of the picture, under the ids that a lookup gives them (`MeetsFrom`); that one id names one element is tested, not proved (it needs that the joined ids are injective on strings, which is tested) |
| `Picture.modify_id`, `Picture.find?_modify` | the laws of `modify` and `find?` |
| `Picture.drawOrder_perm`, `Picture.drawOrder_sorted`, `Picture.drawOrder_stable` | the drawing order is a sort of the marks by layer that keeps the order of the picture inside a layer |
| `StyleDelta.over_assoc`, `Path.map_map`, `Xform.comp_assoc`, `Lin.eval_add`, `Trie.find?_insert_self`, `Trie.find?_insert_of_ne` | the algebra under them |

Not provided: a statement that the ids are
distinct when there is no problem (tested on random pictures; a proof needs that `joinId` on
strings is injective, which is tested and not proved); `marks_congr`; the stability of ids under
`modify` for a whole picture (proved for one element and under a change of style); a statement
for `beside` by name (it is `pos` with a nudged anchor, which `Picture.center?_node_anchor`,
`Coord.eval_nudge` and `Coord.eval_anchor` cover) and a read-back by id for a node inside a scope
(`St.addLeaf_node_find?` states it for the names of the resolution); laws for `QSqrt d` (that a
number that is not zero has an inverse needs that `√d` is irrational, which this library does
not prove); and that the outline of the intersection of two disks holds exactly the points of
both disks (the arcs are stated by their ends; a statement about the points inside needs an
order on the field, which `LawfulScalar` does not have).

## 14. The drawing

`Picture.drawWith pic m opts` draws a picture by a measure; `Picture.drawing pic opts` uses the
measure of the theme with the text engine of the options (`Theme.measure`). The result is a
`Drawing`: a shape of the vector canvas (`Canvas.Shape`), the size of the canvas, the layout,
what was drawn for each mark (`Drawing.items`), the errors, and the warnings of the text engine
for the texts of the picture (`Drawing.warnings`). `Picture.toSvg`, `Picture.toPdf`
and `Picture.toPng` give the files, or the errors of the drawing: a drawing with an error
(a problem of the picture, a style that is not defined, a location without a point, a place that
is not a finite number, a text that the text engine cannot set) gives no file, so a picture is never written with a part left out.

The three files are written from the same nodes. They show the same drawing where every paint is
opaque. Where a paint is not opaque (an opacity of a style or of a scope, a shadow), the PNG
image mixes the colors in linear light, and a viewer of the SVG file or of the PDF file mixes
them in sRGB: those places differ in color between the image and the two files. A fill that is
not solid (`Paint.flat`, the modifiers `tint` and `fill`) is an opaque mixture of its ink with
the color of the page, as `blue!20` in TikZ, so it is the same in the three.

### Second views and marks fixed to the page

`Picture.lenses` lists second views (`Lens`): a region of the world drawn again in a box of the page,
on the color of the page, clipped to the box, with its border. The marks are drawn a second time at
the scale of the region: with `marks := some k`, the default being 1, every length in points (line
widths, dots, tips, dashes, texts) is `k` times its length in the main view, and with `none` it is
magnified as the region is. `opacity` is that of the whole box. The plan has each mark once, and
`Picture.hidden` has the route `lens`.

`Picture.pinned` lists ids whose marks keep their place and size on the page: they are drawn as in
the picture with the view `Pinned.view`, over everything else, and not in a second view.

A box can fit around a named path (`fit`): the renderer takes the box of its outline as it is drawn,
so the box of a turned circle is that of the circle; the location is left to the renderer
(`outline`).

### Places: the agreement with the resolution

A `Layout` is the length of a world unit in points. `Layout.place` is the only way from an exact
position to the page:

`place p = unit · p.world + p.page` (points, `y` up).

`Picture.placed pic m L` is `Picture.resolve pic m` with every exact position mapped by
`Layout.place` and nothing else changed. The drawing reads only this value. These statements are
proved (`PILean.Picture.Place`):

| Statement | Content |
|---|---|
| `Picture.placed_marks` | the marks of the placed picture are the marks of the resolved picture, in order, each with its exact positions mapped by `Layout.place` |
| `Picture.placed_locs`, `Picture.placed_exact` | the locations of a placed mark are those of the resolved mark; an exact location `p` is `.exact (Layout.place p)`, and a location left to the renderer is unchanged |
| `Picture.placed_frame` | a placed mark keeps its frame, its id, its style and its groups: placement applies the transformation of the scopes to nothing |
| `Picture.placed_center?`, `Picture.placed_pathOf?` | a center and a named path, read back from the placed picture, are the resolved ones at their places |

That the written file has an outline through those places is tested: for every sample and
every picture of the range, each exact end of a straight segment of a path whose style does not
cut its line is a point of an outline of the shape that the writers write, at the place of the
resolved position (`PILeanTest.PictureRender`: `agreesWritten`; `agrees` compares the outline
that the drawing records for each mark, bit for bit, and `written` reads the SVG text). An
element in a turned and moved scope is drawn where it is resolved and nowhere else.

The places are where the drawing starts. The style of an element then changes what is drawn of
it: rounded corners, `shorten`, `trim`, the cut of a line under a tip, a decoration, a double
line and a shadow all draw a line that is not the path of the mark. The mark keeps its path.

A number of the field becomes a floating-point number by `Approx`. For a rational it is
`Exact.toFloat`, which computes the quotient in whole numbers when a part has more than 53 bits,
so a numerator and a denominator of any size give the right number. A place that is not a
finite number is an error of the drawing.

A location that is left to the renderer is evaluated in floating point by `OnPage.coord`, with the
rules of `Coord.run`: a world point goes through the map of its frame (`OnPage.frame`), and a name
gives its place as it is placed. In a frame, the `origin` step of a scope is its last step
(`fullSteps`), so the steps after it are those of the scopes around. The evaluation follows
names and the steps of a frame to a depth that the drawing sets from the longest frame of the
picture (`OnPage.depth`); a location that needs more has no point, which is an error of the
drawing. Nothing is drawn at a wrong place. A curved segment that the
transformation of its scope does not carry to its kind (`Reason.frame`) is built in the
coordinates of its frame and carried to the page as cubic curves.

### The page

Lengths are points, with `y` up; the canvas has `4 / 3` pixels to a point (`pxPerPt`), so a PDF
page has the lengths of the picture in points.

* A picture with a `unit` has that unit. A picture with a `view` and no unit shows the view at
  its `width`. Another picture is fitted: the unit is the one at which the drawing, with its
  labels and line widths, is as wide as `width` (`Impl.fitUnit`; the width is nearly linear in the
  unit, so two drawings and two corrections find it). A picture without a width in the world (an
  automaton placed by `beside`) has the unit of the theme.
* `scaleLengths` draws at the unit and scales the whole drawing to `width`.
* The page is the view, or the box of the drawing with the margin of the theme. The box has the
  sharp corners of the lines (a corner sharper than the miter limit is cut).
* An image of more than 64,000,000 pixels is an error, and so are a page of more than
  1,000,000 pixels in a direction and a drawing whose groups are nested deeper than the writers
  read (60).
  `Drawing.baseline` is the height of the baseline of the picture on the canvas.
* A PNG image has `DrawOptions.pngScale` pixels to a pixel of the canvas (2 by default).

### What is drawn

* **Paths.** Every segment kind (`Impl.segCmds`): arcs and circles as cubic curves without a call of
  the mathematics library of the platform (quarter turns, and the rest of an arc from square
  roots), conics by subdivision, bends and curves by directions. The fill rule of the path, or of
  the style, is carried by the canvas and written by the three writers (`fill-rule`, `f*`).
* **Styles.** The values of the theme, then the style of the mark, with the named styles of the
  theme put in place (`Theme.expand`): ink, width, cap, join, miter limit, dash and phase,
  opacities, double line, halo, rounded corners, shadow, tips, `shorten`, `trim`, decoration,
  fill, text size and ink. A name that neither the picture nor the theme defines is an error of
  the drawing, and so is a style of the theme that sets a field of the box of a node
  (`Theme.boxErrors`).
* **Nodes.** The outlines of `plain`, `rect`, `rounded`, `circle`, `ellipse`, `diamond`, `dot`,
  `point` and of a shape that the picture defines; the box is the box that the plan computed. A
  path that is attached to a node ends on its outline, made larger by its outer separation (half
  a line width by default). Only `edge`, `arrow` and `loop` attach a path to a node: a plain
  `segment "n" p` goes to the center of the node, as a line between two points (TikZ cuts
  `(n) -- (p)` at the border; write `edge "n" p` for that). A bent edge leaves its node where
  its curve does: the cut is toward the control point of the curve, not toward the other node. An anchor on a curved outline is the point of the outline in its
  direction. A node whose center is left to the renderer is placed by the anchor of its mark.
* **Labels, pins, fitted boxes, marks of geometry.** A label of a path is at its fraction of the
  length of the path as it is drawn; `sloped` sets it along the path.
* **Groups and layers.** Marks are drawn by layer and in the order of the picture inside a
  layer. A scope with a clip or an opacity is a group of the canvas; a clip inside a clip is the
  part of both in the three writers; an inverse clip is the region of a large box without the
  clip path.
* **Raster images** are drawn as cells of the vector canvas, one rectangle for each run of one
  color, so the SVG file stays inert (no `image` element); an image of more than 65,536 pixels
  is an error of the drawing.
* **Tips** (`Tips.shape`, `Tips.place`): every kind of `TipKind`, with length, width, inset,
  scale, hollow, fill, ink, line width, round, slant, reversed, half and swapped, and several
  tips at one end. The tip end is the end of the path as it is drawn (after `shorten` and
  `trim`), and the line stops inside the tip; a hollow tip is the line of its outline with round
  corners, moved back so that the line ends there, and a tee barb is a bar behind the end. On a
  curve a tip is on the chord of its length (`flex`) or on the tangent (`quick`). `Tip.arc` is
  not used, and `bend` is drawn as `flex`.
* **Decorations** (`Decorate.decorate`): all kinds of `DecorationKind`; a text along a path is
  set at the start of the path in its direction, not letter by letter.
* **Patterns and shadings** (`Pattern.draw`, `Shading.paint`): lines, grid, dots, stars, bricks,
  checkerboard, and a small picture of the picture repeated with its period; axis, radial and
  ball shadings as gradients of the canvas.
* **Boolean operations.** The exact outline where `Path.outline?` gives one (computed in
  floating point from the placed operands, so the arcs stay arcs), and `Region.combine` in every
  other case: the outlines are made polygons within a tolerance, their sides are cut where they
  meet, and the parts that have the result on one side are joined. The work grows with the
  square of the number of sides (more than ten seconds near 15,000 sides or 40,000 crossings in
  a measurement), so operands of more than 8,000 sides together (`Region.maxSides`) are an
  error of the drawing.

* **Parts of a text.** The changes of style of the parts (`parts`: the ink and the opacity) are
  drawn on the pieces of the typesetter (`TextEngine.pieces?`); a part that the text does not have
  is an error of the drawing. A text without changes is drawn as one outline. An engine without
  pieces, such as the built-in lettering, draws the text in one ink.
* **Changes.** A scope with a `change` is drawn as the shapes between two drawings, as a drawing
  that is partly written, or with its parts moved (`PILean.Morph`). It is declared an illustration.

Not drawn: a node that turns or scales with its scope (a node is upright). A width at which a text is broken into lines
(`textWidth`) is drawn by a typesetter; the lettering sets one line.

### Text

A text is measured by the measure (`Measure.text`) and shaped by the text engine as outlines; the
drawing has no `text` element. LeAnTeX (`TextEngine.tex`, the default) sets it as LaTeX, with
exact boxes; a text that it cannot set is an error of the drawing, and its warnings are the
warnings of the drawing. For a text engine whose strings are plain text (the built-in lettering,
`DrawOptions.engine := .lettering`), a text of simple LaTeX is read as plain text (`plainText`).
A measure can give a negative or zero width (LeAnTeX sets `a\hspace{-2em}b` at its natural
width, which is negative): `nodeBox` and the drawing take a negative width as zero, and the
canvas anchors such a text as a text without width. `docs/design/text.md` has the rules.

### Lengths for animations

`Picture.pathLength` and `Picture.pointAt` are opaque; compiled code runs their implementations,
which read the drawing in the light theme. `StyleDelta.trim` draws the part of a path between
two fractions of its length, with its tips at the ends of the part.

### Determinism

A test reads the sources of the ten modules of the drawing (`Curve`, `Intersect`, `Region`,
`Theme`, `Place`, `Tips`, `Decorate`, `Pattern`, `Render`, `Floating`) for calls of the
mathematics library of the platform (sine, cosine, tangent, their inverses, exponential,
logarithm, power), and finds none (`PictureRender.sourceChecks`). That is all that is checked.
The ten modules call other modules of PILean that do use such functions: the built-in lettering
draws the arcs of its glyphs with sines and cosines (`Text/LetteringGlyphs`, `addArc`), the
rasterizer draws round joins and caps with them (`Raster/Stroke`), the color module uses powers
(`Color`), and the SVG writer formats a number with a power of ten (`Svg.fmtNum`). So the places
and the outlines of a drawing do not depend on the mathematics library, and the glyphs of a
text, the pixels of an image and the last digit of a written number can. The same picture gives
the same bytes on one machine; that is tested.

## 15. TikZ concepts and their PILean forms

| TikZ | PILean |
|---|---|
| `\begin{tikzpicture}` | a value `def fig : Picture Rat where elems := [...]` |
| `\coordinate (A) at (1,2);` | `let A : QPoint := (1, 2)`; `coord "A" c` when other elements refer to it |
| `(1,2)` inline | `at(1, 2)` |
| `(A)`, `(A.north)` | `"A"`, `anchor "A" .north` |
| `($(A)!1/3!(B)$)`, `(A -| B)`, `++(1,0)`, `+(2pt,0)` | `.between A B (1/3)`, `.corner A B`, `.shift c v`, `.nudge c d` |
| `(30:2)`, `($(A)!(P)!(B)$)` | `.polar c 2 (deg 30)`, `.foot P A B` |
| `\draw (A) -- (B) -- cycle;` | `polygon [A, B, C]`, or `draw (Path.start A |>.lineTo B |>.close)` |
| `\fill`, `\filldraw` | `fill p`; `draw p |>.tint` |
| `.. controls (c) and (d) ..` | `.cubicTo c d B`, `.quadTo c B` |
| `circle`, `arc`, `ellipse`, `parabola` | `circle O A`, `Path.disk O r`, `.arcTo O B`, `.arcBy O t`, `ellipse O A B`, one `quad` |
| `-|`, `|-` | `.hvTo`, `.vhTo` |
| `to[bend left]`, `to[out=30,in=150]`, `loop above` | `|>.bend`, `.outInTo`, `loop "q"` |
| `\node (A) at (p) {$A$};` | `node "A" "$A$" |>.pos p` |
| `right=2 of A`, `below=of A` | `|>.rightOf "A" 2`, `|>.belowOf "A"`; `|>.beside "A" .right 12` between borders |
| `label=above:$x$`, `pin` | `|>.label "$x$" .above`, `|>.pin "$x$"` |
| `node[midway, above] {$f$}` on a path | `|>.label "$f$"` (`pos`, `side`, `sloped`) |
| `fit=(a)(b)` | `fit "box" ["a", "b"]` |
| node shapes, `\pgfdeclareshape` | `NodeShape`; `ShapeDef` in `Picture.shapes` |
| `[->]`, `arrows.meta` | `arrow a b`, `Tips`, `Tip`; `|>.tips { head := [{ kind := .stealth }] }` |
| `[dashed, thick, red]` | `|>.dashed |>.thick |>.accent 1`, or `|>.style { ... }` |
| `mystyle/.style={...}`, `/.append style` | `Picture.styles`, `|>.use "mystyle"`; `|>.restyle` in a scope |
| `\begin{scope}[shift, rotate, scale]` | `scope [...] |>.shift v |>.rotate (deg 90) |>.scale k` |
| `\clip`, inverse clip | `|>.clip p`, `|>.clipOut p` |
| `even odd rule` | `Path.evenOdd`, `|>.evenOdd` |
| clipping twice for an intersection | `fill (a ∩ b)`; also `a ∪ b`, `a \ b`, `a.xor b` |
| `on background layer` | `|>.onLayer .background` |
| `decorate, decoration=brace` | `brace A B |>.mirror`; `|>.decorate { kind := .snake }` |
| `pattern=north east lines` | `|>.hatch (deg 45) 6`; `|>.pattern (.dots)` |
| `name path`, `name intersections` | `|>.named "a"`, `.meet "a" "b"` |
| `\foreach`, `\pic`, `let` | `List.map`, a function that returns an `Elem`, `let` |
| tikz-cd `\arrow[r, "f"]`, `swap`, `\lrcorner` | `arrow "A" "B" |>.label "$f$"`, `|>.mirror`, `cornerMark "P" "C"` |
| tkz-euclide right-angle mark | `rightAngle C F B`, a problem when the angle is not right |
| `automata`: `state`, `initial`, `accepting` | `state`, `|>.initial`, `|>.accepting` |
| colors `red!30!blue` | `Ink.mix`; roles of the theme |
| `\includegraphics` in a node | `raster` (always an illustration) |
| `opacity`, `double`, `rounded corners`, `shorten >` | `|>.opacity`, `|>.double`, `|>.rounded`, `|>.shorten` |
| compiling to PDF, `standalone` | `pic.toSvg`, `pic.toPdf`, `pic.toPng`, with `{ theme := .dark }` for the dark theme |

## 16. The surface, and the alternatives that were not taken

**Chosen: one element type, names for references.**

```lean
[ state "q0" "$q_0$" |>.initial,
  state "q1" "$q_1$" |>.accepting |>.beside "q0" .right 48,
  arrow "q0" "q1" |>.bend |>.label "$a$" ]
```

With one element type, the expected type `Elem Rat` fixes `K` first and each argument is
elaborated against it. An unknown name and a modifier on the wrong kind are reported problems.

**Not taken: typed handles.** Each kind of element would have its own structure, which coerces to
an element and to a reference. Lean does not elaborate a list of them without a type on every
element, each node is written three times, and a reference by value cannot be right: a node
inside a turned scope has its position from the scope, so the reference must be to the element in
the picture, which is what a name is.

**Not taken: coordinates through a class with a default instance.** It lets a plain pair
elaborate, but the dot forms (`.pt`, `.between`) then have no expected type, and an error is a
failed instance search.

## 17. Names that Lean takes

`at` is a reserved word of Lean, so the constructor of a point is `pt` and the modifier is `pos`;
the notation of a point uses the word, as `at(x, y)`, because no name can clash with it. The names `below`, `rec`, `casesOn`, `brecOn` and `noConfusion` are taken
by definitions that Lean makes for every inductive type, so the placement modifiers are
`rightOf`, `leftOf`, `aboveOf`, `belowOf`.
