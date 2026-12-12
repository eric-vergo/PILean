# The picture core: design

This note gives the design of PILean's general picture type. Its declarations are checked by
Lean: `PILean/Picture/Sketch.lean` holds the signatures, `PILean/Picture/Samples.lean` holds six
sample pictures, and `PILeanTest/PictureSketch.lean` checks both in `lake test`. The library root
does not import these modules, and no figure is drawn through them. Package C1 writes the picture
core from this design: it keeps the types and replaces the function bodies.

In the sketch, the types are written in full. The functions are the simplest total definitions:
`Picture.resolve` checks names, inherits styles, and computes the locations that need only
arithmetic (absolute points, moves, shifts, points between, corners, and the anchors that a
node's box gives). It leaves every other location to the renderer. The renderer and the default
measure are `opaque`.

## 1. The three levels

| Level | Type | What it is | Who speaks about it |
|---|---|---|---|
| Authored picture | `Picture K` | A value. It has no function inside, so pictures are compared with `=` and a theorem can write one out. | A theorem (`fig = value`) |
| Exact marks | `List (Mark K)` from `Picture.marks` | The picture resolved and flattened: names looked up, styles inherited, scopes composed, node boxes measured. | A theorem, for one measure or for all |
| Drawing | `Canvas.Shape` from `Picture.render` | Floating point: fit to the page, colors, glyph outlines, tips, decorations, patterns, writers. | Tests only |

The plan calls the third level the "rendered scene". This note calls it the drawing, because
"scene" is the word of the animation model.

## 2. Numbers and coordinates

### The parameter is the field of numbers

`Picture K` is a picture over the numbers `K`. A world point is a pair `K × K`, written
`(3, 1 / 2)`. World coordinates have `y` up. `Picture Rat` is an exact picture; `Picture Float` is
a floating picture.

One class states what `K` must give:

```lean
class Scalar (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K where
  ofRat : Rat → K
  isZero : K → Bool
  sqrt? : K → Option K := fun _ => none          -- the square roots that the field holds
  unit? : Turn → Option (K × K) := fun _ => none -- the directions that the field holds
  floating : Bool := false
```

`sqrt?` and `unit?` are the capabilities. A construction that needs a root or a direction that
the field does not hold is not refused and not approximated in silence: its location is left to
the renderer, with the reason, and `Picture.inexact` lists it (section 12). The instances are
`Scalar Rat` (roots of squares of rationals, quarter turns) and `Scalar Float` (`floating`).
Package C1 adds `Scalar (QSqrt d)`, which needs a division in `QSqrt`; then eighth turns are
exact over `QSqrt 2` and twelfth turns over `QSqrt 3`.

A picture over an exact field also needs `DecidableEq K` (for `decide`) and, to be drawn,
`Exact.RealValue K` (the existing conversion to `Float` through rational balls).

An angle is a `Turn`: a rational fraction of a full turn, counterclockwise. No angle in a picture
is a floating number.

A length on the page (a line width, a gap between a label and its point, the size of a node from
its text, an arrow tip) is a `Rat` in points, with `y` up. It does not change with the scale of
the picture.

### Coordinates

```lean
inductive Coord (K : Type)
  | pt (p : K × K)                           -- a world point
  | anchor (node : Name) (a : Anchor := .center)
  | border (node : Name) (toward : Coord K)  -- where the ray from the center leaves the border
  | move (c : Coord K) (v : K × K)           -- by a world vector
  | shift (c : Coord K) (d : Rat × Rat)      -- by points on the page
  | between (a b : Coord K) (t : Rat)        -- calc's partway point
  | corner (a b : Coord K)                   -- abscissa of a, ordinate of b
  | meet (p q : Name) (k : Nat := 0)         -- intersection k of two named paths
  | along (path : Name) (t : Rat)            -- at a fraction of a path's length
```

A point `K × K` and a name coerce to a coordinate, so `segment A B` and `arrow `P `A` need no
constructor. A plain point is a Lean `let`. Only the elements that other elements refer to have
names: nodes, named coordinates, paths that are intersected, and parts that an animation or a
theorem addresses.

A literal pair in the place of a coordinate needs its constructor: `.pt (0, 0)`. Lean elaborates
`(0, 0)` before it knows the field, and takes the numerals as natural numbers. A point bound with
`let A : QPoint := (0, 0)` needs nothing.

## 3. Names and resolution

A name is a `Lean.Name` (`` `q₀ ``, `` `frame ``). `Init` gives its decidable equality. An
element inside a scope with a name has the name of the scope in front of its own
(`` `w.outline ``). An element without a name has an id all the same: its number in its scope.
Thus every mark has an id.

`Picture.resolve (pic) (m : Measure) : Resolved K` is one pass in the order of the picture. It is
total.

* A reference must come after the element that it names. A name is looked up in the scope of the
  reference first, then in the scopes around it, the innermost first.
* A reference to a name that no earlier element has is a `Problem.unknownName`. Nothing is
  guessed: the location stays as written and is marked as left to the renderer, and the problem
  is in `Picture.problems`.
* Two elements of one name are a `Problem.duplicateName`.
* A modifier applied to an element that it does not apply to (`dot A |>.bend`) is a
  `Problem.misused`: the modifier wraps the element in `Leaf.misused`, and `resolve` reports it.
* A mark of geometry that states a property that the exact coordinates do not have (a
  right-angle mark where the dot product is not zero) is a `Problem.falseMark`.

A picture with a problem is not drawn under `@[figure]`: package T1 makes each problem an error
of the build, with the id of the element.

## 4. Anchors and read-backs

`Anchor` has the center, the eight compass points, the base of the text, a point of the border
at a `Turn`, and an anchor that the node's shape names.

A resolved position is a world point and an offset on the page:

```lean
structure Pos (K : Type) where
  world : K × K
  page : Rat × Rat := (0, 0)
```

The anchor of a node is the world position of its center, moved on the page by half its measured
box. It is exact for every scale of the picture, because the two parts are kept apart.

The read-backs are functions of the resolved picture: `Resolved.center?`, `Resolved.anchor?`,
`Resolved.pathOf?`, `Resolved.textOf?`, `Resolved.mark?`. For example, in the pullback sample:

```lean
theorem pullback_center :
    ∀ m, (pullback.resolve m).center? `C = some (.exact { world := (2, -1) })
```

## 5. Relative placement

Relative placement is a coordinate built from other coordinates; there is no second mechanism.

* `node `A "$A$" |>.rightOf `P 2` puts the center two world units to the right of the center of
  `P` (`leftOf`, `aboveOf`, `belowOf` likewise; the default distance is one unit). Centers placed
  so are on a grid, and their positions do not depend on the size of any label.
* `|>.beside `q₀ .right 48` puts the node beside another, 48 points from border to border,
  whatever the scale.
* `|>.pos c a` puts the anchor `a` of the node at any coordinate `c`.

## 6. Paths

```lean
inductive Seg (C : Type)
  | move (c) | line (c) | hv (c) | vh (c)
  | quad (c1 c) | cubic (c1 c2 c) | conic (c1 c) (w : Rat)
  | bend (c) (by_ : Rat)
  | arc (center to : C) (ccw : Bool := true) | arcBy (center : C) (sweep : Turn)
  | circle (center through : C) | ellipse (center a b : C)
  | close

inductive Path (C : Type)
  | segs (ss : List (Seg C)) (rule : FillRule := .nonzero)
  | ofName (n : Name)                 -- the outline of a named path, the border of a named node
  | op (o : BoolOp) (p q : Path C)    -- union, inter, diff, xor
```

`C` is the type of the coordinates: `Coord K` in an authored picture and `Loc K` in a mark. One
type serves both levels.

* A circle is given by its center and a point on it, and an arc by its center and the point that
  its end is toward. These are exact data in every field. `arcBy` turns by a `Turn` and is exact
  when the field holds the turn. `Path.disk A 5` is the circle about a world point with a radius
  in the field.
* `conic` is a rational quadratic curve: it gives arcs of ellipses, parabolas and hyperbolas
  exactly. An arc of a parabola is one `quad`.
* `bend` curves a line by a rational fraction of its chord. Its control point is arithmetic in
  the field, so a bent edge between exact points is exact. No angle in degrees is involved.
* The fill rule is part of the path (`nonzero`, `evenOdd`).
* The Boolean operations are constructors, with the notation of sets: `a ∪ b`, `a ∩ b`, `a \ b`.
  The mark keeps the operation and its two resolved operands. The outline of the result is the
  renderer's work (C1's `Picture/Boolean.lean`).

A path is built with `Path.start A |>.lineTo B |>.quadTo c B' |>.close`, or with `Path.segment`,
`Path.polyline`, `Path.polygon`, `Path.circle`, `Path.rect`, `Path.disk`.

## 7. Elements

```lean
inductive Leaf (K : Type)
  | path (name) (path : Path (Coord K)) (style := {}) (labels : List PathLabel := [])
  | node (name) (pos : Coord K) (text : String) (anchor := .center) (style := {})
      (labels : List NodeLabel := [])
  | coord (name) (c : Coord K)
  | fit (name) (around : List Name) (sep : Rat := 4) (style := {})
  | annot (name) (a : Annot (Coord K)) (style := {})   -- right angle, angle, pullback corner
  | raster (name) (lo hi : Coord K) (image : Pixels)
  | misused (modifier : String) (l : Leaf K)

inductive Elem (K : Type)
  | leaf (l : Leaf K)
  | scope (s : Scope K) (body : List (Elem K))

structure Picture (K : Type) where
  elems : List (Elem K)
  styles : List (Name × StyleDelta) := []
  shapes : List (Name × ShapeDef) := []
  width : Rat := 360
  unit : Option Rat := none            -- none: fit to the width
  view : Option ((K × K) × (K × K)) := none
  baseline : Name := .anonymous
  title : String := ""
  description : String := ""
```

Every builder (`node`, `dot`, `state`, `coord`, `fit`, `segment`, `polygon`, `circle`, `rect`,
`draw`, `fill`, `edge`, `arrow`, `loop`, `brace`, `rightAngle`, `angleMark`, `cornerMark`,
`scope`) returns an `Elem K`. Every modifier is a function on `Elem K`, used with `|>.`. A
picture is a structure instance, usually with `where`.

A small picture that is used again is a Lean function that returns an element (`axes`, `petal` in
the samples). A repetition is `List.map`.

## 8. Styles, inheritance and themes

A `StyleDelta` is a change of style: every field is an `Option`, and `none` leaves the inherited
value. The fields are the stroke ink, the fill (`Paint`), the line width, the dash, the opacity,
the double line, the halo (a line of the page's color under the line, for a crossing), rounded
corners, the tips, the lengths cut from the ends, the part drawn (`trim`), the decoration, the
layer, and for nodes the outline, the separations, the least size, and the size, ink and width
of the text.

An element takes the theme's values, then the changes of its scopes from the outside in, then its
own. In one change, the named styles of `use` apply first, in order, then the fields.
`StyleDelta.over` is this merge.

Named styles are data: `Picture.styles` defines them for the picture, and a scope can change one
for its own elements (`Scope.styles`, the modifier `restyle`). `resolve` puts the picture's named
styles in place. A name that the picture does not define stays in the mark, for the theme.

A color is an `Ink`: a role of the theme (`ink`, `faint`, `page`, `accent k`, `series k`,
`role n`), a fixed `rgba`, or a mixture. Roles stay roles in the marks. The drawing resolves
them, so one picture serves the light and the dark theme, and an animation can change a role's
color.

A `Theme` (package S1) gives the palettes, the named styles (`thick`, …), the metrics and the
text style (LeAnTeX, or the single-stroke lettering).

## 9. Scopes, transformations, clips, layers

A `Scope` has a name, a transformation, a clip path, a change of style, its named styles, and an
optional declaration that its elements are an illustration.

An `Xform` is a list of steps: `shift`, `scale`, `rotate (t : Turn) (about)`, `reflect`,
`matrix`. A rotation is by a `Turn`; it is exact when the field holds the turn. A mark keeps the
composed steps of its scopes, so the animation layer has the exact transformation of every scope.
The modifiers `shift`, `rotate`, `scale`, `reflect` and `clip` put an element in a scope, or
change the scope that it is.

A `Layer` is an integer rank with three named values, `background`, `main` and `foreground`. The
layer is a field of the style, so a scope gives it to its elements and one element can leave it.
`Picture.drawOrder` is the marks by layer, and in the order of the picture inside a layer.

## 10. Tips, decorations, patterns

These are choices recorded as data. Their outlines are the renderer's work.

* `Tips` has a list of `Tip`s at the start (`tail`) and at the end (`head`). A `Tip` has a kind
  (`stealth`, `latex`, `to`, `bar`, `hook`, `harpoon`, `circle`, `diamond`, `bracket`), a scale,
  and the flags `hollow` and `reversed`. Its size follows the line width.
* `Decoration`: `brace`, `zigzag`, `snake`, `coil`, `ticks`, `tipsAt` (tips at fractions of the
  length). The double line and the halo are fields of the style.
* `Paint`: `flat`, `hatch`, `crosshatch`, `dots`, `shade`. The renderer draws a pattern as
  clipped lines and dots, so SVG, PDF and PNG agree and the SVG stays inert.

## 11. Text nodes and the measure

The text of a node is a `String` that LeAnTeX reads as LaTeX (or the lettering reads as plain
text, by the theme). The box of a node comes from a parameter:

```lean
structure Measure where
  text : String → Option Rat → TextBox   -- width, height, depth in points
  innerSep : Rat
  dotRadius : Rat
```

`Measure.default` is the measure of the default theme with LeAnTeX's boxes. It is `opaque`: no
proof can unfold it. A theorem about a position that depends on a label is therefore a statement
for every measure (`∀ m`), and it holds whatever the fonts are.

A node shape is `plain`, `rect`, `rounded`, `circle`, `ellipse`, `dot`, or a shape that the
picture defines. A defined shape is data, not a function: its outline and its named anchors are
given in `BoxPt`s (fractions of the half width and half height of the box, plus offsets in
points).

A node and a path carry labels (`label`): a `PathLabel` stands at a fraction of the path's length,
on its left (the convention of tikz-cd; `mirror` puts it on the right). A `NodeLabel` can have a
line or an arrow to the node (`pin`), which is how `initial` marks the start state of an
automaton.

## 12. What a theorem can pin

A theorem can state:

* the picture value (`fig = { elems := [...] }`), which is the form that the standing `linked`
  needs. A proof is `rfl` or `decide +kernel`;
* the marks, for one measure or for all, and any read-back of them;
* that the picture has no problem and no floating part.

Arithmetic of rationals needs the kernel's reduction: `decide +kernel` for a closed statement and
`with_unfolding_all rfl` for a statement under `∀ m`. The checks in
`PILeanTest/PictureSketch.lean` use both.

No theorem speaks about the drawing: the conversion to floating point, the fit to the page, the
colors of a theme, glyphs, the point where a line is cut at a node's border, the outline of a
tip, a decoration, a pattern or a Boolean result, the rasterizer and the writers.

### Locations: exact, or left to the renderer with a reason

```lean
inductive Loc (K : Type)
  | exact (p : Pos K)
  | deferred (why : Reason) (c : Coord K)

inductive Reason
  | border | outline                     -- conventions of drawing
  | floating | turn | meet | length | raster | declared (why : String)
```

A location that the picture core cannot give as an exact position stays as the authored
coordinate, with its names checked and the reason. Two reasons are conventions of drawing that
every picture has (`Reason.conventional`): an end cut at a node's border, and an anchor that
depends on a curved outline. The other reasons make the part floating.

### Floating parts and the fifth standing

`Picture.inexact : Picture K → List (Name × List Reason)` lists each mark that has a reason that
is not a convention: floating numbers (every mark of a `Picture Float`), a rotation by a turn that
the field does not hold, an intersection that is not computed exactly, a position by the length of
a curve, a raster, and a scope that the author declared an illustration (`Elem.illustration`; a
sampled curve, a tiling drawn to a depth). It does not depend on the measure.

This list feeds the standings (package T1):

| `inexact` | Meaning | Standing |
|---|---|---|
| empty | Every mark is exact | as today: `linked`, `partial`, `conditional` or `illustration`, by the theorem |
| some marks | Exact and floating parts are mixed | the fifth standing; the page lists the floating parts by id and reason |
| every mark | Nothing is exact | `illustration` |

There is no `Float` inside a `Picture K` over an exact field. A sampled curve is a polyline
through exact points (every finite `Float` is a rational) inside a scope declared an
illustration: the data are exact, and the declaration says that no theorem speaks about what the
curve shows.

In the sketch, every `meet` is left to the renderer, so the lens sample lists three floating
parts. The picture core computes the intersections of lines and circles in the field (the lens's
point `X` is `(3, 4)`), and leaves the others.

## 13. The generic statements

Proved in the sketch:

* `Coord.eval_pt`: `(Coord.pt p).eval r scope = .exact { world := p }`, for every resolved picture
  and scope.
* `Picture.exactly_iff`, where `Picture.Exactly pic ms := ∀ m, pic.marks m = ms m`.
* For the samples (`PILeanTest.PictureSketch`): `pullback_center`, `triangle_ids`,
  `triangle_exact`, `triangle_circumcenter`.

For package C1 to prove (`PILean/Picture/Faithful.lean`):

1. `marks_ids (pic) (m) : (pic.marks m).map (·.id) = pic.ids`. The ids are a function of the
   picture alone. The sketch builds both sides from `Leaf.ids`, and the checks compare them on
   every sample.
2. `problems_measure (pic) (m m') : pic.problems m = pic.problems m'`.
3. `ids_nodup : pic.problems m = [] → pic.ids.Nodup`.
4. Read-back `simp` lemmas: `center?` and `anchor?` of a node placed with `pos`, `rightOf`,
   `beside`; `pathOf?` of a named path; `textOf?` of a node; `Coord.eval` of `move`, `shift`,
   `between` and `corner` on exact operands.
5. `anchor?_eq`: an anchor is the center moved on the page by `NodeBox.offset?`.
6. `marks_congr`: a picture that uses no anchor but centers and no `beside` has the same marks,
   node boxes excepted, for every measure.
7. `drawOrder_perm` and `drawOrder_sorted`: the drawing order is a stable sort of the marks by
   layer.
8. `inexact_eq_nil_iff : pic.inexact = [] ↔ ∀ m, ∀ mk ∈ pic.marks m, mk.inexact = []`.
9. `StyleDelta.over_assoc`, `StyleDelta.over_empty`, `Path.map_map`, `Xform.comp_assoc`.
10. `ids_replace`: replacing a leaf by a leaf of the same name keeps the ids.

## 14. How the existing kinds draw through the core

Each kind keeps its authored type and gets one hinge function to `Picture`.

| Kind | Hinge | Unchanged | Restated over the hinge |
|---|---|---|---|
| Plane (R1) | `Plane.Figure.toPicture : Picture Float`, `Plane.Item.toElems` | `Exact.PlanePoint`, `RealValue` and their laws; `PlanePoint.toPoint_ratPair` and its neighbors; `Plane.Exact.point_eq`, `segment_eq`, `pointNearDisk_eq`; the predicates `IsPoint`, `IsDisk`, `IsSegment`, `IsRegion` (they state the `Item`) | Those that state `drawGeom`, `drawItem` or `Figure.draw`: `Figure.draw_eq`, `drawGeom_point`, `drawGeom_segment`, `drawItem_point`, `drawItem_shape`, `Env.marker_centred`, `point_draw`, `point_draw_default`, `segment_draw`, `points_draw`, `figure_points_draw`, `DrawsExactPoints`, `IsPoint.draw` |
| Diagram (R2) | `Diagram.toPicture : Picture Rat`, `Diagram.Mark.toElem` | `Diagram.Mark`, `Part`, every read-back, and every kind's `Faithful`, `draw_faithful` and `builder_faithful` (they state `Diagram.marks`) | `toPlane_items` becomes `toPicture_elems` |
| Graph (R3) | `Graph.Layout.toPicture : Picture Float` | `Graph/Proofs.lean` (layering); in `Graph/Spec.lean` the theorems that state the graph or its layout (`ofRelation_*`, `routeOne_ends`, `fit_ends`, `layout_edge_endpoints`, `layout_edges_of_valid`, `ofRelation_layout_edges`, `ofNames_layout_edges`) | `Layout.draw_edges` and `draw_eq`, which state the canvas shape |
| Plot (R4) | `Plot.Figure.toPicture : Picture Float`; a panel is a scope whose transformation is the scale of its axes | `Plot/Proofs.lean`; `ofExact_points`, `ofExact_xs`, `ofExact_ys`, `ofSamples_points` and the `runs_*` lemmas of `Plot/Exact.lean` | `drawSeries_*`, `ofSamples_draw`, `ofExact_draw`, `scatterOfSamples_draw` |

A diagram becomes a `Picture Rat`, so its marks are exact marks of the core and a kind can be
moved to richer core marks later (R5) without a change to its `Faithful`. The layout checks and
the automatic label placement of `Plane/Check.lean` become services of the core.

The trust path: `instance [Scalar K] [Exact.RealValue K] : ToOutputs (Picture K)` in
`PILean/Trust/Figure.lean`. `rendererProblem?` accepts an instance only when each of its constants
is of a trusted module. A picture over a field with an instance from a user's module is therefore
refused, which is wanted. `rendererProblem?` reads the constants of the instance term only, not
the code that they call, so T1 adds the clause for LeAnTeX with its origin checks.

## 15. What the core needs from LeAnTeX

* **Measured boxes.** The width, height and depth of a label in exact units, as a pure function,
  for `Measure.text`. The fonts are built in, so the function reads no file.
* **Parts.** The glyphs and groups of a typeset label with stable ids, boxes and outlines. A part
  of the node `n` has the id `n.part`, so an animation addresses a part of a formula as it
  addresses an element.
* **Outlines** of the glyphs for the drawing, and a paragraph box of a given width
  (`StyleDelta.textWidth`).

## 16. What the animation layer needs from the core

| Need | In the core |
|---|---|
| Stable names with lookup and replace | Ids from names; `Resolved.mark?`; `Picture.modify`, `Picture.replace`. An element that an animation addresses has a name, because the number of an unnamed element changes when an element is put in front of it. |
| Flattened ordered drawables with identity | `Picture.drawOrder : List (Mark K)` |
| Exact scope transformations | `Mark.xform` |
| Stroke trim, path length, point at a length | `StyleDelta.trim`; `Picture.pathLength`, `Picture.pointAt` |
| Colors as late-resolved roles | `Ink` in `Mark.style` |
| Anchors, bounds, root view transformation | `Resolved.anchor?`; `Picture.boundsOf`; `Picture.viewTransform` |

## 17. TikZ concepts and their PILean forms

| TikZ | PILean |
|---|---|
| `\begin{tikzpicture}` | a value `def fig : Picture Rat where elems := [...]` |
| `\coordinate (A) at (1,2);` | `let A : QPoint := (1, 2)`; `coord `A c` when other elements refer to it |
| `(A)`, `(A.north)` | `` `A ``, `anchor `A .north` |
| `($(A)!1/3!(B)$)`, `(A -| B)`, `++(1,0)`, `+(2pt,0)` | `.between A B (1/3)`, `.corner A B`, `.move c v`, `.shift c d` |
| `\draw (A) -- (B) -- cycle;` | `polygon [A, B, C]`, or `draw (Path.start A |>.lineTo B |>.close)` |
| `\fill`, `\filldraw` | `fill p`; `draw p |>.tint` |
| `.. controls (c) and (d) ..` | `.cubicTo c d B`, `.quadTo c B` |
| `circle`, `arc`, `ellipse`, `parabola` | `circle O A`, `Path.disk O r`, `.arcTo O B`, `Seg.ellipse`, one `quad` |
| `-|`, `|-` | `Seg.hv`, `Seg.vh` |
| `to[bend left]`, `loop above` | `|>.bend`, `loop `q` |
| `\node (A) at (p) {$A$};` | `node `A "$A$" |>.pos p` |
| `right=2 of A`, `below=of A` | `|>.rightOf `A 2`, `|>.belowOf `A`; `|>.beside `A .right 12` between borders |
| `label=above:$x$`, `pin` | `|>.label "$x$" .above`; `NodeLabel.pin` |
| `node[midway, above] {$f$}` on a path | `|>.label "$f$"` (`pos`, `side`) |
| `fit=(a)(b)` | `fit `box [`a, `b]` |
| node shapes, `\pgfdeclareshape` | `NodeShape`; `ShapeDef` in `Picture.shapes` |
| `[->]`, `arrows.meta` | `arrow a b`, `Tips`, `Tip` |
| `[dashed, thick, red]` | `|>.dashed |>.thick |>.accent 1`, or `|>.style { ... }` |
| `mystyle/.style={...}`, `/.append style` | `Picture.styles`, `|>.use `mystyle`; `|>.restyle` in a scope |
| `\begin{scope}[shift, rotate, scale]` | `scope [...] |>.shift v |>.rotate (1/4) |>.scale k` |
| `\clip` | `|>.clip p` |
| `even odd rule` | `Path.evenOdd` |
| clipping twice for an intersection | `fill (a ∩ b)`; also `a ∪ b`, `a \ b` |
| `on background layer` | `|>.onLayer .background` |
| `decorate, decoration=brace` | `brace A B |>.mirror`; `StyleDelta.decoration` |
| `pattern=north east lines` | `|>.hatch (1/8) 6` |
| `name path`, `name intersections` | `|>.named `a`, `.meet `a `b` |
| `\foreach`, `\pic`, `let` | `List.map`, a function that returns an `Elem`, `let` |
| tikz-cd `\arrow[r, "f"]`, `swap`, `\lrcorner` | `arrow `A `B |>.label "$f$"`, `|>.mirror`, `cornerMark `P `C` |
| tkz-euclide right-angle mark | `rightAngle C F B`, refused when the angle is not right |
| `automata`: `state`, `initial`, `accepting` | `state`, `|>.initial`, `|>.accepting` |
| colors `red!30!blue` | `Ink.mix`; roles of the theme |
| `\includegraphics` in a node | `Leaf.raster` (always an illustration) |
| `opacity`, `double`, `rounded corners`, `shorten >` | fields of `StyleDelta` |

## 18. The surface, and the alternative that was not taken

Three forms were tried in scratch files before this one was chosen.

**Chosen: one element type, names for references.**

```lean
[ state `q₀ "$q_0$" |>.initial,
  state `q₁ "$q_1$" |>.accepting |>.beside `q₀ .right 48,
  arrow `q₀ `q₁ |>.bend |>.label "$a$" ]
```

**Not taken: typed handles.** Each kind of element has its own structure (`Node K`, `Edge K`),
which coerces to an element and, for a node, to a reference.

```lean
let q₀ : Node Rat := state `q₀ "$q_0$" |>.initial
let q₁ : Node Rat := state `q₁ "$q_1$" |>.accepting |>.beside q₀ .right 48
[q₀, q₁, arrow q₀ q₁ |>.bend |>.label "$a$"]
```

Lean checks the references here, and a modifier cannot be applied to the wrong kind. It was not
taken for three reasons. First, Lean does not elaborate it: `arrow q₀ q₁ |>.bend` has the type
`Edge ?K`, and the coercion to `Elem Rat` is tried before `?K` is known, so the list is refused
even when each handle has its type written. A type on every element would be needed. Second,
each node is written three times (its `let`, its name, its place in the list). Third, a
reference by value cannot be right: a node inside a rotated scope has its position from the
scope, so the reference must be to the element in the picture, which is what a name is.

With one element type, the expected type `Elem Rat` fixes `K` first and each argument is
elaborated against it. What the handles gave is kept in another way: an unknown name and a
modifier on the wrong kind are reported problems, and `let P := node `P "$P$"` followed by `P` in
the list still works for an author who wants it.

**Not taken: coordinates through a class with a default instance.** A class `ToCoord α K` with a
default instance for `K × K` lets `segment (0, 0) (1, 1 / 2)` elaborate. It was tried and it
works for pairs, but the dot form (`.pt`, `.between`) then has no expected type, every builder
takes two more implicit arguments, and an error is a failed instance search. Plain coercions were
kept; a literal pair is written `.pt (0, 0)`.

## 19. Where this design departs from the study

1. **The parameter is the field `K`, not a point type `P`.** A picture needs coordinates: "the
   abscissa of `a` and the ordinate of `b`", "one unit up", a perpendicular, a matrix. A point
   type that gives these is `K × K` for its real numbers `K`. The existing point types that are
   not pairs do not serve: `Zeta5` has integer coefficients (no midpoint), compares by `BEq` on a
   normal form (no `DecidableEq`), and has no quarter turn; `Enclosed` holds functions;
   `Int × Int` has no division. With `K`, a picture reads `Picture Rat`, a transformation is an
   ordinary matrix, and one class replaces `AffinePlane` and `FieldPlane`.
2. **No floating number inside an exact picture.** The study had a floating transformation of a
   scope. Here a rotation is a `Turn`, and a sampled curve is exact points in a declared
   illustration.
3. **A resolved location is exact or deferred with a reason**, where the study had `Pos` alone.
   A border cut and an intersection of curves have no exact `Pos`; the mark says so.
4. **Arcs and bends are given by points and rational fractions, not by angles**, so they are
   exact.
5. **`Seg` and `Path` take the type of coordinates as their parameter**, so the marks use the
   authored types. Boolean operations are constructors of `Path` with `∪`, `∩`, `\`.
6. **`Elem` is a leaf or a scope.** Lean 4.36 does not derive `DecidableEq` for a nested
   inductive type; with two constructors the instance is short and written by hand.
7. **A mark keeps the merged change of style, not a full style.** The theme's values and the
   theme's named styles are put in at the drawing, as colors are.
8. **A layer is a field of the style**, an integer rank with three names.
9. **`at` is a reserved word of Lean**; the constructor is `pt` and the modifier is `pos`. The
   name `Elem.below` is taken by a definition that Lean makes for every inductive type; the
   placement modifiers are `rightOf`, `leftOf`, `aboveOf`, `belowOf`.
10. **A node shape of the user is data** (`ShapeDef`), because a picture has no function inside.

## 20. Open questions for the owner

Each has a recommendation.

1. **The parameter: the field `K`, or a point type `P` as in the plan's defaults?**
   Recommended: `K`. The cost: an exact picture with fifth turns needs a real field that holds
   the cosine and the sine of a fifth turn, which is a new type in package F1 (medium). TDCSG is
   not affected, because its figures stay plane figures.
2. **References by name (`` `P ``), or typed handles?** Recommended: names, as in section 18.
3. **Does an end cut at a node's border make a part floating?** Recommended: no. The mark states
   the node and the direction exactly; the cut is a convention of drawing. Otherwise every
   commutative diagram would take the fifth standing.
4. **Who decides that a picture has floating parts?** Recommended: the checker evaluates
   `fig.inexact = []` with the kernel, without native code; when the kernel cannot finish within
   the checker's limits, the figure takes the fifth standing. The page shows the list.
5. **The name `Path`.** The floating `PILean.Path` of the canvas has the same short name.
   Recommended: the core's type is `PILean.Picture.Path`, and C1 renames the canvas's type
   `Outline`.
6. **Placement words.** `rightOf`, `leftOf`, `aboveOf`, `belowOf` count world units between
   centers; `beside` counts points between borders. Recommended: keep both, default one unit.
7. **The side of a label on a path** is the left of the path's direction, and `mirror` changes
   it. Recommended: keep (it is the convention of tikz-cd).
8. **A bend is a rational fraction of the chord**, default one fifth. Recommended: keep; a bend
   by an angle would be exact only for the turns of the field.
9. **Layers** (question 13 of the checklist). Recommended: an integer rank with the three names
   `background`, `main`, `foreground`.
10. **Boolean results** (question 18 of the checklist). Recommended: the mark states the
    operation and its operands for every path. The outline of the result is drawing. A theorem
    about the outline for disks and for polygons with exact vertices can come later.
11. **Small items of question 20 of the checklist.** Rounded corners, the dash phase, the double
    line, the inverse clip (an even-odd clip path), the baseline, user shapes and the text width
    are fields or values of this design. The miter limit and the drop shadow
    have no field in the sketch yet. Recommended: C1 adds the two fields.
12. **Theme style names.** `|>.thick` names a style of the theme, and the core does not know the
    theme. Recommended: an unknown theme style is reported when the picture is drawn with a
    theme, and `@[figure]` checks against the default theme.
13. **The sketch in the tree.** `PILean/Picture/Sketch.lean` and `Samples.lean` are under
    `PILean/`, so the repository's rule puts them among the audit's sources
    (`PILean.Trust.AuditSources`), and the audit's identity covers them. Recommended: C1 replaces
    `Sketch.lean` by the core's modules and moves the samples to the test tree as the core's
    first tests.
14. **Literal pairs.** `.pt (0, 0)` is needed where a coordinate is expected (section 2).
    Recommended: accept; points with a meaning are bound with `let` in any case.

## 21. What package C1 will find hard

1. **Exact intersections and their order.** Line with line is arithmetic; line with circle and
   circle with circle need `sqrt?`; "intersection `k` in the order of the first path" needs an
   order on the field. Curves are floating, and their order must be the same on every platform.
2. **Boolean operations on curved paths**: robust, and with the same bytes everywhere, with
   arithmetic and `sqrt` only.
3. **The nested type.** `DecidableEq`, each recursive function and each proof by induction goes
   through `Elem` and `List (Elem K)` together; `marks_ids` is the first such proof.
4. **Speed in the kernel.** `decide +kernel` and `with_unfolding_all rfl` evaluate `resolve` in
   the kernel. The sketch appends to lists and looks names up in lists, which is quadratic; the
   core needs structures that the kernel reduces fast, and `simp` lemmas for statements under
   `∀ m`, so that proofs do not depend on unfolding everything.
5. **The default measure.** It must be opaque to proofs and compiled for drawing, with LeAnTeX's
   fonts behind it.
6. **No `libm`.** `Scalar.unit?` for `Float` at every turn, and every angle of a tip or a
   decoration, with arithmetic and `sqrt` only. PILean's library calls `cos` and `sin` in more
   than twenty places today.
7. **The fit to the width** when parts have sizes on the page: the scale depends on boxes whose
   positions depend on the scale.
8. **Border cuts and anchors** for curved and user shapes, and automatic label placement on the
   new model.
9. **Patterns and fill rules** in three writers with the same result, and an SVG that stays
   inert.
10. **Names made by Lean.** `below`, `rec`, `casesOn`, `brecOn` and `noConfusion` cannot be names
    of modifiers of an inductive type.
