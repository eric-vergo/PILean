/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Plane Figures" =>
%%%
tag := "plane"
%%%

```lean -show
namespace PILeanManual.PlaneGuide
```

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Plane
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

In this chapter, the objects of a picture come first, and then the picture that draws them. Several
pictures use the same names, such as `p`. Thus the objects of each picture are in a namespace, and
the line `open … in` opens it for one declaration.

# Elements in World Coordinates
%%%
tag := "plane-model"
%%%

{api}`PILean.Plane` draws figures of plane geometry. You give the items in *world coordinates*,
as in mathematics: `x` to the right, `y` up, and angles in radians counterclockwise.

A {name}`PILean.Plane.Figure` puts the items into a page of a given width, with one scale for
the two axes. Thus circles stay round, and angles stay true. The figure draws the items on the
vector canvas, so its SVG and its PNG are one picture. Strokes, markers, arrowheads, label sizes
and offsets are in pixels at all scales.

The builders make items:

* {name}`PILean.Plane.point` and {name}`PILean.Plane.segment`
* {name}`PILean.Plane.line` and {name}`PILean.Plane.ray`, clipped to the frame
* {name}`PILean.Plane.arrow` and {name}`PILean.Plane.circle`
* {name}`PILean.Plane.disk`, a tinted fill with its boundary
* {name}`PILean.Plane.arc`, {name}`PILean.Plane.sector`, {name}`PILean.Plane.polygon`,
  {name}`PILean.Plane.regularPolygon` and {name}`PILean.Plane.polyline`
* {name}`PILean.Plane.angleMark`, an arc with an arrowhead. A decreasing angle marks a clockwise
  turn.
* {name}`PILean.Plane.label`, attached to a point with a placement and an offset. Thus the label
  moves with its point.

Each modifier changes one property: a color role ({name}`PILean.Plane.Item.accent`,
{name}`PILean.Plane.Item.faint`), a width, a dash pattern, a tint, an arrowhead, a size, or
metadata.

```lean
namespace UnitCircle

/-- The angle, in radians. -/
def t : Float := deg 50

/-- The center of the circle. -/
def o : Point := ⟨0, 0⟩

/-- The point of the circle at the angle `t`. -/
def p : Point := ⟨Float.cos t, Float.sin t⟩

/-- The point of the axis below `p`. -/
def f : Point := ⟨p.x, 0⟩

end UnitCircle

open UnitCircle in
/-- An angle of 50° at the center of the unit circle, with the point that
it gives, its cosine and its sine. -/
@[figure]
def unitCircle : Plane.Figure where
  width := 480
  items :=
    #[line ⟨-1, 0⟩ ⟨1, 0⟩ |>.faint, line ⟨0, -1⟩ ⟨0, 1⟩ |>.faint,
      circle o 1 |>.named "the unit circle",
      segment o p, angleMark o 0 t (some 40),
      segment o f |>.accent 0 |>.width 4,
      segment f p |>.accent 1 |>.width 4,
      point p |>.incident .on "the unit circle",
      label "$P$" p .right (some 10),
      labelBeside "$\\cos t$" f o |>.accent 0,
      labelBeside "$\\sin t$" p f |>.accent 1]
```

:::figure PILeanManual.PlaneGuide.unitCircle (alt := "The unit circle with gray axes. A line goes from the center up and right to the point P on the circle, and a curved arrow marks its angle. A thick blue piece of the horizontal axis has the label cos t, and a thick orange line from the axis up to P has the label sin t.")
:::

# Frames and Fitting
%%%
tag := "plane-frame"
%%%

A {name}`PILean.Plane.Frame` maps a world point to the page.
{name}`PILean.Plane.Frame.toScreen` is `(ox + s x, oy - s y)`.

The frame of the figure ({name}`PILean.Plane.Figure.frame`) has the largest scale at which all
items are inside the padding. Each item has *reaches*. A reach is a world point with the pixel
extent of what is drawn there. That is a marker, half a stroke, or the box of a label.
{name}`PILean.Plane.Frame.fit` finds that scale and centers the drawing. It also makes the page
as tall as necessary. If you set a world box (`view`), the frame fits that box instead.

```lean (name := frameEx)
#eval unitCircle.frame.scale
#eval unitCircle.pixelSize
#eval (unitCircle.frame.toScreen ⟨0, 0⟩).x
```

```leanResult frameEx
```

# Colors, Twins and Metadata
%%%
tag := "plane-style"
%%%

Colors are roles of the {name}`PILean.PlaneStyle` of the style ({name}`PILean.Style.plane`):
the ink, three accents, a faint color for constructions, and the opacity of tinted fills. The
light values and the dark values meet the WCAG contrast requirements on their backgrounds. Thus
the same figure in {name}`PILean.Style.dark` is its dark twin. A page with a dark theme shows
that twin.

SVG writes the metadata of an item ({name}`PILean.Plane.Item.named`,
{name}`PILean.Plane.Item.describedBy`, {name}`PILean.Plane.Item.withClass`,
{name}`PILean.Plane.Item.withId`, {name}`PILean.Plane.Item.declRef`) as `title` and `desc`
children and as `class`, `id` and `data-lean-decl` attributes ({name}`PILean.Canvas.Shape.tagged`).
Images do not include the metadata.

```lean (name := metaEx)
#eval (Plane.Figure.toSvg
  { items := #[point ⟨0, 0⟩ |>.named "the origin"] }).length > 0
#eval Svg.isInert unitCircle.toSvg
```

```leanResult metaEx
```

# Regions, Fills, Markers and Ticks
%%%
tag := "plane-regions"
%%%

The intersection, the union and the difference of two closed disks are regions bounded by arcs
of their circles ({name}`PILean.Plane.lens`, {name}`PILean.Plane.diskUnion`,
{name}`PILean.Plane.diskDifference`). PILean draws them with exact circular arcs, not with
sampled polygons.

The tint and the outline of a shape have separate styles: {name}`PILean.Plane.Item.fillTone`,
{name}`PILean.Plane.Item.fillOpacity`, {name}`PILean.Plane.Item.noOutline`,
{name}`PILean.Plane.Item.noFill`. The marker of a point can be a dot, a ring, a square, a diamond
or a cross ({name}`PILean.Plane.Item.marker`). It is on a halo of the background
({name}`PILean.Plane.Item.halo`). A tick ({name}`PILean.Plane.tickOn`) crosses a line at a point.
Its length is in pixels, and it is calculated when the figure is fitted.

Colors can be named roles of the style ({name}`PILean.PlaneRole`: a light and a dark color,
{name}`PILean.Plane.Item.role`). Thus the palette of a figure also has its dark twin. A label can
use the role of the point that it names ({name}`PILean.Plane.Item.labelFor`).

The image of a plane figure is composited in sRGB, as a browser composites its SVG. Thus the PNG
and the SVG show the same tints. By default, text is drawn as shapes. Thus all viewers show the
lettering that the layout measured.

# Checks and Automatic Placement
%%%
tag := "plane-checks"
%%%

{name}`PILean.Plane.Figure.problems` reports the problems that a reader can find in a fitted
figure ({api}`PILean.Plane.Check`). It reports these problems, in the two themes:

* labels that overlap
* a label with only spaces or no glyph paths from the text engine
* a label over a line or a marker that it does not name, which includes a label centered on a
  line
* an item that goes past the page, including the width and round ends of a finite stroke.
  The check includes marker halos and arrowheads. A line or ray shaft can end at the frame edge.
  Its width must fit between the other edges.
* markers that overlap or have less than the required clearance (2 pixels by default).
  This check includes each halo. A ring without a halo has an open center.
* a point that is so near an element that a reader cannot see if the point is on it
* a color with too little contrast against what it is drawn on. The check uses the opacity of
  the color, and it examines each stroke along its length, over the fills below it.
* a number that is not finite
* a polygon or a segment with too few distinct points
* a circle, disk, arc, sector, region or angle mark whose radius is zero, negative or not finite.
  Such an item is drawn as nothing.
* a role that the style does not name
* a color that the dark theme of an inline picture changes incorrectly.

For supported outlines, the stroke check includes ink outside the measured box.
It uses the size of the drawn text and includes the width of the pen.
A stroke can touch an empty corner of a formula box if its centerline stays outside the
box and the glyphs clear the stroke by more than one pixel. PILean checks this clearance
only if the text engine always draws paths. It allows for rounding of the SVG coordinates
and stroke widths. Inside a circle or disk it checks the full rim, including dash gaps,
with a bound on the error of the four cubic arcs. For other strokes the limit is 32 line
segments. Italic text requires a circular rim or a single straight stroke. The check uses
the full box for formulas with more than 2048 path commands.

For a dashed line, the label and page checks include the round ends of each dash.
If a path can require more than 4096 dash intervals, these checks use the full stroke.
The incidence check always uses the continuous line.

If a point is near an element, record its position relative to the element with
{name}`PILean.Plane.Item.incident`. The record names the element by its title
({name}`PILean.Plane.Item.named`). The check compares the record with that element. Thus a point
that is recorded on a circle but drawn off it is also a problem. A record about one element does
not stop the check of the point against other elements. {name}`PILean.Plane.Exact.pointNearDisk`
decides the incidence exactly.

The `checks` level of a figure makes `pilean-build` and the Verso blocks warn about the problems
or fail. A label placed `auto`, or beside a segment ({name}`PILean.Plane.labelBeside`), takes the
smallest offset and the first side that keep it clear. Where possible, it also stays a few pixels
from stroke centerlines and marker rings ({name}`PILean.Plane.Figure.autoPlaced`). It can
use a gap in a dashed line if the round ends of the dashes leave this space.

If some automatic labels do not fit, PILean tries those labels first in a second pass.
It uses the second result only if more labels fit. The order of drawing and fixed positions stay
the same. Check the figure for problems that remain.

```lean (name := checkEx)
#eval unitCircle.problems.size
#eval (Plane.Figure.problems
  { items := #[point ⟨0, 0⟩, point ⟨0.001, 0⟩] }).map (·.kind)
#eval (Plane.Figure.problems { items := #[circle ⟨0, 0⟩ 1 |>.named "c",
  point ⟨1.2, 0⟩ |>.incident .on "c"] }).map (·.kind)
```

```leanResult checkEx
```

# Explorers
%%%
tag := "plane-explorers"
%%%

An {name}`PILean.Explorer` is a finite family of frames that Lean calculates. It has one of these
forms:

* a parameter axis, shown with a slider ({name}`PILean.Plane.slider`)
* a step sequence, shown with previous, play and next ({name}`PILean.Plane.stepper`)
* the two together ({name}`PILean.Explorer.grid`).

The files of an explorer are its poster. A Verso page shows all frames inline with
`:::figure_explorer`, with pan and zoom. If the page cannot run the script, it lists the frames.
{name}`PILean.Explorer.toAnimation` plays a step sequence as an animation, with all steps of the
same length. {name}`PILean.Plane.animation` does the same for plane figures, composited and
lettered as the figures are.

Each frame of an explorer is a separate file with its fingerprint. Thus the pictures that a page
shows inline are in the manifest. Each frame keeps the problems of its figure, and a build
reports them frame by frame.

# Exact Points
%%%
tag := "plane-exact"
%%%

{api}`PILean.Exact.Plane` builds plane figures from exact values. A type with an instance of
{name}`PILean.Exact.PlanePoint` gives rational balls ({name}`PILean.Exact.RatBall`) around the
coordinates of its values, at all precisions. {name}`PILean.Exact.RealValue` does the same for
real numbers such as radii. Rationals, integers and their pairs are their own balls.

The builders of `PILean.Plane.Exact` convert the values at the last step
({name}`PILean.Exact.PlanePoint.toPoint`). The theorems tell where the result is drawn. An exact
point is drawn as a marker, centered at the image of its conversion in the frame
({name}`PILean.Plane.Exact.point_draw`, {name}`PILean.Plane.Exact.figure_points_draw`).

```lean (name := exactEx)
#eval Exact.PlanePoint.toPoint ((1 / 4 : Rat), (-3 : Rat))
#eval Exact.sqrtBall 5 20
#eval Exact.sqrtCertified 5 (Exact.sqrtBall 5 20)
```

```leanResult exactEx
```

{api}`PILean.Exact.Algebraic` has these parts:

* numbers of ℚ(√d) ({name}`PILean.Exact.QSqrt`)
* the ring ℤ\[ζ₅\] as arrays of integer coefficients ({name}`PILean.Exact.Zeta5`), compared by
  their normal form
* exact square roots ({name}`PILean.Exact.SqrtOf`)
* constructions whose results are enclosures ({name}`PILean.Exact.circleCircle`,
  {name}`PILean.Exact.lineCircle`, {name}`PILean.Exact.foot`, {name}`PILean.Exact.midpoint`).

These parts never make up a value. A division by a ball that holds 0 is `none`
({name}`PILean.Exact.RatBall.inv`). A meeting of two curves is two points, a tangent point, none,
or undecided ({name}`PILean.Exact.Meeting`). It is undecided when the balls that were tried do
not decide it. A radius that is not decided to be positive gives no circle (`degenerate`). It is
never read as its absolute value.

The order and the equality of ℚ(√d) are defined only if `d` is not a square
({name}`PILean.Exact.QSqrt.NonSquare`, given for 2, 3 and 5). For a square `d`, the pairs
`(a, b)` do not give one number, so no comparison of the pairs is correct.

The theorem of a figure writes out the items of the figure in the order of the drawing. Each item
has its color, title, labels and recorded incidences. Thus a change to what the figure draws
breaks the build. The theorem also checks the incidences by exact arithmetic in the
representation. Thus the facts of the picture are facts about its items.
{name}`PILean.Plane.Exact.IsPoint` and the related predicates tell what an item is, for lemmas
such as {name}`PILean.Plane.Exact.IsPoint.draw`.

```lean (name := algEx)
#eval (Exact.Zeta5.pow 1 - Exact.Zeta5.pow 2 + Exact.Zeta5.ofInt 1).normSq
#eval Exact.QSqrt5.phi * Exact.QSqrt5.phi
#eval Exact.RatBall.inv ⟨0, 1⟩
#eval (Exact.circleCircle ((0 : Rat), (0 : Rat)) ((2 : Rat), (0 : Rat))
  (1 : Rat) (1 : Rat)).decided
```

```leanResult algEx
```

# Case Study: Two Disks
%%%
tag := "plane-two-disks"
%%%

This section draws one subject in two ways. The first figure has two disks with tints, the chord
between the points where their circles meet, and the mark of a turn. Each end of the chord records
that it is on the two circles.

```lean
namespace TwoDisks

/-- The radius of the two disks. -/
def r : Float := 1.9

/-- The centers of the disks. -/
def left : Point := ⟨-1, 0⟩
def right : Point := ⟨1, 0⟩

/-- The points where the two circles meet. -/
def p : Point := ⟨0, Float.sqrt (r * r - 1)⟩
def q : Point := ⟨p.x, -p.y⟩

end TwoDisks

open TwoDisks in
/-- Two closed disks of radius `1.9` about `±1`, the chord where their
boundaries meet (at `(0, ±√(1.9² - 1))`), and a clockwise turn of 72° about
the left center. -/
@[figure]
def twoDisks : Plane.Figure where
  width := 480
  items :=
    let onBoth := fun (it : Item) =>
      it.incident .on "the left circle" |>.incident .on "the right circle"
    #[disk left r |>.accent 0 |>.named "the left circle",
      disk right r |>.accent 1 |>.named "the right circle",
      segment p q |>.width 3,
      angleMark left (deg 20) (deg 20 - deg 72) (some 44) |>.faint,
      point left, point right, onBoth (point p |>.accent 2),
      onBoth (point q |>.accent 2),
      label "−1" left .left, label "+1" right .right,
      label "E" p .above |>.accent 2,
      label "−E" q .below (some 8) |>.accent 2]
```

:::figure PILeanManual.PlaneGuide.twoDisks (alt := "Two overlapping tinted disks, blue on the left and orange on the right. A vertical chord joins the two points where their circles cross, labeled E above and −E below. The centers are labeled −1 and +1. A gray curved arrow turns clockwise about the left center.")
:::

The second figure draws the lens as a region of its own, in named roles of the style. The chord has
two pieces with labels beside them, and a tick where the pieces meet.

```lean
namespace TwoPieces

/-- The radius of the two disks. -/
def r : Float := 1.5

/-- The centers of the disks. -/
def left : Point := ⟨-0.8, 0⟩
def right : Point := ⟨0.8, 0⟩

/-- The points where the two circles meet. -/
def p : Point := ⟨0, Float.sqrt (r * r - right.x * right.x)⟩
def q : Point := ⟨p.x, -p.y⟩

/-- The point of the chord where its two pieces meet. -/
def m : Point := q.lerp p 0.62

end TwoPieces

open TwoPieces in
/-- The lens of two disks as its own region, the chord between the circles'
crossings in two role colors with labels beside its pieces, and a tick where
the pieces meet. -/
@[figure]
def lensFigure : Plane.Figure where
  width := 480
  narrowWidth := some 320
  style := { Style.light with plane := { PlaneStyle.light with
    roles := #[⟨"lens", ⟨154, 69, 0, 255⟩, ⟨245, 184, 61, 255⟩⟩,
      ⟨"a", ⟨29, 78, 216, 255⟩, ⟨143, 176, 252, 255⟩⟩,
      ⟨"b", ⟨13, 107, 99, 255⟩, ⟨94, 224, 200, 255⟩⟩] } }
  items :=
    let corner := fun (c : Point) =>
      point c |>.incident .on "the left circle"
        |>.incident .on "the right circle"
        |>.incident .on "the lens"
    #[disk left r |>.noFill |>.width 1.5 |>.named "the left circle",
      disk right r |>.noFill |>.width 1.5 |>.named "the right circle",
      lens left r right r |>.role "lens" |>.fillOpacity 0.14
        |>.named "the lens",
      segment q m |>.role "a" |>.width 5,
      segment m p |>.role "b" |>.width 5,
      labelBeside "S₁" q m |>.role "a", labelBeside "S₂" m p |>.role "b",
      tickOn q p 0.62, corner p, corner q]
```

:::figure PILeanManual.PlaneGuide.lensFigure (alt := "Two outlined circles that overlap. The lens between them is tinted orange with a strong outline. A vertical chord joins the circles' crossings. Its lower piece is blue and labeled S1, and its upper piece is green and labeled S2. A tick marks where they meet.")
:::

```lean -show
-- The figures of this chapter have no layout problems, and the lens's corners are on both
-- circles (and the chord's ends on both circles of the first figure).
#guard unitCircle.problems.isEmpty && twoDisks.problems.isEmpty &&
  lensFigure.problems.isEmpty
open TwoPieces in
#guard r == 1.5 && [left, right].all fun c => [p, q].all fun x => ((x - c).norm - r).abs < 1e-12
open TwoDisks in
#guard r == 1.9 && [left, right].all fun c => [p, q].all fun x => ((x - c).norm - r).abs < 1e-12
```
