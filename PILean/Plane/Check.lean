/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean.Plane.Draw

/-!
# Layout checks of plane figures

What a reader objects to in a fitted plane figure, reported as a list of problems, as in
`PILean.Graph.Check`. The checks are measured on the page, in pixels:

* `labelOverlap`: the boxes of two labels overlap by more than `labelTolerance` in the two
  directions.
* `labelOverItem`: the box of a label meets the strokes of an element, or the marker of a point,
  that the label is not attached to. Strokes are a segment, a line, the boundary of a circle, an
  arrowhead, and similar. A label is attached only to the marker at its point (to
  `attachTolerance`). A label beside a point, or centered on it, keeps clear of all strokes, also
  those through its point. For supported outlines, the stroke check includes glyphs that
  extend beyond the measured box. A stroke can touch an empty corner if
  its centerline misses the box and the glyphs clear the stroke by more than one pixel.
  This refinement applies to labels with at most 2048 commands, inside circular rims or
  beside strokes with at most 32 flattened segments. Italics require a single straight
  stroke or a circular rim.
* `outside`: a label, a marker or a stroke extends beyond the page.
* `markersTooClose`: two markers come nearer than `markerGap` to each other (or overlap), so that
  they look like one marker.
* `undecidedIncidence`: a point is at most `incidenceTolerance` from the strokes of an element. A
  reader cannot see if the point is on the element, or on which side. The problem is reported
  only when the point records no incidence relative to that element. `Item.incident` records an
  incidence, and names the element by its title. `Plane.Exact.pointNearDisk` decides it exactly and
  records it. A point at a
  defining point of the element is not reported. Defining points are the end of a segment, a
  vertex, and the end of an arc.
* `unknownIncidenceTarget`: a point records an incidence relative to a title that no element
  has, or that more than one element has.
* `degenerate`: one of these elements:
  * a label with no text after filtering or with no glyph paths from the text engine
  * a polygon with fewer than three distinct vertices, drawn as nothing or as a dot. A regular
    polygon of a radius that is not positive has no vertices.
  * a polyline with fewer than two distinct vertices, drawn as nothing or as a dot
  * a segment or an arrow whose ends are the same, drawn as nothing or as a dot
  * a circle, a disk, an arc, a sector, a region of disks or an angle mark, drawn as nothing.
    This is when its radius is zero, negative or not finite (`Geom.radiiOk`).
* `wrongIncidence`: a recorded incidence that the drawing contradicts. That is one of these:
  * a point recorded `on` an element more than `onTolerance` from its strokes
  * a point recorded `inside` or `outside` a closed element, on the other side of its boundary
    and more than `onTolerance` from it. Closed elements are a circle, a disk, a sector, a
    polygon, and a region of disks.
  * a point recorded `inside` or `outside` an element that encloses nothing.
* `lowContrast`: a color that an element uses has too little contrast against what it is drawn
  on. The color is composited at its alpha. The limit is `textContrast` for labels and
  `graphicContrast` for all other elements. Details:
  * What the element is drawn on is the background, with the fills of the earlier elements that
    enclose a region, composited in sRGB. These elements are a disk, a polygon, a sector, and a
    region of disks.
  * The check uses the center of a label, and the center of a marker. For a marker with a halo,
    it uses the page itself. It also uses points along each stroke, and takes the least contrast
    along it.
  * The check uses the style of the figure. For a figure in the default light colors, it also
    uses its dark twin. This is the background of `Style.dark`, `PlaneStyle.dark`, and the dark
    colors of its roles.
* `nonFinite`: an element has a coordinate, radius, angle or pixel length that is not finite. It
  is drawn as nothing or as nonsense.
* `unknownRole`: the color of an element is a role (`Tone.role`) that the style does not name.
  It is drawn in the ink.
* `darkThemeClash`: the color of an element is wrong in the dark theme of an inline picture.
  * A page that shows the figure inline in its dark theme restyles each color by its light value
    (`Style.darkColourPairs`). This keeps the first pairing of a light color.
  * The color of an element can then be different from the color of its dark twin. This occurs
    for a fixed color (`Tone.color`) that equals a color of the style. It also occurs for a role
    whose light color another role or style color shares, with a different dark color.

The geometry of an element is that of its drawing (`drawGeom`). Its paths are flattened to a
quarter pixel. Layout uses the painted dashes and round caps. If a path can require more than
4096 dash intervals, the check uses the continuous stroke as a conservative bound. Incidence
always uses continuous centerlines. The page check includes marker halos and ray heads.

`Figure.autoPlaced` uses the same geometry to place some labels. These are the labels whose
placement is `auto` (the eight sides, `Placement.compass`), or `across` a line (on either side of
it). Each label in turn takes the least offset, and at it the first side, that satisfies these
conditions:

* Its box stays on the page and meets no other label.
* It is not inside a loop of its own point, a polyline that starts and ends there.
* It clears stroke ink and unattached markers. It prefers `labelClearance` pixels from stroke
  centerlines and marker edges. A dash gap counts as clear if its caps also miss the
  preferred margin.

If some labels do not fit, one more pass gives those labels priority. It replaces the first
assignment only when more labels fit. `Figure.problems` checks the finished figure again.

## Main definitions

* `Leaf`, `Figure.leaves`, `CheckOptions`, `ProblemKind`, `Problem`.
* `Figure.problems`: the problems of a figure (after automatic placement).
* `Figure.autoPlaced`, `Figure.autoPlaced_of_noAuto`.
-/

namespace PILean.Plane

open Canvas

/-- An element of a figure with its look and metadata, as the checks see it (groups flattened, in
drawing order). -/
structure Leaf where
  /-- The element. -/
  geom : Geom
  /-- Its look. -/
  look : Look
  /-- Its metadata. -/
  info : ShapeInfo
  deriving Inhabited

/-- The elements of an item, in drawing order. -/
def Item.leaves : Item → Array Leaf
  | .shape g l i => #[⟨g, l, i⟩]
  | .group xs _ => xs.attach.flatMap fun ⟨x, _⟩ => x.leaves

/-- The elements of a figure, in drawing order. Problems name them by their position here. -/
def Figure.leaves (fig : Figure) : Array Leaf := fig.items.flatMap Item.leaves

/-- The tolerances of the checks, in pixels, and the contrast thresholds. -/
structure CheckOptions where
  /-- Overlaps of labels up to this much (either way) are not reported. -/
  labelTolerance : Float := 0.5
  /-- The required distance between the drawn marker shapes, including their halos. -/
  markerGap : Float := 2
  /-- A point this near an element's strokes cannot be seen to be on it or off it. -/
  incidenceTolerance : Float := 2.5
  /-- A label is attached to a marker centered this near its point. -/
  attachTolerance : Float := 1.5
  /-- A point recorded on an element is at most this far from its strokes. The strokes are
  flattened to a quarter pixel. -/
  onTolerance : Float := 0.5
  /-- The most points along one stroke at which its contrast is measured. -/
  strokeSamples : Nat := 48
  /-- The preferred room in pixels from the stroke centerlines and markers that the label is
  not attached to. A label must also clear the ink. This preference applies where possible
  (`chooseAutoPlacements`). -/
  labelClearance : Float := 3
  /-- The least contrast of the color of a label against the background. -/
  textContrast : Float := 4.5
  /-- The least contrast of the color of any other element against the background. -/
  graphicContrast : Float := 3
  deriving Inhabited, Repr

/-- The kinds of problem (see the module docstring). -/
inductive ProblemKind where
  /-- Two labels overlap. -/
  | labelOverlap
  /-- A label meets an element or a marker it is not attached to. -/
  | labelOverItem
  /-- Something reaches beyond the page. -/
  | outside
  /-- Two markers read as one. -/
  | markersTooClose
  /-- A point is too near an element to be seen on it or off it, and records no incidence. -/
  | undecidedIncidence
  /-- A point records an incidence relative to a title no element has. -/
  | unknownIncidenceTarget
  /-- A recorded incidence that the drawing contradicts. -/
  | wrongIncidence
  /-- A color has too little contrast against what it is drawn on. -/
  | lowContrast
  /-- An element has a number that is not finite. -/
  | nonFinite
  /-- The color of an element is a role that the style does not name. -/
  | unknownRole
  /-- The color of an element is wrong in the dark theme of an inline picture. -/
  | darkThemeClash
  /-- An element with no text, area or extent where the drawing requires it. -/
  | degenerate
  deriving BEq, Inhabited, Repr

/-- A problem: its kind, the positions of the elements involved (in `Figure.leaves`) and a
message. -/
structure Problem where
  /-- The kind. -/
  kind : ProblemKind
  /-- The elements involved, by position in `Figure.leaves`. -/
  items : Array Nat
  /-- What is wrong, in words. -/
  message : String
  deriving Inhabited, Repr

/-! ### Page geometry -/

/-- `c` (with its alpha) over the opaque `bg`, mixed in sRGB. This is what a browser shows for a
translucent fill, and what the images of plane figures of PILean show. -/
def srgbOver (c bg : Rgba) : Rgba :=
  let a := c.a.toFloat / 255
  let mix := fun (x y : UInt8) => (a * x.toFloat + (1 - a) * y.toFloat).round.toUInt8
  ⟨mix c.r bg.r, mix c.g bg.g, mix c.b bg.b, 255⟩

/-- The distance from `q` to the segment from `a` to `b`. -/
def distToSegment (q a b : Point) : Float :=
  let d := b - a
  let n := d.x * d.x + d.y * d.y
  if n == 0 then (q - a).norm
  else
    let t := max 0 (min 1 (((q.x - a.x) * d.x + (q.y - a.y) * d.y) / n))
    (q - (a + t * d)).norm

/-- True if the segment from `a` to `b` meets the box (Liang and Barsky on `t ∈ [0, 1]`). -/
def segmentMeetsBox (a b : Point) (box : Box) : Bool := Id.run do
  let d := b - a
  let mut t0 : Float := 0
  let mut t1 : Float := 1
  for (p, q) in [(-d.x, a.x - box.x0), (d.x, box.x1 - a.x), (-d.y, a.y - box.y0),
      (d.y, box.y1 - a.y)] do
    if p == 0 then
      if q < 0 then return false
    else
      let t := q / p
      if p < 0 then t0 := max t0 t else t1 := min t1 t
  return t0 ≤ t1

/-- True if two boxes overlap by more than `tol` both across and down. -/
def boxesOverlap (a b : Box) (tol : Float) : Bool :=
  min a.x1 b.x1 - max a.x0 b.x0 > tol && min a.y1 b.y1 - max a.y0 b.y0 > tol

/-- The distance from `q` to the box (0 inside). -/
def distToBox (q : Point) (b : Box) : Float :=
  let dx := max 0 (max (b.x0 - q.x) (q.x - b.x1))
  let dy := max 0 (max (b.y0 - q.y) (q.y - b.y1))
  (dx * dx + dy * dy).sqrt

/-- The segments of a polyline, the closing one included for a closed polyline. -/
def polylineSegments (pl : Polyline) : Array (Point × Point) := Id.run do
  let mut out := #[]
  for i in [1:pl.points.size] do
    out := out.push (pl.points[i - 1]!, pl.points[i]!)
  if pl.closed && pl.points.size > 2 then out := out.push (pl.points.back!, pl.points[0]!)
  return out

/-- True if a round stroke reaches the box. For disjoint segments and boxes the shortest
distance is attained at an endpoint or a corner, including for parallel edges. -/
private def strokeMeets (box : Box) (a b : Point) (r : Float) : Bool :=
  segmentMeetsBox a b box || (r > 0 &&
    segmentMeetsBox a b ⟨box.x0 - r, box.y0 - r, box.x1 + r, box.y1 + r⟩ &&
    (distToBox a box ≤ r || distToBox b box ≤ r ||
      [⟨box.x0, box.y0⟩, ⟨box.x0, box.y1⟩, ⟨box.x1, box.y0⟩, ⟨box.x1, box.y1⟩].any
        fun q => distToSegment q a b ≤ r))

/-- The page center and nominal radius plus the style ring size for a point. -/
def markerOf (e : Env) (lf : Leaf) : Option (Point × Float) :=
  match lf.geom with
  | .point p => some (e.frame.toScreen p, lf.look.size.getD e.ps.markerRadius + e.ps.markerRing)
  | _ => none

/-- The page box of a label and its point's page position. -/
def labelOf (e : Env) (lf : Leaf) : Option (Box × Point) :=
  match lf.geom with
  | .label s p place offset =>
    let size := lf.look.size.getD e.ps.labelSize
    let (b, _) := labelBox e.style s size (offset.getD e.ps.labelOffset) place
    let q := e.frame.toScreen p
    some (⟨q.x + b.x0, q.y + b.y0, q.x + b.x1, q.y + b.y1⟩, q)
  | _ => none

/-- The world points that define an element. A point can be at one of these points and not be an
undecided incidence. They are the ends of segments, lines, rays and arcs, vertices, and the
center of a sector. -/
def definingPoints : Geom → Array Point
  | .segment a b | .line a b | .ray a b | .arrow a b => #[a, b]
  | .polygon vs | .polyline vs => vs
  | .arc c r θ₀ θ₁ => #[c + polar r θ₀, c + polar r θ₁]
  | .sector c r θ₀ θ₁ => #[c, c + polar r θ₀, c + polar r θ₁]
  | .angleMark c .. => #[c]
  | _ => #[]

/-- How an element is named in a message: its title, or what it is and its position. -/
def Leaf.name (lf : Leaf) (i : Nat) : String :=
  if !lf.info.title.isEmpty then s!"“{lf.info.title}” (element {i})"
  else match lf.geom with
    | .label s .. => s!"label “{s}” (element {i})"
    | .point _ => s!"point (element {i})"
    | .segment .. => s!"segment (element {i})"
    | .line .. => s!"line (element {i})"
    | .ray .. => s!"ray (element {i})"
    | .arrow .. => s!"arrow (element {i})"
    | .circle .. => s!"circle (element {i})"
    | .disk .. => s!"disk (element {i})"
    | .arc .. => s!"arc (element {i})"
    | .sector .. => s!"sector (element {i})"
    | .polygon .. => s!"polygon (element {i})"
    | .polyline .. => s!"polyline (element {i})"
    | .angleMark .. => s!"angle mark (element {i})"
    | .tick .. => s!"tick (element {i})"
    | .disks .. => s!"region (element {i})"

/-- The least distance from `q` to a set of segments (a very large number for none). -/
def distToSegments (q : Point) (segs : Array (Point × Point)) : Float :=
  segs.foldl (fun m (a, b) => min m (distToSegment q a b)) 1e300

/-- True if a label box meets an element or marker: a stroke through the box, or a marker disc
that reaches into it. -/
def boxMeets (box : Box) (segs : Array (Point × Point)) (marker : Option (Point × Float)) :
    Bool :=
  segs.any (fun (a, b) => segmentMeetsBox a b box) ||
    (marker.any fun (c, r) => distToBox c box < r)

/-- True if a label at page point `q` is attached to an element. That is, the element is a marker
centered at most `tol` from `q`, and the label names the point. A label is attached to no stroke.
Thus it must keep clear of the segments and curves through its point. -/
def attachedTo (q : Point) (marker : Option (Point × Float)) (tol : Float) : Bool :=
  marker.any fun (c, _) => (c - q).norm ≤ tol

/-! ### The checks -/

/-- True if the page point `q` is inside a closed polyline (even-odd). -/
def insidePolyline (q : Point) (pl : Polyline) : Bool := Id.run do
  let ps := pl.points
  let mut inside := false
  for i in [0:ps.size] do
    let a := ps[i]!
    let b := ps[(i + 1) % ps.size]!
    if (a.y > q.y) != (b.y > q.y) then
      let x := a.x + (q.y - a.y) * (b.x - a.x) / (b.y - a.y)
      if q.x < x then inside := !inside
  return inside

/-- True if the page point `q` is inside a set of closed polylines (even-odd over all of them). -/
def insidePolylines (q : Point) (pls : Array Polyline) : Bool :=
  pls.foldl (fun b pl => if insidePolyline q pl then !b else b) false

/-- True if an element encloses a region whose inside and outside a point can be on. These are a
circle, a disk, a sector, a polygon or a region of disks. -/
def Geom.encloses : Geom → Bool
  | .circle .. | .disk .. | .sector .. | .polygon .. | .disks .. => true
  | _ => false

/-- The continuous centerlines used for geometric incidence include the gaps of dashed lines.
Points and labels have none. -/
def strokeSegments (e : Env) (lf : Leaf) : Array (Point × Point) :=
  match lf.geom with
  | .point _ | .label .. => #[]
  | g => (drawGeom e lf.look g).flatMap fun s => match s with
    | .path p _ _ _ _ => (p.flatten 0.25).flatMap polylineSegments
    | _ => #[]

/-- The painted pieces in path order. Bound the extra splits before calling the rasterizer.
For very fine patterns, retain the whole path as a conservative envelope. -/
private def paintedSegments (pls : Array Polyline) (whole : Array (Point × Point))
    (line : Line) : Array (Point × Point) :=
  let ds := line.dash
  if ds.isEmpty || ds.size > 4096 || ds.any (fun d => !d.isFinite || d < 0) then whole
  else
    let period := ds.foldl (· + ·) 0
    let length := whole.foldl (fun n (a, b) => n + (b - a).norm) 0
    -- Each subpath starts its own pattern, with at most one partial period.
    if !(period > 0 && period.isFinite &&
        (length / period + pls.size.toFloat) * ds.size.toFloat ≤ 4096) then whole
    else pls.flatMap fun pl =>
      let pieces := (Raster.dashPolyline pl.points pl.closed ds line.dashOffset).flatMap fun pts =>
        polylineSegments ⟨pts, false⟩
      -- SVG draws a round cap even for a zero first dash, which the rasterizer skips.
      if ds[0]! == 0 && line.dashOffset == 0 && !pl.points.isEmpty then
        pieces.push (pl.points[0]!, pl.points[0]!)
      else pieces

/-- The ink used for layout. A shaft can end at the page edge. Its head is a separate fill. -/
private structure InkPath where
  segments : Array (Point × Point)
  radius : Float
  fills : Array Polyline
  bounds : Option Box
  fillBounds : Option Box
  clipFrame : Option Point
  circle : Option (Point × Float)
  straight : Bool
  dashedLine : Array (Point × Point)

/-- Use the drawn marker and halo, including the outline of a ring or cross. A region's interior
can contain labels, but a marker or arrowhead must leave room for the text. -/
private def strokePaths (e : Env) (lf : Leaf) : Array InkPath :=
  if lf.geom matches .label .. then #[]
  else (drawGeom e lf.look lf.geom).filterMap fun s => match s with
    | .path p fill stroke _ _ =>
      let pls := p.flatten 0.25
      let whole := pls.flatMap polylineSegments
      let segments := match stroke with
        | some l => paintedSegments pls whole l
        | none => whole
      let radius := (stroke.map (·.width)).getD 0 / 2
      let fills := if fill.isSome && !lf.geom.encloses then pls else #[]
      let dashed := stroke.any (!·.dash.isEmpty)
      let bounds := if dashed then none else p.bounds
      let clipFrame := if stroke.isSome && (lf.geom matches .line .. | .ray ..) then
          some ⟨e.frame.width, e.frame.height⟩ else none
      let fillBounds := if dashed && fill.isSome then p.bounds else none
      let circle := match lf.geom with
        | .circle c r | .disk c r => some (e.frame.toScreen c, e.frame.scale * r)
        | _ => none
      let straight := p.cmds.size == 2 && (p.cmds[1]! matches .line _)
      let dashedLine := if dashed then whole else #[]
      some { segments, radius, fills, bounds, fillBounds, clipFrame, circle, straight, dashedLine }
    | _ => none

/-- Test the painted bounds. A shaft can end at the exact frame edge crossed by its centerline.
The other edges still constrain its width. The viewport rounds the frame after clipping. -/
private def pathOutside (page : Box) (path : InkPath) : Bool :=
  let outside := fun (q : Point) =>
    q.x - path.radius < page.x0 || q.y - path.radius < page.y0 ||
      q.x + path.radius > page.x1 || q.y + path.radius > page.y1
  if path.fillBounds.any (fun b =>
      b.x0 < page.x0 || b.y0 < page.y0 || b.x1 > page.x1 || b.y1 > page.y1) then true
  else if let some frame := path.clipFrame then
    -- Adjacent dash caps can overlap. Test the extremes of all painted pieces together.
    let spills := fun (coord : Point → Float) (limit endPos : Float) =>
      let (first, last) := path.segments.foldl (init := (1e300, -1e300)) fun (lo, hi) (a, b) =>
        (min lo (min (coord a) (coord b)), max hi (max (coord a) (coord b)))
      (first - path.radius < 0 && !(first.abs ≤ 1e-8 && last > first)) ||
        (last + path.radius > limit && !((last - endPos).abs ≤ 1e-8 && last > first))
    spills Point.x page.x1 frame.x || spills Point.y page.y1 frame.y
  else if let some b := path.bounds then
    outside ⟨b.x0, b.y0⟩ || outside ⟨b.x1, b.y1⟩
  else path.segments.any fun (a, b) => outside a || outside b

/-- Glyph control points and the radius of the pen. The bounds include the pen, even
where the ink extends past the advance or measured height. -/
private structure GlyphSupport where
  points : Array Point
  radius : Float
  bounds : Box

/-- Control points relative to the top center of the measured box. Only a typesetter whose
SVG always uses paths can guarantee this geometry. For italics, the canvas scales the text at
its baseline anchor by the largest scale of its enclosing group. -/
private def glyphSupport (e : Env) (lf : Leaf) (upright : Option TextShape := none) :
    Option GlyphSupport := do
  let .label s .. := lf.geom | none
  let engine := e.style.text
  guard (!engine.native)
  let text := labelText s
  let size := lf.look.size.getD e.ps.labelSize
  let weight := lf.look.weight.getD 1
  let scale ← if lf.look.italic then do
      let #[.group #[.text ..] m ..] := drawGeom e lf.look lf.geom | none
      pure m.maxScale
    else pure 1
  let drawnSize := size * scale
  let shape := match upright with
    | some cached => if lf.look.italic then engine.shape text drawnSize weight else cached
    | none => engine.shape text drawnSize weight
  guard (shape.fill.cmds.size + shape.strokes.cmds.size ≤ 2048)
  let base : Point := ⟨-(engine.width text drawnSize weight) / 2, size * engine.ascent⟩
  let pts := (shape.fill.cmds ++ shape.strokes.cmds).flatMap fun cmd =>
    cmd.points.toArray.map (· + base)
  let some bounds := Box.ofPoints pts | none
  let radius := if shape.strokes.cmds.isEmpty then 0 else max 0 (shape.strokeWidth / 2)
  return ⟨pts, radius, bounds.inset (-radius) (-radius) (-radius) (-radius)⟩

/-- SVG rounds path coordinates and widths to at least two decimal places. Two displacements
of at most `√2 × 0.005` and two radius changes of at most `0.0025` fit within this allowance. -/
private def inkRounding : Float := 0.02

/-- Use the union for the initial contact test. Keep the measured box as the reference
for the baseline and for the rule that no centerline can pass through that box. -/
private def contactBox (box : Box) (support : Option GlyphSupport) : Box :=
  match support with
  | none => box
  | some glyph =>
    let x := (box.x0 + box.x1) / 2
    let b := glyph.bounds
    box.union ⟨x + b.x0 - inkRounding, box.y0 + b.y0 - inkRounding,
      x + b.x1 + inkRounding, box.y0 + b.y1 + inkRounding⟩

/-- Check an outlined label inside a circular rim, including gaps of a dashed rim. The four
cubic quarters stay within `Outline.arcError` of the radius. A disk is convex, so it contains
the whole box if it contains the corners, and the glyphs if it contains their control points.
The box must miss the centerline even if the glyphs have ample clearance. -/
private def insideRim (box : Box) (support : Option GlyphSupport)
    (c : Point) (r radius : Float) : Bool := Id.run do
  let inner := r - Outline.arcError r (pi / 2) - inkRounding
  let corners : List Point :=
    [⟨box.x0, box.y0⟩, ⟨box.x0, box.y1⟩, ⟨box.x1, box.y0⟩, ⟨box.x1, box.y1⟩]
  if !corners.all (fun p => c.dist p < inner) then return false
  let some ⟨points, extra, _⟩ := support | return false
  let origin : Point := ⟨(box.x0 + box.x1) / 2, box.y0⟩
  return points.all fun p => c.dist (origin + p) + radius + extra + 1 < inner

/-- An empty corner may touch a stroke if all glyphs stay on one side of the line, with
one extra pixel for antialiasing. Each Bézier curve stays within its control points' convex
hull. A centerline through the box still blocks the placement. -/
private def glyphsClear (box : Box) (support : Option GlyphSupport)
    (a b : Point) (radius : Float) : Bool := Id.run do
  if a == b || strokeMeets box a b inkRounding then return false
  let some ⟨points, extra, _⟩ := support | return false
  let d := unitOf (b - a)
  let origin : Point := ⟨(box.x0 + box.x1) / 2, box.y0⟩
  let signed := fun (p : Point) => d.x * (p.y - a.y) - d.y * (p.x - a.x)
  let side : Float := if signed origin < 0 then -1 else 1
  return points.all fun p => side * signed (origin + p) > radius + extra + 1 + inkRounding

/-- Test the label against the drawn ink. Markers and complex paths keep the whole label box.
The limit on segments bounds the work of projecting control points for a single path. -/
private def inkMeets (box contact : Box) (paths : Array InkPath) (marker italic : Bool)
    (support : Option GlyphSupport) : Bool :=
  paths.any fun path =>
    let hit := path.segments.any fun (a, b) =>
      strokeMeets contact a b path.radius && (marker || path.circle.isSome ||
        (italic && !path.straight) || path.segments.size > 32 ||
        !glyphsClear box support a b path.radius)
    (hit && !path.circle.any (fun (c, r) =>
      insideRim box support c r path.radius && !boxMeets box path.segments none)) ||
      insidePolylines ⟨box.x0, box.y0⟩ path.fills

/-- The fills that an element that encloses a region (`Geom.encloses`) puts on the page. These
are each filled path of its drawing, flattened, with its color (translucent or not). Other
elements have none: markers, labels and arrowheads, on which other elements are not drawn. -/
def tintsOf (e : Env) (lf : Leaf) : Array (Array Polyline × Rgba) :=
  if !lf.geom.encloses then #[]
  else (drawGeom e lf.look lf.geom).filterMap fun s => match s with
    | .path p (some (.solid c)) _ _ => some (p.flatten 0.25, c)
    | _ => none

/-- What an element is drawn on at the page point `q`. It is the background with the tints
`layers` whose filled outline holds `q`, composited in sRGB. The tints are those of the earlier
elements, in drawing order. The result is the color that browsers and the images of plane
figures of PILean show there. -/
def backgroundOver (bg : Rgba) (layers : Array (Array (Array Polyline × Rgba))) (q : Point) :
    Rgba :=
  layers.foldl (init := bg) fun bg ts =>
    ts.foldl (init := bg) fun bg (pls, c) => if insidePolylines q pls then srgbOver c bg else bg

/-- The tints an element lies on at the page point `q`: `backgroundOver` the tints of the
elements `before`. -/
def backgroundAt (e : Env) (before : Array Leaf) (q : Point) : Rgba :=
  backgroundOver e.style.background (before.map (tintsOf e)) q

/-- The styles in which the colors of a figure are checked: its own style, and its dark twin when
it has the default light colors. Each style is named for the messages. -/
def checkedStyles (st : Style) : Array (String × Style) :=
  let twin := st.plane.sameColours PlaneStyle.light && st.background == Style.light.background
  let dark : Style :=
    { st with background := Style.dark.background, plane := st.plane.withColoursOf PlaneStyle.dark }
  #[("its style", st)] ++ (if twin then #[("the dark twin", dark)] else #[])

/-- True if a look's own numbers (stroke width, size, tint opacity, dashes) are finite. -/
def Look.finite (l : Look) : Bool :=
  l.width.all Float.isFinite && l.size.all Float.isFinite && l.fillOpacity.all Float.isFinite &&
    l.weight.all Float.isFinite && l.dash.all Float.isFinite

/-- The closed page polylines that bound an element's region (`Geom.encloses`): its drawn paths,
flattened. -/
def regionPolylines (e : Env) (lf : Leaf) : Array Polyline :=
  (drawGeom e lf.look lf.geom).flatMap fun s => match s with
    | .path p _ _ _ _ => p.flatten 0.25
    | _ => #[]

/-- At most `n` points spread evenly along a stroke's segments (their midpoints). -/
def strokeSamplePoints (segs : Array (Point × Point)) (n : Nat) : Array Point :=
  let m := segs.size
  if m == 0 || n == 0 then #[]
  else
    let step := max 1 ((m + n - 1) / n)
    ((List.range ((m + step - 1) / step)).toArray.map fun k =>
      let (a, b) := segs[k * step]!
      a.mid b)

/-- The roles a look names that the style does not. -/
def Look.unknownRoles (ps : PlaneStyle) (l : Look) : Array String :=
  let named := fun (t : Tone) => match t with
    | .role n => if (ps.role? n).isSome then #[] else #[n]
    | _ => #[]
  named l.tone ++ (match l.fill with | some t => named t | none => #[])

/-- A convex hull with a round border. A bare ring also excludes an open disk. -/
private structure MarkerPart where
  vertices : Array Point
  radius : Float
  hole : Float := 0

/-- Read the outermost path (the halo if present) from the drawing. Cross arms are separate
round-ended segments. The radius of a circular path comes from its unflattened bounds. -/
private def markerParts (lf : Leaf) (marker : Option (Point × Float))
    (paths : Array InkPath) : Array MarkerPart := Id.run do
  let some (center, _) := marker | return #[]
  let some p := paths[0]? | return #[]
  match lf.look.marker with
  | .dot | .ring =>
    let some box := p.bounds | return #[]
    let r := (box.x1 - box.x0) / 2
    let hole := if lf.look.marker == .ring && !lf.look.halo then max 0 (r - p.radius) else 0
    return #[{ vertices := #[center], radius := r + p.radius, hole }]
  | .cross => return p.segments.map fun (a, b) => { vertices := #[a, b], radius := p.radius }
  | .square | .diamond => return #[{ vertices := p.segments.map (·.1), radius := p.radius }]

/-- True if the other part fits in the empty center of this ring with the requested clearance. -/
private def fitsRing (ring other : MarkerPart) (gap : Float) : Bool :=
  ring.hole > 0 && other.vertices.all fun q =>
    (q - ring.vertices[0]!).norm + other.radius + gap ≤ ring.hole + 1e-9

/-- Project the convex core onto the given axis. -/
private def projection (part : MarkerPart) (axis : Point) : Float × Float :=
  part.vertices.foldl (init := (1e300, -1e300)) fun (lo, hi) p =>
    let x := p.x * axis.x + p.y * axis.y
    (min lo x, max hi x)

/-- True if two parts have less than the requested clearance. A closest pair on the two cores
lies on parallel support lines. Their normal is an edge normal or joins two vertices. Square,
diamond and cross edges have only four normal directions. Allow for floating-point error at
contact. -/
private def partsTooClose (a b : MarkerPart) (gap : Float) : Bool :=
  let need := a.radius + b.radius + gap - 1e-9
  let separates := fun (axis : Point) =>
    let (a₀, a₁) := projection a axis
    let (b₀, b₁) := projection b axis
    max (a₀ - b₁) (b₀ - a₁) ≥ need * axis.norm
  if fitsRing a b gap || fitsRing b a gap then false
  else if a.vertices.size == 1 && b.vertices.size == 1 then
    (a.vertices[0]! - b.vertices[0]!).norm < need
  else
    ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, -1⟩].any separates &&
      !(a.vertices.any fun p => b.vertices.any fun q => p != q && separates (p - q))

/-- Unicode white space cannot name a point, even if a font shows a replacement glyph. -/
private def labelSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
    n == 0x205F || n == 0x3000

/-- The problems of a figure as it is laid out, with no automatic placement (see
`Figure.problems`). -/
def problemsOf (fig : Figure) (o : CheckOptions := {}) : Array Problem := Id.run do
  let e := fig.env
  let leaves := fig.leaves
  let paths := leaves.map (strokePaths e)
  let segs := leaves.map (strokeSegments e)
  let markers := leaves.map (markerOf e)
  let labels := leaves.map (labelOf e)
  let page : Box := ⟨0, 0, e.frame.width.round, e.frame.height.round⟩
  let mut out : Array Problem := #[]
  let n := leaves.size
  let mut supports : Array (Option GlyphSupport) := Array.replicate n none
  -- numbers that are not finite, and roles the style does not name
  for i in [0:n] do
    let lf := leaves[i]!
    if !(lf.geom.finite && lf.look.finite) then
      out := out.push ⟨.nonFinite, #[i], s!"{lf.name i} has a number that is not finite and is \
        not drawn as given"⟩
    if let .label s .. := lf.geom then
      let text := labelText s
      let size := lf.look.size.getD e.ps.labelSize
      let shape := e.style.text.shape text size (lf.look.weight.getD 1)
      supports := supports.set! i (glyphSupport e lf (some shape))
      if text.toList.all labelSpace || size ≤ 0 || (shape.fill.cmds.isEmpty &&
          (shape.strokes.cmds.isEmpty || shape.strokeWidth ≤ 0)) then
        out := out.push ⟨.degenerate, #[i], s!"{lf.name i} has no visible text"⟩
    let distinct := fun (vs : Array Point) =>
      (vs.foldl (fun acc v => if acc.contains v then acc else acc.push v) #[]).size
    let degenerate : Bool := match lf.geom with
      | .polygon vs => distinct vs < 3
      | .polyline vs => distinct vs < 2
      | .segment a b | .arrow a b => a == b
      | _ => false
    if degenerate then
      out := out.push ⟨.degenerate, #[i], s!"{lf.name i} has too few distinct points to be \
        drawn as it is meant"⟩
    if !lf.geom.radiiOk then
      out := out.push ⟨.degenerate, #[i], s!"{lf.name i} has a radius that is zero, negative \
        or not finite, and is drawn as nothing"⟩
    for r in lf.look.unknownRoles e.ps do
      out := out.push ⟨.unknownRole, #[i], s!"{lf.name i} is in the role “{r}”, which the style \
        does not name; it is drawn in the ink"⟩
  -- colours the dark theme of an inline picture would restyle wrongly
  let pairs := fig.style.darkColourPairs
  if let some twin := fig.style.darkTwin? then
    for i in [0:n] do
      let lf := leaves[i]!
      for t in #[lf.look.tone] ++ (match lf.look.fill with | some t => #[t] | none => #[]) do
        let light := (t.resolve e.ps).rgbHex
        let dark := (match t with | .color c => c | _ => t.resolve twin.plane).rgbHex
        if let some (_, shown) := pairs.find? (·.1 == light) then
          if shown != dark then
            out := out.push ⟨.darkThemeClash, #[i], s!"{lf.name i}: its colour {light} comes \
              out {shown} in the dark theme of an inline picture, which restyles colours by \
              their light value, where its dark twin has {dark}; give it a colour of its own"⟩
  -- labels against labels and against everything else
  for i in [0:n] do
    let some (bi, qi) := labels[i]! | continue
    let support := supports[i]!
    let contact := contactBox bi support
    for j in [i + 1:n] do
      if let some (bj, _) := labels[j]! then
        if boxesOverlap bi bj o.labelTolerance then
          out := out.push ⟨.labelOverlap, #[i, j],
            s!"{leaves[i]!.name i} overlaps {leaves[j]!.name j}"⟩
    for j in [0:n] do
      if j == i || (labels[j]!).isSome then continue
      if inkMeets bi contact paths[j]! markers[j]!.isSome leaves[i]!.look.italic support &&
          !attachedTo qi markers[j]! o.attachTolerance then
        out := out.push ⟨.labelOverItem, #[i, j],
          s!"{leaves[i]!.name i} lies over {leaves[j]!.name j}"⟩
  -- the page
  for i in [0:n] do
    let outLabel := match labels[i]! with
      | some (b, _) => b.x0 < page.x0 || b.y0 < page.y0 || b.x1 > page.x1 || b.y1 > page.y1
      | none => false
    if outLabel || paths[i]!.any (pathOutside page) then
      out := out.push ⟨.outside, #[i], s!"{leaves[i]!.name i} reaches beyond the page"⟩
  -- markers
  let parts := leaves.mapIdx fun i lf => markerParts lf markers[i]! paths[i]!
  for i in [0:n] do
    let some (ci, _) := markers[i]! | continue
    for j in [i + 1:n] do
      let some (cj, _) := markers[j]! | continue
      if parts[i]!.any fun a => parts[j]!.any fun b => partsTooClose a b o.markerGap then
        let d := (ci - cj).norm
        out := out.push ⟨.markersTooClose, #[i, j],
          s!"{leaves[i]!.name i} and {leaves[j]!.name j} are {d} pixels apart and read as one"⟩
  -- incidences: each record held to the elements it names, and every near element recorded
  for i in [0:n] do
    let some (ci, _) := markers[i]! | continue
    let recs := leaves[i]!.look.incidences
    for (rel, what) in recs do
      let targets := (List.range n).filter fun j => j != i && leaves[j]!.info.title == what
      if targets.isEmpty then
        out := out.push ⟨.unknownIncidenceTarget, #[i], s!"{leaves[i]!.name i} is recorded \
          {rel.text} “{what}”, but no element has that title (Item.named)"⟩
      if targets.length > 1 then
        out := out.push ⟨.unknownIncidenceTarget, #[i] ++ targets.toArray, s!"{leaves[i]!.name i} \
          is recorded {rel.text} “{what}”, but {targets.length} elements have that title"⟩
      for j in (if targets.length == 1 then targets else []) do
        let d := distToSegments ci segs[j]!
        let lj := leaves[j]!
        let wrong : Option String := match rel with
          | .on =>
            if segs[j]!.isEmpty then some "which has no strokes to be on"
            else if d > o.onTolerance then some s!"but is {d} pixels from it"
            else none
          | .inside | .outside =>
            if !lj.geom.encloses then some "which encloses nothing"
            else if d ≤ o.onTolerance then none
            else
              let ins := insidePolylines ci (regionPolylines e lj)
              if ins == (rel == .inside) then none
              else some s!"but is drawn {if ins then "inside" else "outside"} it, {d} pixels \
                from its boundary"
        if let some why := wrong then
          out := out.push ⟨.wrongIncidence, #[i, j],
            s!"{leaves[i]!.name i} is recorded {rel.text} {lj.name j}, {why}"⟩
    for j in [0:n] do
      if j == i || segs[j]!.isEmpty then continue
      if recs.any fun (_, what) => leaves[j]!.info.title == what then continue
      let atDefining := (definingPoints leaves[j]!.geom).any fun p =>
        (e.frame.toScreen p - ci).norm ≤ 0.5
      if atDefining then continue
      let d := distToSegments ci segs[j]!
      if d ≤ o.incidenceTolerance then
        out := out.push ⟨.undecidedIncidence, #[i, j],
          s!"{leaves[i]!.name i} is {d} pixels from {leaves[j]!.name j}: a reader cannot see \
            whether it is on it; record where it is (Item.incident)"⟩
  -- contrast, against what each element is drawn on
  let mut seen : Array (String × String) := #[]
  for (themeName, st) in checkedStyles fig.style do
    let et : Env := { e with style := st }
    let layers := leaves.map (tintsOf et)
    for i in [0:n] do
      let lf := leaves[i]!
      let c := lf.look.tone.resolve st.plane
      let isText := (labels[i]!).isSome
      let need := if isText then o.textContrast else o.graphicContrast
      let spots : Array Point := match labels[i]!, markers[i]! with
        | some (b, _), _ => #[⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩]
        | none, some (q, _) => if lf.look.halo then #[] else #[q]
        | none, none => strokeSamplePoints segs[i]! o.strokeSamples
      let unders : Array Rgba :=
        if spots.isEmpty then #[st.background]
        else spots.map (backgroundOver st.background (layers.extract 0 i))
      -- the least contrast of the colour, at its alpha, against what it lies on
      let (r, under) := unders.foldl (init := ((1e300 : Float), st.background)) fun (m, u) bg =>
        let x := contrast (srgbOver c bg) bg
        if x < m then (x, bg) else (m, u)
      let key := (Svg.rgbHex c ++ toString c.a ++ Svg.rgbHex under ++ (if isText then "t" else "g"),
        themeName)
      if r < need && !seen.contains key then
        seen := seen.push key
        let alpha := if c.a == 255 then "" else s!" at opacity {c.a.toNat.toFloat / 255}"
        out := out.push ⟨.lowContrast, #[i],
          s!"{lf.name i}: the colour {Svg.rgbHex c}{alpha} has contrast {r} against \
            {Svg.rgbHex under}, what it is drawn on in {themeName}, below {need}"⟩
  return out

/-! ### Automatic placement of labels -/

/-- True if an element is a label placed `auto` or `across`. -/
def Leaf.isAuto (lf : Leaf) : Bool :=
  match lf.geom with
  | .label _ _ .auto _ | .label _ _ (.across _) _ => true
  | _ => false

/-- The sides an automatic placement tries, in order. -/
def Placement.candidates : Placement → Array Placement
  | .auto => Placement.compass
  | .across θ => #[.toward (θ + pi / 2), .toward (θ - pi / 2)]
  | p => #[p]

/-- The item with the placements and offsets of its automatic labels replaced, in drawing order,
by those of the list. When the list runs out, a label that is left over keeps its own. -/
def Item.replaceAuto : Item → StateM (List (Placement × Float)) Item
  | .shape (.label s p pl off) l i => do
    if pl == .auto || (match pl with | .across _ => true | _ => false) then
      match ← get with
      | (q, o) :: rest => set rest; pure (.shape (.label s p q (some o)) l i)
      | [] => pure (.shape (.label s p pl off) l i)
    else pure (.shape (.label s p pl off) l i)
  | .shape g l i => pure (.shape g l i)
  | .group xs i => do
    let ys ← xs.attach.mapM fun ⟨x, _⟩ => x.replaceAuto
    pure (.group ys i)

/-- How much farther than its own offset an automatic label can be pushed to clear (pixels). -/
def autoReach : Nat := 12

/-- At a short gap a dash cap can reach the preferred margin even when the painted
centerline does not. Reserve the continuous line there. A wide gap stays available. -/
private def nearDash (box : Box) (paths : Array InkPath) : Bool :=
  paths.any fun path =>
    !path.dashedLine.isEmpty && boxMeets box path.dashedLine none &&
      path.segments.any fun (a, b) => strokeMeets box a b path.radius

/-- True if the page point `q` is inside a loop of the page point `p`: a polyline that starts and ends
at `p`. -/
private def inLoopAt (e : Env) (leaves : Array Leaf) (p q : Point) (tolerance : Float) : Bool :=
  leaves.any fun lf => match lf.geom with
    | .polyline vs =>
      let vs := vs.map e.frame.toScreen
      vs.size > 3 && (vs[0]! - p).norm ≤ tolerance && (vs[vs.size - 1]! - p).norm ≤ tolerance &&
        (List.range (vs.size - 1)).foldl (init := false) fun inside k =>
          let a := vs[k]!
          let b := vs[k + 1]!
          if (a.y > q.y) != (b.y > q.y) && q.x < a.x + (q.y - a.y) / (b.y - a.y) * (b.x - a.x)
          then !inside else inside
    | _ => false

/-- The sides and offsets chosen for the automatic labels of `leaves` in the frame of `e`, in
drawing order. For each label in turn, the choice is this:

* the least offset (from its own, in whole pixels, up to `autoReach` more), and at that offset
  the first side (`Placement.candidates`) that clears. A side clears when the box stays on the
  page and meets no other label, stroke ink or unattached marker, and is not in a loop of its own
  point. It must also keep `labelClearance` pixels from stroke centerlines and unattached markers.
* if there is no such side, the same without the extra clearance
* if no side clears, the first side at its own offset.

If a label has no clear side, try once more with all such labels first. Keep this assignment
only if fewer labels need the fallback. The returned list always follows drawing order.
-/
def chooseAutoPlacements (e : Env) (leaves : Array Leaf) (o : CheckOptions := {}) :
    List (Placement × Float) := Id.run do
  let paths := leaves.map (strokePaths e)
  let segs := paths.map fun ps => ps.flatMap (·.segments)
  let markers := leaves.map (markerOf e)
  let page : Box := ⟨0, 0, e.frame.width.round, e.frame.height.round⟩
  let mut boxes : Array Box := #[]
  for i in [0:leaves.size] do
    if !leaves[i]!.isAuto then
      if let some (b, _) := labelOf e leaves[i]! then boxes := boxes.push b
  let autos := leaves.filter Leaf.isAuto
  let indices := (List.range autos.size).toArray
  let assign := fun (order : Array Nat) => Id.run do
    let mut occupied := boxes
    let mut picks : Array (Placement × Float) := Array.replicate autos.size (.auto, 0)
    let mut failed := #[]
    let mut accepted := #[]
    for i in order do
      let lf := autos[i]!
      let .label s p pl off := lf.geom | continue
      let cands := pl.candidates
      let base := off.getD e.ps.labelOffset
      let support := glyphSupport e lf
      let fits := fun (q : Placement) (d : Float) (room : Float) =>
        match labelOf e { lf with geom := .label s p q (some d) } with
        | none => false
        | some (b, at_) =>
          let contact := contactBox b support
          let wide : Box := ⟨b.x0 - room, b.y0 - room, b.x1 + room, b.y1 + room⟩
          b.x0 ≥ page.x0 && b.y0 ≥ page.y0 && b.x1 ≤ page.x1 && b.y1 ≤ page.y1 &&
            occupied.all (fun c => !boxesOverlap b c o.labelTolerance) &&
            !inLoopAt e leaves at_ ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ o.attachTolerance &&
            (List.range leaves.size).all fun j =>
              attachedTo at_ markers[j]! o.attachTolerance ||
                (!boxMeets wide segs[j]! (if room > 0 then markers[j]! else none) &&
                  (room ≤ 0 || !nearDash wide paths[j]!) &&
                  !inkMeets b contact paths[j]! markers[j]!.isSome lf.look.italic support)
      let mut pick : Placement × Float := (cands[0]!, base)
      let mut found := false
      for room in [o.labelClearance, 0] do
        for k in [0:autoReach + 1] do
          if found then break
          for q in cands do
            if fits q (base + k.toFloat) room then
              pick := (q, base + k.toFloat)
              found := true
              break
      if let some (b, _) := labelOf e { lf with geom := .label s p pick.1 (some pick.2) } then
        occupied := occupied.push b
      picks := picks.set! i pick
      if found then accepted := accepted.push i else failed := failed.push i
    return (picks, failed, accepted)
  let (first, failed, accepted) := assign indices
  if failed.isEmpty || accepted.isEmpty then return first.toList
  -- Reserve room for the blocked labels and let earlier labels move together. Keep all ties
  -- in source order. Index the answers by their original positions to preserve paint order.
  let (retry, remaining, _) := assign (failed ++ accepted)
  return (if remaining.size < failed.size then retry else first).toList

/-- The figure with each automatic label given a side and an offset (see `chooseAutoPlacements`).
They are chosen in the frame of the figure, and chosen again in the frame of the result. This is
because the box of a label changes the scale of the frame. The result is the figure itself when it
has no automatic label. -/
def Figure.autoPlaced (fig : Figure) (o : CheckOptions := {}) : Figure :=
  if fig.leaves.all (!·.isAuto) then fig
  else
    let place := fun (env : Env) =>
      let picks := chooseAutoPlacements env fig.leaves o
      { fig with items := (fig.items.mapM Item.replaceAuto).run' picks }
    let first := place fig.env
    place first.env

/-- A figure without automatic labels is drawn as it is. -/
theorem Figure.autoPlaced_of_noAuto (fig : Figure) (o : CheckOptions)
    (h : fig.leaves.all (!·.isAuto) = true) : fig.autoPlaced o = fig := by
  simp [Figure.autoPlaced, h]

/-- The problems of a figure after its `auto` labels are placed. -/
def Figure.problems (fig : Figure) (o : CheckOptions := {}) : Array Problem :=
  problemsOf (fig.autoPlaced o) o

end PILean.Plane
