/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Plane.Frame

/-!
# Plane figures: drawing

A `Figure` is a list of `Item`s, a page width (and, as an option, a height), a padding, a `Style`
and metadata.

`Figure.frame` fits the items into the page (`Frame.fit`), or fits a given world box. For the fit,
it uses the reaches of each item. These are its world points, with the pixel extents of markers,
strokes, arrowheads, angle marks and label boxes. `Figure.draw` draws each item through that frame
on the vector canvas. `Figure.toSvg` and `Figure.toPng` (`PILean.Plane.Render`) write this drawing.

Each element is drawn in page coordinates. Its world points go through `Frame.toScreen`, and its
radii are multiplied by the scale. Stroke widths, markers, arrowheads, label sizes and offsets
stay in pixels. Colors come from `Style.plane` by role (`Tone`). Thus the same figure in
`Style.dark` is its dark twin.

* A point is a disc of the marker radius on a ring of the background color.
* Lines, rays, segments, polylines, outlines, arcs and angle marks are stroked with round caps
  and joins. An arrowhead is a filled triangle whose tip is the end point. The stroke stops at
  its base.
* A disk, a filled sector and a filled polygon are tinted with their color at
  `PlaneStyle.fillOpacity`, and outlined in that color.
* The text engine of the style (`Style.text`, LaTeX with `pilean-leantex`) sets a label. Its box
  is `offset` pixels from its point in the direction of its placement. The text is centered in
  the box.
* The metadata of an item becomes a `Canvas.Shape.tagged` around its shapes.

## Main definitions

* `Env`, `drawGeom`, `drawItem`, `labelText`, `labelBox`, `geomReaches`, `itemReaches`.
* `Figure`, `Figure.frame`, `Figure.draw` (the outputs are in `PILean.Plane.Render`).
-/

namespace PILean.Plane

open Canvas

/-- What the drawing functions use: the frame and the style. -/
structure Env where
  /-- The map from world to page. -/
  frame : Frame
  /-- The style. Plane figures use its `plane` colors and sizes, `background` and `text`. -/
  style : Style
  deriving Inhabited

/-- True if a character is a direction control or an invisible format character. These are:

* the marks, embeddings, overrides and isolates of bidirectional text (U+061C, U+200E, U+200F,
  U+202A–U+202E, U+2066–U+2069)
* the zero-width characters (U+200B–U+200D, U+2060, U+FEFF)
* the invisible operators U+2061–U+2064
* the soft hyphen U+00AD.
-/
def invisibleChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x061C || n == 0x00AD || (0x200B ≤ n && n ≤ 0x200F) || (0x202A ≤ n && n ≤ 0x202E) ||
    (0x2060 ≤ n && n ≤ 0x2064) || (0x2066 ≤ n && n ≤ 0x2069) || n == 0xFEFF

/-- The text of a label as it is drawn and measured, without `invisibleChar` characters. Such
characters can reorder a label drawn as SVG text, or show as the box of a missing glyph. -/
def labelText (s : String) : String := s.toList.filter (!invisibleChar ·) |> String.ofList

/--  The box of a label relative to the page position of its point (`y` down). It also gives the
offset of the middle of the baseline of the text from the point. The box holds text `size` pixels
high. The text engine of the style measures its width, of `labelText s` (the text as drawn); a
width that is negative is zero (`TextEngine.width`), so the box is never inverted. The box
is `offset` pixels away in the direction of `place`. -/
def labelBox (st : Style) (s : String) (size offset : Float) (place : Placement) : Box × Point :=
  let w := st.text.width (labelText s) size
  let asc := size * st.text.ascent
  let desc := size * st.text.descent
  let d := place.screenDir
  let reach := d.x.abs * w / 2 + d.y.abs * (asc + desc) / 2
  let c : Point := ⟨d.x * (offset + reach), d.y * (offset + reach)⟩
  (⟨c.x - w / 2, c.y - (asc + desc) / 2, c.x + w / 2, c.y + (asc + desc) / 2⟩,
    ⟨c.x, c.y + (asc - desc) / 2⟩)

/-- The angle (radians) of the vector `v` on the page. -/
def angleOf (v : Point) : Float := Float.atan2 v.y v.x

/-- The page points of an arc of the circle with page center `c` and page radius `r`, from world
angle `θ₀` to `θ₁`. The page angles are the world angles negated, because the `y` of the page
points down. -/
def screenArc (c : Point) (r θ₀ θ₁ : Float) : Outline := Outline.arc c r (-θ₀) (-θ₁)

/-- A filled arrowhead with its tip at `tip`, which points along the unit page vector `u`. It is
`len` pixels long and `2 hw` wide at its base. -/
def arrowHead (tip u : Point) (len hw : Float) (c : Rgba) : Shape :=
  let n : Point := ⟨-u.y, u.x⟩
  let base := tip - len * u
  .path ((((Outline.empty.moveTo tip).lineTo (base + hw * n)).lineTo (base - hw * n)).close)
    (some (.solid c))

/-- The unit vector of `v`, or `(1, 0)` for a zero vector. -/
def unitOf (v : Point) : Point :=
  let n := v.norm
  if n > 0 then (1 / n) * v else ⟨1, 0⟩

namespace Env

/-- The plane colors and sizes. -/
def ps (e : Env) : PlaneStyle := e.style.plane

/-- The color of a look. -/
def ink (e : Env) (l : Look) : Rgba := l.tone.resolve e.ps

/-- The stroke width of a look. -/
def width (e : Env) (l : Look) : Float := l.width.getD e.ps.lineWidth

/-- The stroke of a look. -/
def stroke (e : Env) (l : Look) : Line :=
  { ink := e.ink l, width := e.width l, cap := "round", join := "round", dash := l.dash }

/-- The tint of a look: its fill color at its fill opacity. The fill color is its own color,
unless `fill` names another. The fill opacity is that of the style, unless the look has its own.
-/
def tint (e : Env) (l : Look) : Fill :=
  let c := (l.fill.getD l.tone).resolve e.ps
  let a := (max 0 (min 1 (l.fillOpacity.getD e.ps.fillOpacity)) * c.a.toFloat).round.toUInt8
  .solid { c with a }

/-- The outline of a closed shape: its stroke, unless the look leaves it out. -/
def outlineOf (e : Env) (l : Look) : Option Line := if l.outline then some (e.stroke l) else none

/-- The outline of a marker of radius `r` at `q`: a square, a diamond or a cross, or a circle if
not. -/
def markerPath (m : MarkerShape) (q : Point) (r : Float) : Outline :=
  match m with
  | .square => Outline.rect (q.x - r * 0.9) (q.y - r * 0.9) (1.8 * r) (1.8 * r)
  | .diamond => (Outline.polyline #[⟨q.x, q.y - 1.25 * r⟩, ⟨q.x + 1.25 * r, q.y⟩,
      ⟨q.x, q.y + 1.25 * r⟩, ⟨q.x - 1.25 * r, q.y⟩]).close
  | .cross =>
    let k := r * 1.1
    (((Outline.empty.moveTo ⟨q.x - k, q.y - k⟩).lineTo ⟨q.x + k, q.y + k⟩).moveTo
      ⟨q.x - k, q.y + k⟩).lineTo ⟨q.x + k, q.y - k⟩
  | _ => Canvas.circle q r

/-- The marker of a point at a page position: its shape (`Look.marker`) in its color, on a halo
of the background color (`Look.halo`). A ring and a cross are strokes, and the others are fills.
-/
def marker (e : Env) (l : Look) (q : Point) : Array Shape :=
  let r := l.size.getD e.ps.markerRadius
  let ring := e.ps.markerRing
  let c := e.ink l
  let bg := e.style.background
  let w := max 1.5 (r / 2)
  let m := l.marker
  let haloShape : Shape := match m with
    | .dot => .path (markerPath m q (r + ring)) (some (.solid bg)) none 1
    | .ring => .path (markerPath m q (r + w / 2 + ring)) (some (.solid bg)) none 1
    | .cross =>
      .path (markerPath m q r) none (some { ink := bg, width := w + 2 * ring, cap := "round" }) 1
    | _ => .path (markerPath m q r) none (some { ink := bg, width := 2 * ring, join := "round" }) 1
  let body : Shape := match m with
    | .ring => .path (markerPath m q r) none (some { ink := c, width := w }) 1
    | .cross => .path (markerPath m q r) none (some { ink := c, width := w, cap := "round" }) 1
    | _ => .path (markerPath m q r) (some (.solid c)) none 1
  if l.halo then #[haloShape, body] else #[body]

/-- A stroked page path. -/
def strokePath (e : Env) (l : Look) (p : Outline) : Shape := .path p none (some (e.stroke l))

/-- The page segment from `a` to `b` with an arrowhead at `b`: the stroke stops at the base of
the head. The head stops `Look.headGap` pixels short of `b`, when the segment is longer than twice
that. -/
def arrowTo (e : Env) (l : Look) (a b : Point) : Array Shape :=
  let u := unitOf (b - a)
  let len := e.ps.arrowLength
  let b := if l.headGap > 0 && (b - a).norm > 2 * l.headGap then b - l.headGap * u else b
  let shaft := max 0 ((b - a).norm - len * 0.8)
  #[e.strokePath l (Outline.polyline #[a, a + shaft * u]),
    arrowHead b u len e.ps.arrowHalfWidth (e.ink l)]

/-- The polyline through `qs` without the last `d` pixels of its length. The points are in reverse
order, the end of the polyline first, in `qs` and in the result. At least one point is left. -/
def dropLength : List Point → Float → List Point
  | p :: q :: qs, d =>
    let s := (q - p).norm
    if d < s then (p + (d / s) * (q - p)) :: q :: qs else dropLength (q :: qs) (d - s)
  | qs, _ => qs

/-- The page polyline through `qs` with an arrowhead at its last point, `Look.headGap` pixels short
of it. The lengths are along the polyline, and the head points from the place of its base to its
tip. Thus the head of a finely sampled curve follows the curve. When the last segment has room for
the head, the head is that of the segment (`arrowTo`). -/
def polylineTo (e : Env) (l : Look) (qs : Array Point) : Array Shape :=
  let len := e.ps.arrowLength
  match qs.toList.reverse with
  | b :: a :: rest =>
    if (b - a).norm ≥ len + 2 * l.headGap || rest.isEmpty then
      #[e.strokePath l (Outline.polyline qs.pop)] ++ e.arrowTo l a b
    else
      let back := b :: a :: rest
      let tip := (dropLength back l.headGap).headD b
      let base := (dropLength back (l.headGap + len)).headD a
      #[e.strokePath l
          (Outline.polyline (dropLength back (l.headGap + len * 0.8)).reverse.toArray),
        arrowHead tip (unitOf (tip - base)) len e.ps.arrowHalfWidth (e.ink l)]
  | _ => #[]

/-- An arc on the page with center `c` and radius `r` (pixels), from world angle `θ₀` to `θ₁`.
With `head`, it has an arrowhead at `θ₁`, or `Look.headGap` pixels before it. The arc then stops at
the base of the head, and the head points along the direction of the arc there. An arc is at most one turn (`Outline.arc`). Thus a
sweep of more than a full turn is drawn as the full turn that ends at `θ₁`. The head stays on the
end of the arc. -/
def arcShapes (e : Env) (l : Look) (c : Point) (r θ₀ θ₁ : Float) (head : Bool) : Array Shape :=
  let sign : Float := if θ₁ ≥ θ₀ then 1 else -1
  let θ₀ := if (θ₁ - θ₀).abs > 2 * pi then θ₁ - sign * 2 * pi else θ₀
  if !head || r ≤ 0 then #[e.strokePath l (screenArc c r θ₀ θ₁)]
  else
    let len := e.ps.arrowLength
    let θ₁ := θ₁ - sign * l.headGap / r
    let back := min ((θ₁ - θ₀).abs) (len * 0.8 / r)
    let tip : Point := ⟨c.x + r * θ₁.cos, c.y - r * θ₁.sin⟩
    -- the direction of travel on the page at the end: the world tangent `sign (-sin, cos)`,
    -- its `y` negated; the head's axis is the chord from its base on the circle to the tip
    let baseθ := θ₁ - sign * len / r
    let base : Point := ⟨c.x + r * baseθ.cos, c.y - r * baseθ.sin⟩
    #[e.strokePath l (screenArc c r θ₀ (θ₁ - sign * back)),
      arrowHead tip (unitOf (tip - base)) len e.ps.arrowHalfWidth (e.ink l)]

end Env

/-- An arc in world coordinates: its center, radius, and the angles that it goes from and to. -/
abbrev WorldArc := Point × Float × Float × Float

/-- The arcs (world center, radius and angles) that bound the region that two disks make. There
is one array for each closed boundary (see the module docstring). A reversed full circle bounds a
hole.
The result is empty when a center or a radius is not finite, or a radius is not positive.
`Figure.problems` reports such an element. The half angles of the arcs come from `acos` of a
cosine clamped to `[-1, 1]`. Thus disks that touch up to rounding, outside or inside, keep their
arcs (of zero or full width). -/
def regionArcs (op : RegionOp) (c₁ : Point) (r₁ : Float) (c₂ : Point) (r₂ : Float) :
    Array (Array WorldArc) :=
  let full := fun (c : Point) (r : Float) => (#[(c, r, 0, 2 * pi)] : Array WorldArc)
  let hole := fun (c : Point) (r : Float) => (#[(c, r, 2 * pi, 0)] : Array WorldArc)
  let v := c₂ - c₁
  let d := v.norm
  let φ := Float.atan2 v.y v.x
  let clampedAcos := fun (x : Float) => Float.acos (max (-1) (min 1 x))
  if !(c₁.x.isFinite && c₁.y.isFinite && c₂.x.isFinite && c₂.y.isFinite && r₁.isFinite &&
      r₂.isFinite) then #[]
  else if !(r₁ > 0) || !(r₂ > 0) then #[]
  else if d ≥ r₁ + r₂ then
    match op with
    | .intersection => #[]
    | .union => #[full c₁ r₁, full c₂ r₂]
    | .difference => #[full c₁ r₁]
  else if d ≤ (r₁ - r₂).abs then
    match op with
    | .intersection => if r₁ ≤ r₂ then #[full c₁ r₁] else #[full c₂ r₂]
    | .union => if r₁ ≥ r₂ then #[full c₁ r₁] else #[full c₂ r₂]
    | .difference => if r₁ > r₂ then #[full c₁ r₁, hole c₂ r₂] else #[]
  else
    let h₁ := clampedAcos ((d * d + r₁ * r₁ - r₂ * r₂) / (2 * d * r₁))
    let h₂ := clampedAcos ((d * d + r₂ * r₂ - r₁ * r₁) / (2 * d * r₂))
    match op with
    | .intersection => #[#[(c₁, r₁, φ - h₁, φ + h₁), (c₂, r₂, φ + pi - h₂, φ + pi + h₂)]]
    | .union => #[#[(c₁, r₁, φ + h₁, φ + 2 * pi - h₁), (c₂, r₂, φ + pi + h₂, φ + 3 * pi - h₂)]]
    | .difference => #[#[(c₁, r₁, φ + h₁, φ + 2 * pi - h₁), (c₂, r₂, φ + pi + h₂, φ + pi - h₂)]]

/-- The page path of a region of two disks: each boundary its arcs (`Outline.arcTo`, exact circular
arcs), closed. -/
def regionPath (f : Frame) (op : RegionOp) (c₁ : Point) (r₁ : Float) (c₂ : Point) (r₂ : Float) :
    Outline :=
  (regionArcs op c₁ r₁ c₂ r₂).foldl (init := Outline.empty) fun p arcs =>
    let p := match arcs[0]? with
      | some (c, r, θ, _) => p.moveTo (f.toScreen (c + polar r θ))
      | none => p
    (arcs.foldl (fun p (c, r, θ₀, θ₁) => p.arcTo (f.toScreen c) (f.scale * r) (-θ₀) (-θ₁)) p).close

/-- The shapes of an element with a look, drawn through the frame of the environment. The result
is empty for an element with a radius that is zero, negative or not finite (`Geom.radiiOk`). -/
def drawGeom (e : Env) (l : Look) : Geom → Array Shape
  | .point p => e.marker l (e.frame.toScreen p)
  | .segment a b =>
    if l.arrowHead then e.arrowTo l (e.frame.toScreen a) (e.frame.toScreen b)
    else #[e.strokePath l (Outline.polyline #[e.frame.toScreen a, e.frame.toScreen b])]
  | .line a b =>
    match clipLine (e.frame.toScreen a) (e.frame.toScreen b)
        ⟨0, 0, e.frame.width, e.frame.height⟩ with
    | some (p, q) => #[e.strokePath l (Outline.polyline #[p, q])]
    | none => #[]
  | .ray a b =>
    match clipLine (e.frame.toScreen a) (e.frame.toScreen b)
        ⟨0, 0, e.frame.width, e.frame.height⟩ (ray := true) with
    | some (p, q) =>
      if l.arrowHead then e.arrowTo l p q else #[e.strokePath l (Outline.polyline #[p, q])]
    | none => #[]
  | .arrow a b => e.arrowTo l (e.frame.toScreen a) (e.frame.toScreen b)
  | .circle c r =>
    if !radiusOk r then #[] else
    #[e.strokePath l (Canvas.circle (e.frame.toScreen c) (e.frame.scale * r))]
  | .disk c r =>
    if !radiusOk r then #[] else
    #[.path (Canvas.circle (e.frame.toScreen c) (e.frame.scale * r))
      (if l.noFill then none else some (e.tint l)) (e.outlineOf l)]
  | .arc c r θ₀ θ₁ =>
    if !radiusOk r then #[] else
    e.arcShapes l (e.frame.toScreen c) (e.frame.scale * r) θ₀ θ₁ l.arrowHead
  | .sector c r θ₀ θ₁ =>
    if !radiusOk r then #[] else
    let q := e.frame.toScreen c
    let r := e.frame.scale * r
    let p := ((Outline.empty.moveTo q).arcTo q r (-θ₀) (-θ₁)).close
    #[.path p (if l.filled then some (e.tint l) else none) (e.outlineOf l)]
  | .polygon vs =>
    if vs.isEmpty then #[] else
    #[.path (Outline.polyline (vs.map e.frame.toScreen)).close
      (if l.filled then some (e.tint l) else none) (e.outlineOf l)]
  | .polyline vs =>
    if l.arrowHead && vs.size ≥ 2 then
      e.polylineTo l (vs.map e.frame.toScreen)
    else if vs.isEmpty then #[]
    else #[e.strokePath l (Outline.polyline (vs.map e.frame.toScreen))]
  | .angleMark c θ₀ θ₁ radius =>
    if !radius.all radiusOk then #[] else
    e.arcShapes l (e.frame.toScreen c) (radius.getD e.ps.angleRadius) θ₀ θ₁ true
  | .label s p place offset =>
    let size := l.size.getD e.ps.labelSize
    let (_, base) := labelBox e.style s size (offset.getD e.ps.labelOffset) place
    let q := e.frame.toScreen p
    let b := q + base
    let txt := Shape.text (labelText s) b size (e.ink l) .middle (l.weight.getD 1)
    if l.italic then
      -- a slant of about 12°, about the baseline point
      #[.group #[txt] (((Affine.translate b.x b.y).comp { c := -0.21 }).comp
        (Affine.translate (-b.x) (-b.y)))]
    else #[txt]
  | .tick p dir len =>
    let q := e.frame.toScreen p
    let d := unitOf (e.frame.toScreen (p + dir) - q)
    let n : Point := ⟨-d.y, d.x⟩
    let h := len.getD e.ps.tickLength / 2
    #[e.strokePath { l with dash := #[] } (Outline.polyline #[q - h * n, q + h * n])]
  | .disks op c₁ r₁ c₂ r₂ =>
    if !(radiusOk r₁ && radiusOk r₂) then #[] else
    #[.path (regionPath e.frame op c₁ r₁ c₂ r₂) (if l.noFill then none else some (e.tint l))
      (e.outlineOf l)]

/-- An item's shapes: its element's (`drawGeom`) or its items' in order, inside a
`Shape.tagged` when it has metadata. -/
def drawItem (e : Env) : Item → Array Shape
  | .shape g l i => if i.isEmpty then drawGeom e l g else #[.tagged i (.group (drawGeom e l g))]
  | .group xs i =>
    let inner := xs.attach.flatMap fun ⟨x, _⟩ => drawItem e x
    if i.isEmpty then inner else #[.tagged i (.group inner)]

/-- The world points of an angle range of a circle where it reaches farthest along an axis. These
are its ends and the points at the multiples of a quarter turn inside the range. -/
def arcExtremes (c : Point) (r θ₀ θ₁ : Float) : Array Point := Id.run do
  let lo := min θ₀ θ₁
  let hi := max θ₀ θ₁
  let mut out := #[c + polar r θ₀, c + polar r θ₁]
  if hi - lo ≥ 2 * pi then
    return out ++ #[c + polar r 0, c + polar r (pi / 2), c + polar r pi, c + polar r (3 * pi / 2)]
  let k0 := (lo / (pi / 2)).ceil
  for i in [0:5] do
    let a := (k0 + i.toFloat) * (pi / 2)
    if a ≤ hi then out := out.push (c + polar r a)
  return out

/-- The reaches of an element with a look (see `Reach`): what the frame must hold for it to be
seen whole. Lines and rays reach their two given points. -/
def geomReaches (st : Style) (l : Look) : Geom → Array Reach
  | .point p =>
    #[Reach.around p (l.size.getD st.plane.markerRadius + st.plane.markerRing)]
  | .segment a b | .line a b | .ray a b | .arrow a b =>
    let w := max (l.width.getD st.plane.lineWidth / 2) st.plane.arrowHalfWidth
    #[Reach.around a w, Reach.around b w]
  | .circle c r | .disk c r =>
    let w := l.width.getD st.plane.lineWidth / 2
    #[Reach.around ⟨c.x - r, c.y⟩ w, Reach.around ⟨c.x + r, c.y⟩ w,
      Reach.around ⟨c.x, c.y - r⟩ w, Reach.around ⟨c.x, c.y + r⟩ w]
  | .arc c r θ₀ θ₁ =>
    let w := max (l.width.getD st.plane.lineWidth / 2)
      (if l.arrowHead then st.plane.arrowHalfWidth else 0)
    (arcExtremes c r θ₀ θ₁).map (Reach.around · w)
  | .sector c r θ₀ θ₁ =>
    let w := l.width.getD st.plane.lineWidth / 2
    ((arcExtremes c r θ₀ θ₁).push c).map (Reach.around · w)
  | .polygon vs | .polyline vs =>
    let w := max (l.width.getD st.plane.lineWidth / 2)
      (if l.arrowHead then st.plane.arrowHalfWidth else 0)
    vs.map (Reach.around · w)
  | .angleMark c _ _ radius =>
    #[Reach.around c (radius.getD st.plane.angleRadius + st.plane.arrowHalfWidth)]
  | .label s p place offset =>
    let size := l.size.getD st.plane.labelSize
    #[⟨p, (labelBox st s size (offset.getD st.plane.labelOffset) place).1⟩]
  | .tick p _ len => #[Reach.around p (len.getD st.plane.tickLength / 2 + 1)]
  | .disks op c₁ r₁ c₂ r₂ =>
    let w := l.width.getD st.plane.lineWidth / 2
    ((regionArcs op c₁ r₁ c₂ r₂).flatMap fun arcs => arcs.flatMap fun (c, r, θ₀, θ₁) =>
      arcExtremes c r θ₀ θ₁).map (Reach.around · w)

/-- The reaches of an item and of every item in it. -/
def itemReaches (st : Style) : Item → Array Reach
  | .shape g l _ => geomReaches st l g
  | .group xs _ => xs.attach.flatMap fun ⟨x, _⟩ => itemReaches st x

/-- A figure of plane geometry (see the module docstring). -/
structure Figure where
  /-- The items, drawn in order (later ones on top). -/
  items : Array Item
  /-- The width of the page in pixels. -/
  width : Float := 480
  /-- The height of the page in pixels. `none` makes it as tall as the items must have. -/
  height : Option Float := none
  /-- The room in pixels between what is drawn and the edge of the page. -/
  padding : Float := 12
  /-- The world box to show (`y0` is the lowest ordinate). `none` fits the items. -/
  view : Option Box := none
  /-- The style: `plane` colors and sizes, `background`, `text` and `fontFamily`. -/
  style : Style := {}
  /-- Metadata of the whole drawing (its title and description). -/
  info : ShapeInfo := {}
  /-- How the layout checks are applied when the figure is rendered (`PILean.Plane.Check`). -/
  checks : CheckLevel := .warn
  /-- True if SVG output draws text as shapes from the text engine of the style. Then all viewers
  show the lettering that the layout measured. With `false`, the SVG has text in the font family
  of the style, which a browser sets in a font of its own. -/
  textAsShapes : Bool := true
  /-- A second, narrower page width at which the figure is also rendered, for small screens.
  Labels and markers keep their pixel sizes. `none` gives no second width. -/
  narrowWidth : Option Float := none
  deriving Inhabited

namespace Figure

/-- The frame: the items' reaches fitted into the page, or the world box `view` fitted with no
pixel extents. -/
def frame (fig : Figure) : Frame :=
  let reaches := match fig.view with
    | some b => #[Reach.around ⟨b.x0, b.y0⟩ 0, Reach.around ⟨b.x1, b.y1⟩ 0]
    | none => fig.items.flatMap (itemReaches fig.style)
  Frame.fit reaches fig.width fig.height fig.padding

/-- The drawing environment: the frame and the style. -/
def env (fig : Figure) : Env := { frame := fig.frame, style := fig.style }

/-- The background: the page filled with the background color of the style. -/
def background (fig : Figure) : Shape :=
  .path (Canvas.rect 0 0 fig.frame.width fig.frame.height) (some (.solid fig.style.background))

/-- The figure on the canvas: the background, then every item in order, inside the figure's
metadata. -/
def draw (fig : Figure) : Shape :=
  .tagged fig.info (.group (#[fig.background] ++ fig.items.flatMap (drawItem fig.env)))

/-- The page size in whole pixels. -/
def pixelSize (fig : Figure) : Nat × Nat :=
  (fig.frame.width.round.toUInt64.toNat, fig.frame.height.round.toUInt64.toNat)

/-- The drawing is the background and then each item's shapes, in order, inside the figure's
metadata. -/
theorem draw_eq (fig : Figure) :
    fig.draw = .tagged fig.info (.group (#[fig.background] ++
      fig.items.flatMap (drawItem fig.env))) := rfl

end Figure

end PILean.Plane
