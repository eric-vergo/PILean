/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Outline

/-!
# Strokes

A stroke of a path as polygons to fill. The stroke's outline is the union of one rectangle per
segment, a join at every corner and a cap at each open end. All are wound the same way, so that
their fill with the non-zero rule gives the stroke without seams.

* These features, as SVG and PostScript define them:

  * **width**
  * **caps**: butt, round, square
  * **joins**: miter with a miter limit (bevel above the limit, as SVG does), round, bevel
  * **dashes**: lengths alternately on and off, repeated, started `dashOffset` into the pattern.
* **Curves** are flattened first by `Outline.flatten` with the stroke's tolerance (the deviation of
  the flattened curve from the true one, in pixels).
* **Hairlines on pixel centers**: `crisp` puts a coordinate on the nearest pixel center. Thus a
  one-pixel horizontal or vertical line covers one row or column of pixels exactly.

## Main definitions

* `Cap`, `Join`, `Stroke`.
* `strokePolygons`: a path's stroke as closed polygons.
* `dashPolyline`: a polyline cut by a dash pattern.
* `crisp`.
-/

namespace PILean.Raster

/-- How an open subpath ends. -/
inductive Cap where
  /-- At the end point. -/
  | butt
  /-- A half disc. -/
  | round
  /-- Half a width beyond the end point. -/
  | square
  deriving BEq, Inhabited, Repr

/-- How segments meet. -/
inductive Join where
  /-- Extended edges meeting at a point, within the miter limit, else beveled. -/
  | miter
  /-- A disc. -/
  | round
  /-- The outer corners joined by a straight line. -/
  | bevel
  deriving BEq, Inhabited, Repr

/-- A stroke's style. -/
structure Stroke where
  /-- The width. -/
  width : Float := 1
  /-- The caps. -/
  cap : Cap := .butt
  /-- The joins. -/
  join : Join := .miter
  /-- The miter limit: the most the miter length can be, in widths (SVG's default, 4). -/
  miterLimit : Float := 4
  /-- The dash pattern (empty: solid). -/
  dash : Array Float := #[]
  /-- Where in the dash pattern the stroke starts. -/
  dashOffset : Float := 0
  /-- The flattening tolerance, in pixels. -/
  tolerance : Float := 0.1
  deriving Inhabited, Repr

/-- The nearest pixel center of a coordinate (`⌊v⌋ + ½`). -/
def crisp (v : Float) : Float := v.floor + 0.5

/-- The most polygon points a stroke can produce. -/
def maxStrokePoints : Nat := 4000000

/-- Twice the signed area of a polygon. -/
def signedArea2 (ps : Array Point) : Float := Id.run do
  let mut s := 0
  for i in [0:ps.size] do
    let p := ps[i]?.getD ⟨0, 0⟩
    let q := ps[(i + 1) % ps.size]?.getD ⟨0, 0⟩
    s := s + (p.x * q.y - q.x * p.y)
  return s

/-- The polygon wound positively (reversed if its signed area is negative). -/
def orient (ps : Array Point) : Array Point := if signedArea2 ps < 0 then ps.reverse else ps

/-- A disc of radius `r` as a polygon within `tol` of the circle, with the disc's area. -/
def disc (c : Point) (r tol : Float) : Array Point := Id.run do
  if r ≤ 0 then return #[]
  let tol := max tol 0.01
  let ratio := max (-1) (min 1 (1 - tol / r))
  let step := 2 * Float.acos ratio
  let n : Nat := max 8 (min 1024 (if step > 0 then (6.283185307179586 / step).ceil.toUInt64.toNat
    else 1024))
  -- vertices on a slightly larger circle, so that the polygon has the disc's area
  let a := 6.283185307179586 / n.toFloat
  let r := r * (a / Float.sin a).sqrt
  return (Array.range n).map fun i =>
    let t := a * i.toFloat
    ⟨c.x + r * Float.cos t, c.y + r * Float.sin t⟩

/-- The sector of the disc of radius `r` about `c` from angle `a0` through `sweep` radians
(positive or negative). It is a polygon from the center, within `tol` of the arc and with the
sector's area. -/
def sector (c : Point) (r a0 sweep tol : Float) : Array Point := Id.run do
  if r ≤ 0 || sweep == 0 || sweep.isNaN then return #[]
  let tol := max tol 0.01
  let step := 2 * Float.acos (max (-1) (min 1 (1 - tol / r)))
  let n : Nat := max 2 (min 1024 (if step > 0 then (sweep.abs / step).ceil.toUInt64.toNat
    else 1024))
  let a := sweep / n.toFloat
  -- the arc's vertices on a slightly larger circle, so that the sector keeps its area
  let r' := r * (a.abs / Float.sin a.abs).sqrt
  let arc := (Array.range (n + 1)).map fun i =>
    let t := a0 + a * i.toFloat
    -- the end points stay on the true circle, where the sector meets its neighbours
    let rr := if i == 0 || i == n then r else r'
    (⟨c.x + rr * Float.cos t, c.y + rr * Float.sin t⟩ : Point)
  return #[c] ++ arc

/-- The angle of a vector. -/
def angleOf (v : Point) : Float := Float.atan2 v.y v.x

/-- The unit vector of `d`, or `none` for a zero vector. -/
def unit? (d : Point) : Option Point :=
  let n := d.norm
  if n == 0 || n.isNaN then none else some ⟨d.x / n, d.y / n⟩

/-- The pieces of the stroke of one polyline (see the module docstring). -/
def polylinePieces (st : Stroke) (pts : Array Point) (closed : Bool) : Array (Array Point) :=
  Id.run do
  -- drop repeated points
  let pts := pts.foldl (init := #[]) fun acc p =>
    if acc.back? == some p then acc else acc.push p
  let pts := if closed && pts.size > 1 && pts.back? == pts[0]? then pts.pop else pts
  let hw := st.width / 2
  if hw ≤ 0 || hw.isNaN then return #[]
  let mut out : Array (Array Point) := #[]
  if pts.size == 1 then
    -- a dot: drawn by round and square caps only
    let p := pts[0]?.getD ⟨0, 0⟩
    match st.cap with
    | .round => return #[disc p hw st.tolerance]
    | .square => return #[#[⟨p.x - hw, p.y - hw⟩, ⟨p.x + hw, p.y - hw⟩, ⟨p.x + hw, p.y + hw⟩,
        ⟨p.x - hw, p.y + hw⟩]]
    | .butt => return #[]
  let n := pts.size
  let segs := if closed then n else n - 1
  for i in [0:segs] do
    let p := pts[i]?.getD ⟨0, 0⟩
    let q := pts[(i + 1) % n]?.getD ⟨0, 0⟩
    let some u := unit? (q - p) | continue
    let nv : Point := ⟨-u.y * hw, u.x * hw⟩
    -- square caps lengthen the first and last segments of an open polyline
    let ext := fun (first : Bool) =>
      if !closed && st.cap == .square && ((first && i == 0) || (!first && i + 1 == segs)) then
        hw else 0
    let p' := p - ext true * u
    let q' := q + ext false * u
    out := out.push (orient #[p' + nv, q' + nv, q' - nv, p' - nv])
  -- joins
  let corners := if closed then (List.range n).toArray else (List.range' 1 (n - 2)).toArray
  for i in corners do
    let p := pts[(i + n - 1) % n]?.getD ⟨0, 0⟩
    let c := pts[i]?.getD ⟨0, 0⟩
    let q := pts[(i + 1) % n]?.getD ⟨0, 0⟩
    let (some u1, some u2) := (unit? (c - p), unit? (q - c)) | continue
    let cross := u1.x * u2.y - u1.y * u2.x
    if cross == 0 && u1.x * u2.x + u1.y * u2.y > 0 then continue
    match st.join with
    | .round =>
      -- the sector between the two segments' outer edges, outside both rectangles
      let s : Float := if cross > 0 then -1 else 1
      let n1 : Point := (s * hw) * (⟨-u1.y, u1.x⟩ : Point)
      let n2 : Point := (s * hw) * (⟨-u2.y, u2.x⟩ : Point)
      let a0 := angleOf n1
      let d := angleOf n2 - a0
      let pi := 3.141592653589793
      let d := if d > pi then d - 2 * pi else if d < -pi then d + 2 * pi else d
      out := out.push (orient (sector c hw a0 d st.tolerance))
    | j =>
      -- the outer side: left of the travel for a right turn, and so on
      let s : Float := if cross > 0 then -1 else 1
      let a := c + (s * hw) * (⟨-u1.y, u1.x⟩ : Point)
      let b := c + (s * hw) * (⟨-u2.y, u2.x⟩ : Point)
      let cosT := -(u1.x * u2.x + u1.y * u2.y)
      -- the miter length over the width is 1 / sin(θ/2), θ the angle between the segments
      let sinHalf := ((1 - cosT) / 2).sqrt
      if j == .miter && sinHalf > 0 && 1 / sinHalf ≤ st.miterLimit then
        let bis := unit? ((a - c) + (b - c))
        match bis with
        | some v =>
          let tip := c + (hw / sinHalf) * v
          out := out.push (orient #[c, a, tip, b])
        | none => out := out.push (orient #[c, a, b])
      else out := out.push (orient #[c, a, b])
  -- round caps
  -- half discs beyond the ends, meeting the end segments' rectangles along their ends
  if !closed && st.cap == .round then
    let pi := 3.141592653589793
    let p0 := pts[0]?.getD ⟨0, 0⟩
    let p1 := pts[1]?.getD p0
    let q := pts.back?.getD ⟨0, 0⟩
    let q0 := pts[pts.size - 2]?.getD q
    if let some u := unit? (p1 - p0) then
      out := out.push (orient (sector p0 hw (angleOf ⟨-u.y, u.x⟩) pi st.tolerance))
    if let some u := unit? (q - q0) then
      out := out.push (orient (sector q hw (angleOf ⟨u.y, -u.x⟩) pi st.tolerance))
  return out

/-- A polyline cut by a dash pattern that starts `offset` into it: the pieces drawn, open. An
empty, negative or all-zero pattern draws the whole polyline. -/
def dashPolyline (pts : Array Point) (closed : Bool) (pattern : Array Float) (offset : Float) :
    Array (Array Point) := Id.run do
  let total := pattern.foldl (· + ·) 0
  if pattern.isEmpty || total ≤ 0 || pattern.any (fun d => d < 0 || d.isNaN) then
    return #[if closed then pts.push (pts[0]?.getD ⟨0, 0⟩) else pts]
  let pts := if closed then pts.push (pts[0]?.getD ⟨0, 0⟩) else pts
  -- the position in the pattern
  let off := offset - total * (offset / total).floor
  let mut idx := 0
  let mut left := pattern[0]?.getD 0
  let mut skip := off
  for _ in [0:pattern.size * 2 + 2] do
    if skip < left then break
    skip := skip - left
    idx := (idx + 1) % pattern.size
    left := pattern[idx]?.getD 0
  left := left - skip
  let mut on := idx % 2 == 0
  let mut out : Array (Array Point) := #[]
  let mut cur : Array Point := if on then #[pts[0]?.getD ⟨0, 0⟩] else #[]
  let mut pieces := 0
  for i in [0:pts.size - 1] do
    let mut p := pts[i]?.getD ⟨0, 0⟩
    let q := pts[i + 1]?.getD ⟨0, 0⟩
    let mut segLeft := (q - p).norm
    for _ in [0:100000] do
      if segLeft ≤ left then
        left := left - segLeft
        if on then cur := cur.push q
        break
      -- the dash or gap ends inside this segment
      let t := left / segLeft
      let m := p + t * (q - p)
      if on then
        out := out.push (cur.push m); cur := #[]
      else cur := #[m]
      pieces := pieces + 1
      segLeft := segLeft - left
      p := m
      on := !on
      idx := (idx + 1) % pattern.size
      left := pattern[idx]?.getD 0
    if pieces > maxStrokePoints then break
  if on && cur.size > 1 then out := out.push cur
  return out

/-- A path's stroke as closed polygons, every one wound positively. Their non-zero fill is the
stroke. -/
def strokePolygons (path : Outline) (st : Stroke) : Array (Array Point) := Id.run do
  let mut out := #[]
  let mut count := 0
  for pl in path.flatten st.tolerance do
    let pieces := if st.dash.isEmpty then #[(pl.points, pl.closed)]
      else (dashPolyline pl.points pl.closed st.dash st.dashOffset).map (·, false)
    for (pts, closed) in pieces do
      for poly in polylinePieces st pts closed do
        count := count + poly.size
        if count > maxStrokePoints then return out
        out := out.push poly
  return out

end PILean.Raster
