/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Outline
import PILean.Picture.Scalar

/-!
# Curves of a drawing, in floating point

What the modules that draw a picture need of an outline on the page: its pieces as Bézier curves,
their lengths, the point and the direction at a length, the part between two lengths, arcs of
circles and ellipses, conics, and rounded corners.

Everything here is floating point. The functions use additions, multiplications, divisions and
square roots only (the directions of a turn come from `FloatField.unit`, a power series): no
function of the mathematics library of the platform is called, so the bits of a result are the same
on every machine.

The page has `y` up in these functions: `left` of a direction is a quarter turn counterclockwise.

## Main definitions

* `Curve.perp`, `Curve.unit`, `Curve.dot`, `Curve.cross`: vectors.
* `Curve.Bez`, `Curve.Sub`, `Curve.subs`: the pieces of an outline, by subpath.
* `Curve.Sub.length`, `Curve.Sub.locate`, `Curve.Sub.pointAt`, `Curve.Sub.cut`: lengths, the point
  and the direction at a length, the part between two lengths.
* `Curve.arcBy`, `Curve.arcToward`, `Curve.circle`, `Curve.ellipse`, `Curve.conic`: arcs and
  conics as Bézier commands.
* `Curve.roundCorners`: the corners between straight pieces made round. `Curve.overRounded` tells
  that they leave too little of a side.
-/

namespace PILean.Picture.Curve

open PILean

/-- The vector turned a quarter turn counterclockwise (`y` up). -/
def perp (p : Point) : Point := ⟨-p.y, p.x⟩

/-- The dot product. -/
def dot (p q : Point) : Float := p.x * q.x + p.y * q.y

/-- The cross product: positive when `q` is counterclockwise of `p`. -/
def cross (p q : Point) : Float := p.x * q.y - p.y * q.x

/-- The unit vector of the direction of `p`; `fallback` for a vector without a direction. -/
def unit (p : Point) (fallback : Point := ⟨1, 0⟩) : Point :=
  let n := p.norm
  if n > 1e-12 && n.isFinite then ⟨p.x / n, p.y / n⟩ else fallback

/-- The vector `v` turned by the unit vector `u = (cos, sin)`. -/
def turn (u : Float × Float) (v : Point) : Point := ⟨u.1 * v.x - u.2 * v.y, u.2 * v.x + u.1 * v.y⟩

/-! ### Pieces -/

/-- A piece of an outline: a Bézier curve with two, three or four control points. -/
structure Bez where
  /-- The control points. -/
  pts : Array Point
  deriving Inhabited, Repr

namespace Bez

/-- The first point. -/
def first (b : Bez) : Point := b.pts[0]?.getD ⟨0, 0⟩

/-- The last point. -/
def last (b : Bez) : Point := b.pts.back?.getD ⟨0, 0⟩

/-- The point at the parameter `t`. -/
def at_ (b : Bez) (t : Float) : Point := Outline.bezierAt b.pts.toList t

/-- The two parts of the piece, cut at the parameter `t` (de Casteljau). -/
def split (b : Bez) (t : Float) : Bez × Bez :=
  match b.pts.toList with
  | [p, q] => let m := p.lerp q t; (⟨#[p, m]⟩, ⟨#[m, q]⟩)
  | [p, c, q] =>
    let a := p.lerp c t
    let d := c.lerp q t
    let m := a.lerp d t
    (⟨#[p, a, m]⟩, ⟨#[m, d, q]⟩)
  | [p, c1, c2, q] =>
    let a := p.lerp c1 t
    let m1 := c1.lerp c2 t
    let d := c2.lerp q t
    let e := a.lerp m1 t
    let f := m1.lerp d t
    let m := e.lerp f t
    (⟨#[p, a, e, m]⟩, ⟨#[m, f, d, q]⟩)
  | _ => (b, b)

/-- The direction of the piece at the parameter `t`, as a unit vector: the derivative, or for a
piece whose derivative is zero there, the direction to a point near it. -/
def dir (b : Bez) (t : Float) : Point :=
  let d : Point := match b.pts.toList with
    | [p, q] => q - p
    | [p, c, q] => ((1 - t) * (c - p)) + (t * (q - c))
    | [p, c1, c2, q] =>
      (((1 - t) * (1 - t)) * (c1 - p)) + ((2 * t * (1 - t)) * (c2 - c1)) + ((t * t) * (q - c2))
    | _ => ⟨0, 0⟩
  if d.norm > 1e-9 then unit d
  else
    let t0 := if t < 0.5 then t else t - 0.01
    unit (b.at_ (t0 + 0.01) - b.at_ t0) (unit (b.last - b.first))

/-- The number of steps of the table of lengths of a piece. -/
def steps (b : Bez) : Nat := if b.pts.size ≤ 2 then 1 else 32

/-- The lengths of the chords from the start of the piece to its points at equal steps of the
parameter, summed: element `i` is the length to the parameter `i / steps`. -/
def table (b : Bez) : Array Float := Id.run do
  let n := b.steps
  -- `UInt64.toFloat` is one instruction; `Nat.toFloat` goes through an exact scaling
  let m := n.toUInt64.toFloat
  let mut out := #[0]
  let mut acc := 0
  let mut prev := b.first
  for i in [1:n + 1] do
    let p := b.at_ (i.toUInt64.toFloat / m)
    acc := acc + (p - prev).norm
    out := out.push acc
    prev := p
  return out

/-- The length of the piece. -/
def length (b : Bez) : Float := b.table.back?.getD 0

/-- The parameter at the length `l` from the start of the piece, by the table of lengths. -/
def paramAt (b : Bez) (l : Float) : Float := Id.run do
  let tb := b.table
  let n := b.steps
  if !(l > 0) then return 0
  for i in [1:n + 1] do
    let hi := tb[i]?.getD 0
    if l ≤ hi then
      let lo := tb[i - 1]?.getD 0
      let f := if hi - lo > 0 then (l - lo) / (hi - lo) else 0
      return ((i - 1).toFloat + f) / n.toFloat
  return 1

/-- The piece in the other direction. -/
def reverse (b : Bez) : Bez := ⟨b.pts.reverse⟩

/-- The command that draws the piece from its first point. -/
def cmd (b : Bez) : Option OutlineCmd :=
  match b.pts.toList with
  | [_, q] => some (.line q)
  | [_, c, q] => some (.quad c q)
  | [_, c1, c2, q] => some (.cubic c1 c2 q)
  | _ => none

end Bez

/-- A subpath: its pieces in order, and whether it is closed. -/
structure Sub where
  /-- The pieces. -/
  pieces : Array Bez
  /-- True if the subpath is closed. -/
  closed : Bool := false
  deriving Inhabited, Repr

/-- The subpaths of an outline. A `close` adds the straight piece back to the start when the
subpath does not end there. A subpath that is one point has no piece and is left out. -/
def subs (o : Outline) : Array Sub := Id.run do
  let mut out : Array Sub := #[]
  let mut cur : Array Bez := #[]
  let mut pos : Point := ⟨0, 0⟩
  let mut start : Point := ⟨0, 0⟩
  for c in o.cmds do
    match c with
    | .move p =>
      if !cur.isEmpty then out := out.push ⟨cur, false⟩
      cur := #[]; pos := p; start := p
    | .line p => cur := cur.push ⟨#[pos, p]⟩; pos := p
    | .quad c1 p => cur := cur.push ⟨#[pos, c1, p]⟩; pos := p
    | .cubic c1 c2 p => cur := cur.push ⟨#[pos, c1, c2, p]⟩; pos := p
    | .close =>
      if (pos - start).norm > 1e-9 then cur := cur.push ⟨#[pos, start]⟩
      if !cur.isEmpty then out := out.push ⟨cur, true⟩
      cur := #[]; pos := start
  if !cur.isEmpty then out := out.push ⟨cur, false⟩
  return out

namespace Sub

/-- The length of the subpath. -/
def length (s : Sub) : Float := s.pieces.foldl (fun acc b => acc + b.length) 0

/-- The piece and the parameter at the length `l` from the start of the subpath (the ends for a
length outside the subpath). -/
def locate (s : Sub) (l : Float) : Nat × Float := Id.run do
  let mut acc := 0
  for i in [0:s.pieces.size] do
    let b := s.pieces[i]?.getD default
    let len := b.length
    if l ≤ acc + len || i + 1 == s.pieces.size then
      return (i, b.paramAt (l - acc))
    acc := acc + len
  return (0, 0)

/-- The point and the unit direction at the length `l` from the start of the subpath. -/
def pointAt (s : Sub) (l : Float) : Point × Point :=
  let (i, t) := s.locate l
  let b := s.pieces[i]?.getD default
  (b.at_ t, b.dir t)

/-- The first point of the subpath. -/
def first (s : Sub) : Point := (s.pieces[0]?.getD default).first

/-- The last point of the subpath. -/
def last (s : Sub) : Point := (s.pieces.back?.getD default).last

/-- The part of the subpath between the lengths `a` and `b` from its start, as an open subpath;
no piece when `a ≥ b`. -/
def cut (s : Sub) (a b : Float) : Sub := Id.run do
  let total := s.length
  let a := max 0 a
  let b := min total b
  if !(a < b) then return ⟨#[], false⟩
  let (i, t) := s.locate a
  let (j, u) := s.locate b
  let mut out : Array Bez := #[]
  for k in [i:j + 1] do
    let bz := s.pieces[k]?.getD default
    let lo := if k == i then t else 0
    let hi := if k == j then u else 1
    if hi > lo then
      -- the part from `lo` to `hi`: cut at `hi`, then cut the first part at `lo / hi`
      let head := if hi < 1 then (bz.split hi).1 else bz
      let part := if lo > 0 then (head.split (lo / hi)).2 else head
      out := out.push part
  return ⟨out, false⟩

/-- The subpath in the other direction. -/
def reverse (s : Sub) : Sub := ⟨s.pieces.reverse.map Bez.reverse, s.closed⟩

/-- The commands of the subpath. -/
def cmds (s : Sub) : Array OutlineCmd :=
  if s.pieces.isEmpty then #[]
  else #[OutlineCmd.move s.first] ++ s.pieces.filterMap Bez.cmd ++
    (if s.closed then #[OutlineCmd.close] else #[])

/-- The points of the subpath as a polyline, with every curve within `tol` of its chords. -/
def polyline (s : Sub) (tol : Float := 0.05) : Array Point :=
  ((Outline.flatten ⟨s.cmds⟩ tol)[0]?.map (·.points)).getD #[]

end Sub

/-- The outline of subpaths. -/
def ofSubs (ss : Array Sub) : Outline := ⟨ss.foldl (fun acc s => acc ++ s.cmds) #[]⟩

/-- The length of each subpath of an outline. -/
def lengths (o : Outline) : Array Float := (subs o).map Sub.length

/-- The parts of the piece `b` whose control points have a box that meets `box`, each with the length
from `start` to it, put after `acc`: halves of halves, `fuel` times, down to parts not longer than
`size`. -/
def Bez.near (box : Box) (size : Float) :
    Nat → Bez → Float → Array (Bez × Float) → Array (Bez × Float)
  | 0, b, start, acc => acc.push (b, start)
  | fuel + 1, b, start, acc =>
    match Box.ofPoints b.pts with
    | none => acc
    | some h =>
      if h.x1 < box.x0 || box.x1 < h.x0 || h.y1 < box.y0 || box.y1 < h.y0 then acc
      else if b.length ≤ size then acc.push (b, start)
      else
        let (p, q) := b.split 0.5
        near box size fuel q (start + p.length) (near box size fuel p start acc)

/-- The parts of the subpath near the box `box`, each as an open subpath with the length from the
start of the subpath to it. Nothing of the subpath inside the box is left out. -/
def Sub.near (s : Sub) (box : Box) : Array (Sub × Float) := Id.run do
  let size := max box.width box.height
  let mut out : Array (Sub × Float) := #[]
  let mut cur : Array Bez := #[]
  let mut start := 0
  let mut stop := 0
  let mut at_ := 0
  for b in s.pieces do
    for (q, l) in b.near box size 48 at_ #[] do
      if !cur.isEmpty && (l - stop).abs ≤ 1e-9 * (1 + l) && (q.first - lastOf cur).norm ≤ size then
        cur := cur.push q
      else
        if !cur.isEmpty then out := out.push (⟨cur, false⟩, start)
        cur := #[q]; start := l
      stop := l + q.length
    at_ := at_ + b.length
  if !cur.isEmpty then out := out.push (⟨cur, false⟩, start)
  return out
where
  /-- The last point of the pieces. -/
  lastOf (ps : Array Bez) : Point := (ps.back?.getD default).last

/-- The point at the fraction `t` of the length of the subpaths together, one after the other in
their order, and the direction of the subpath there; `none` for no subpath. -/
def placeAtLength (ss : Array Sub) (t : Float) : Option (Point × Point) :=
  let total := ss.foldl (fun acc s => acc + s.length) 0
  let rec go : List Sub → Float → Option (Point × Point)
    | [], _ => none
    | [s], l => some (s.pointAt l)
    | s :: s' :: ss, l => if l ≤ s.length then some (s.pointAt l) else go (s' :: ss) (l - s.length)
  go ss.toList (t * total)

/-- The point of `placeAtLength`. -/
def pointAtLength (ss : Array Sub) (t : Float) : Option Point :=
  (placeAtLength ss t).map (·.1)

/-! ### Arcs and conics -/

/-- The most turns of an arc that are drawn. -/
def maxTurns : Nat := 256

/-- The cubic pieces of the arc that turns the point `a` about `c` by the turn `t`
(counterclockwise for a positive turn; `y` up), from `a`: at most a quarter turn each. An arc
through more than a full turn goes round again, so it ends where the turn takes `a`. Of a turn
above `maxTurns` turns, the whole turns above them are left out. -/
def arcBy (c a : Point) (t : Turn) : Array OutlineCmd := Id.run do
  let t : Turn :=
    if t > maxTurns then t - (t.floor - maxTurns : Int)
    else if t < -maxTurns then t + ((-t).floor - maxTurns : Int)
    else t
  if t == 0 then return #[]
  let n := (t.abs * 4).ceil.toNat
  let step : Turn := t / n
  let u := FloatField.unit step
  let q := FloatField.unit (step / 4)
  let k := 4 / 3 * (q.2 / q.1)
  let mut r := a - c
  let mut out := #[]
  for i in [0:n] do
    let r' := if i + 1 == n then turn (FloatField.unit t) (a - c) else turn u r
    out := out.push (OutlineCmd.cubic (c + r + (k * perp r)) (c + r' - (k * perp r')) (c + r'))
    r := r'
  return out

/-- The cubic pieces of the arc of the circle about `c` from the point `a` to the ray toward
`to`, counterclockwise when `ccw` (`y` up), and its end point. The angle is found from the two
directions with square roots only. An arc from a ray to itself is empty. -/
def arcToward (c a to : Point) (ccw : Bool := true) : Array OutlineCmd × Point := Id.run do
  let r0 := a - c
  let rad := r0.norm
  if !(rad > 1e-12) then return (#[], a)
  -- a clockwise arc is the mirror image of a counterclockwise arc
  let flip := fun (p : Point) => if ccw then p else (⟨p.x, -p.y⟩ : Point)
  let ua := unit (flip r0)
  let ub := unit (flip (to - c)) ua
  let cs := dot ua ub
  let sn := cross ua ub
  let quarters : Nat :=
    if sn ≥ 0 && cs > 0 then 0 else if sn > 0 && cs ≤ 0 then 1
    else if sn ≤ 0 && cs < 0 then 2 else 3
  if quarters == 0 && sn.abs < 1e-12 then return (#[], a)
  let kq := 4 / 3 * 0.41421356237309503
  let emit := fun (u v : Point) (k : Float) =>
    OutlineCmd.cubic (c + flip (rad * (u + (k * perp u)))) (c + flip (rad * (v - (k * perp v))))
      (c + flip (rad * v))
  let mut u := ua
  let mut out := #[]
  for _ in [0:quarters] do
    let v := perp u
    out := out.push (emit u v kq)
    u := v
  let c0 := max (-1) (min 1 (dot u ub))
  if c0 < 1 - 1e-14 then
    let ch := ((1 + c0) / 2).sqrt
    let sh := ((1 - c0) / 2).sqrt
    out := out.push (emit u ub (4 / 3 * (sh / (1 + ch))))
  return (out, c + flip (rad * ub))

/-- The closed circle about `c` through `a`, from `a`, counterclockwise when `ccw` (`y` up). -/
def circle (c a : Point) (ccw : Bool := true) : Array OutlineCmd :=
  let k := 4 / 3 * 0.41421356237309503
  let step := fun (p : Point) => if ccw then perp p else (⟨0, 0⟩ : Point) - perp p
  let r0 := a - c
  let r1 := step r0
  let r2 := step r1
  let r3 := step r2
  let piece := fun (u v : Point) =>
    OutlineCmd.cubic (c + u + (k * step u)) (c + v - (k * step v)) (c + v)
  #[.move a, piece r0 r1, piece r1 r2, piece r2 r3, piece r3 r0, .close]

/-- The closed ellipse about `c` with the conjugate radii to `a` and to `b`, from `a` toward
`b`. -/
def ellipse (c a b : Point) : Array OutlineCmd :=
  let k := 4 / 3 * 0.41421356237309503
  let u := a - c
  let v := b - c
  let n := fun (p : Point) => (⟨0, 0⟩ : Point) - p
  let piece := fun (p q : Point) =>
    OutlineCmd.cubic (c + p + (k * q)) (c + q + (k * p)) (c + q)
  #[.move a, piece u v, piece v (n u), piece (n u) (n v), piece (n v) u, .close]

/-- The quadratic pieces of the conic from `a` with the control point `c` and the weight `w` to
`b`: the conic is cut in two at its middle `depth` times, and each part, whose weight is then
near one, is drawn as a quadratic curve. A weight that is not positive gives the chord. -/
def conic (a c b : Point) (w : Float) (depth : Nat := 3) : Array OutlineCmd :=
  if !(w > 0) || !w.isFinite then #[.line b]
  else go depth a c b w
where
  /-- The pieces of one part. -/
  go : Nat → Point → Point → Point → Float → Array OutlineCmd
    | 0, _, c, b, _ => #[.quad c b]
    | d + 1, a, c, b, w =>
      let k := 1 / (1 + w)
      let q := k * (a + (w * c))
      let r := k * ((w * c) + b)
      let m := q.mid r
      let w' := ((1 + w) / 2).sqrt
      go d a q m w' ++ go d m r b w'

/-! ### Rounded corners -/

/-- The outline with each corner between two straight pieces made round, by a quadratic curve
that starts and ends at the distance `r` from the corner (less on a short piece). -/
def roundCorners (o : Outline) (r : Float) : Outline := Id.run do
  if !(r > 0) then return o
  let mut out : Array Sub := #[]
  for s in subs o do
    let n := s.pieces.size
    let straight := fun (i : Nat) => ((s.pieces[i]?.map (·.pts.size == 2)).getD false)
    let cutAt := fun (i : Nat) =>
      min r ((s.pieces[i]?.getD default).length / 2)
    let mut ps : Array Bez := #[]
    for i in [0:n] do
      let b := s.pieces[i]?.getD default
      if !straight i then ps := ps.push b
      else
        let prev := if i == 0 then (if s.closed then n - 1 else n) else i - 1
        let next := if i + 1 == n then (if s.closed then 0 else n) else i + 1
        let d := unit (b.last - b.first)
        let a := if prev < n && straight prev then b.first + (cutAt i * d) else b.first
        let e := if next < n && straight next then b.last - (cutAt i * d) else b.last
        ps := ps.push ⟨#[a, e]⟩
        if next < n && straight next then
          let nb := s.pieces[next]?.getD default
          let nd := unit (nb.last - nb.first)
          ps := ps.push ⟨#[e, b.last, nb.first + (cutAt next * nd)]⟩
    -- a closed subpath starts after its first corner
    out := out.push ⟨ps, s.closed⟩
  return ofSubs out

/-- True if `roundCorners o r` leaves less than the part `least` of a straight piece between two
corners: a piece whose neighbors are both straight and that is shorter than `2 * r / (1 - least)`.
-/
def overRounded (o : Outline) (r least : Float) : Bool :=
  r > 0 && (subs o).any fun s =>
    let n := s.pieces.size
    let straight := fun (i : Nat) => ((s.pieces[i]?.map (·.pts.size == 2)).getD false)
    (List.range n).any fun i =>
      let prev := if i == 0 then (if s.closed then n - 1 else n) else i - 1
      let next := if i + 1 == n then (if s.closed then 0 else n) else i + 1
      let len := (s.pieces[i]?.getD default).length
      straight prev && straight i && straight next && len > 1e-9 &&
        len * (1 - least) < 2 * r * (1 - 1e-9)

end PILean.Picture.Curve
