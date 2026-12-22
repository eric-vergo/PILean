/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Curve
import PILean.Picture.Region

/-!
# The matching of two outlines

`Morph.match? : Region → Region → Option Pair` gives, for two outlines that can differ in everything
(the number of pieces and of subpaths, their kinds, closed or open, with holes or without), two
outlines with the same commands: the first draws what the first outline draws, the second what the
second outline draws. A number for each control point between the two (`Pair.at`) is then a shape
between the two outlines, and the `d` attributes of the two (`Svg.pathData`) can be interpolated by
a browser. The matching is a pure function, so the baked frames and an animated file have the same
shapes between the ends.

Everything here is floating point, and no theorem speaks about it: the shapes between two
outlines are an illustration. As in `PILean.Picture.Curve`, no function of the mathematics library
of the platform is called.

## The matching

1. **Contours.** Each outline is cut into its contours, each a list of lines and cubic curves with
   their lengths. A contour is known by its points at 64 equal steps of its length.
2. **Units.** With a fill, a unit is an outer contour with its holes; the holes are found by the
   winding number, and every outer contour is turned counterclockwise and every hole clockwise, so
   that one outline between the two is filled by the non-zero rule. When there are several contours,
   the open ones are closed, as a fill closes them. The units are then tested at points beside every
   side of the contours (`fillsAs`): where they do not fill what the outline fills, as when contours
   of opposite directions overlap or lie on each other, both outlines are paired under the even-odd
   rule, or the outline is first made simple (`Region.combine?`). Without a fill every contour is a
   unit.
3. **Pairs of units.** Units of one kind are paired by their places and their sizes, relative to
   the two whole outlines. When one outline has more units, the others of its units are paired with
   copies of the nearest units of the other outline: one square splits into two circles. A hole
   without a partner closes to a point inside the other contour. An outline that is only points
   (`dots`) takes each contour of the other to the nearest of them.
4. **Starts and directions.** The start of a closed contour is chosen so that the points of the two
   contours, each relative to its own box, are near each other all the way round: the shape between
   them does not twist. Of two open contours, one can be read backward. A closed contour that is
   paired with an open one is cut away from its corners.
5. **Corners.** A monotone alignment of the corners and of the other ends of pieces
   (`align`) puts corner on corner where the two contours have near ones; between two such points
   the correspondence is by length. Each contour is cut at the image of every end of a piece of the
   other, which does not change what it draws, so the two have the same number of pieces.

Two outlines with the same commands that are images of each other under a translation and a
scaling (`similar?`), as two sizes of one glyph are, are paired as they are.

The start of a contour is where the dashes of a line start. `Pair.startedAs` gives a pair the starts
and the directions of one of the two given outlines, for a dashed line that ends as it is given.

The matching of two outlines depends on nothing else, so it is made once: a caller that draws many
pictures of one change keeps the matchings in a `Table` and reads them through `matched?`. The work
of a matching grows as the number of pieces and as the square of the number of units.

## Main definitions

* `Region`, `Pair`: an outline with how it is filled, and two outlines with the same commands.
* `Pair.at`: the outline between the two, by straight lines or by arcs (`arcPoint`).
  `Pair.carriedAt`: the same with only the center of the outline on an arc.
* `Contour`, `contours`, `align`, `join`: the steps above.
* `similar?`, `match?`: the matching.
* `Pair.startedAs`: the pair with other starts. `Table`, `matched?`: matchings that are kept.
-/

namespace PILean.Morph

open PILean Picture

/-! ### Pairs -/

/-- An outline to match: with a fill, the rule that fills it. -/
structure Region where
  /-- The outline. -/
  outline : Outline
  /-- True if the outline is filled: its holes are then kept holes. -/
  filled : Bool := true
  /-- The rule of the fill. -/
  rule : Raster.FillRule := .nonZero
  /-- True if a closed contour that goes to an open one is cut open at its own start, and not where
  it corresponds best: the dashes of a line start there. -/
  cutAtStart : Bool := false
  deriving BEq, Inhabited

/-- Two outlines with the same commands. -/
structure Pair where
  /-- The outline at the start. -/
  src : Outline
  /-- The outline at the end, with the commands of `src` at other points. -/
  dst : Outline
  /-- The rule that fills `src`, `dst` and the outlines between them. -/
  rule : Raster.FillRule := .nonZero
  /-- True if the two outlines are those of the fills only: open subpaths are closed in them, or
  parts that cross are joined. A line of the two shapes is then matched by itself. -/
  fillOnly : Bool := false
  deriving BEq, Inhabited

/-- The fraction `p` of the way from `a` to `b` on the arc of `turn` of a full turn that goes from
`a` to `b`, counterclockwise for a positive turn (`y` up). Without a turn, and for a turn that is
a whole number of full turns, the way is straight. -/
def arcPoint (p : Rat) (turn : Turn) : Point → Point → Point :=
  let t := toFloat p
  if turn.den == 1 then fun a b => a.lerp b t
  else
    let h := FloatField.unit (turn / 2)
    let u := FloatField.unit (turn * p)
    -- the center is on the bisector of the two points, at `cot (turn / 2) / 2` of their distance
    let k := h.1 / (2 * h.2)
    fun a b =>
      if a.x == b.x && a.y == b.y then a
      else
        let c := a.mid b + (k * Curve.perp (b - a))
        c + Curve.turn u (a - c)
where
  /-- A rational number as a floating-point number. -/
  toFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- The two commands, of one kind, as one, with the function `f` applied to each two of their
points; the first command when they are not of one kind. -/
def zipCmd (f : Point → Point → Point) : OutlineCmd → OutlineCmd → OutlineCmd
  | .move p, .move q => .move (f p q)
  | .line p, .line q => .line (f p q)
  | .quad c p, .quad d q => .quad (f c d) (f p q)
  | .cubic c₁ c₂ p, .cubic d₁ d₂ q => .cubic (f c₁ d₁) (f c₂ d₂) (f p q)
  | c, _ => c

/-- True if the two commands are of one kind. -/
def sameKind : OutlineCmd → OutlineCmd → Bool
  | .move _, .move _ | .line _, .line _ | .quad .., .quad .. | .cubic .., .cubic ..
  | .close, .close => true
  | _, _ => false

/-- True if the two outlines have the same commands, at any points. -/
def compatible (a b : Outline) : Bool :=
  a.cmds.size == b.cmds.size && (a.cmds.zip b.cmds).all fun (c, d) => sameKind c d

/-- The outline at the fraction `p` of the way from `src` to `dst`. Each control point goes along
a straight line, or along an arc of `turn` of a full turn (`arcPoint`). It is `src` at 0 and `dst`
at 1. A fraction outside `[0, 1]` goes on beyond the end. -/
def Pair.at (m : Pair) (p : Rat) (turn : Turn := 0) : Outline :=
  if p == 0 then m.src else if p == 1 then m.dst
  else
    let f := arcPoint p turn
    ⟨m.src.cmds.zipWith (zipCmd f) m.dst.cmds⟩

/-- The outline at the fraction `p` of the way from `src` to `dst`, with the center of its box on an
arc of `turn` of a full turn and its points straight around the center: it does not turn on the
way. -/
def Pair.carriedAt (m : Pair) (p : Rat) (turn : Turn) : Outline :=
  if turn.den == 1 || p == 0 || p == 1 then m.at p
  else match m.src.controlBounds, m.dst.controlBounds with
    | some a, some b =>
      let c : Point := ⟨(a.x0 + a.x1) / 2, (a.y0 + a.y1) / 2⟩
      let d : Point := ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩
      let v := arcPoint p turn c d - arcPoint p 0 c d
      (m.at p).transform (Affine.translate v.x v.y)
    | _, _ => m.at p

/-! ### Contours -/

/-- A line or a cubic curve of a contour, with the lengths from its start to its points at equal
steps of the parameter. -/
structure Piece where
  /-- The start. -/
  p₀ : Point
  /-- The first control point (a third of the way, for a line). -/
  p₁ : Point
  /-- The second control point (two thirds of the way, for a line). -/
  p₂ : Point
  /-- The end. -/
  p₃ : Point
  /-- True for a line. -/
  straight : Bool
  /-- The lengths. -/
  table : Array Float
  deriving Inhabited

namespace Piece

/-- The number of steps of the table of lengths of a curve. -/
def steps : Nat := 16

/-- The point of the cubic curve with these control points at the parameter `t`. -/
def eval (p₀ p₁ p₂ p₃ : Point) (t : Float) : Point :=
  let s := 1 - t
  let a := s * s * s
  let b := 3 * s * s * t
  let c := 3 * s * t * t
  let d := t * t * t
  ⟨a * p₀.x + b * p₁.x + c * p₂.x + d * p₃.x, a * p₀.y + b * p₁.y + c * p₂.y + d * p₃.y⟩

/-- The curve with these control points. -/
def ofCubic (p₀ p₁ p₂ p₃ : Point) : Piece := Id.run do
  let mut table := #[0.0]
  let mut acc := 0.0
  let mut prev := p₀
  for i in [1:steps + 1] do
    let q := eval p₀ p₁ p₂ p₃ (i.toFloat / steps.toFloat)
    acc := acc + (q - prev).norm
    table := table.push acc
    prev := q
  return ⟨p₀, p₁, p₂, p₃, false, table⟩

/-- The line from `a` to `b`. -/
def ofLine (a b : Point) : Piece :=
  ⟨a, a.lerp b (1 / 3), a.lerp b (2 / 3), b, true, #[0, (b - a).norm]⟩

/-- The piece of a piece of `Curve.subs`: a quadratic curve is written as a cubic one. -/
def ofBez (b : Curve.Bez) : Piece :=
  match b.pts.toList with
  | [p, c, q] => ofCubic p (p.lerp c (2 / 3)) (q.lerp c (2 / 3)) q
  | [p, c₁, c₂, q] => ofCubic p c₁ c₂ q
  | _ => ofLine b.first b.last

/-- The length. -/
def length (b : Piece) : Float := b.table.back?.getD 0

/-- The point at the parameter `t`. -/
def at_ (b : Piece) (t : Float) : Point :=
  if b.straight then b.p₀.lerp b.p₃ t else eval b.p₀ b.p₁ b.p₂ b.p₃ t

/-- The parameter at the length `l` from the start. -/
def paramAt (b : Piece) (l : Float) : Float := Id.run do
  if !(l > 0) then return 0
  if b.straight then return min 1 (l / b.length)
  for i in [1:b.table.size] do
    let hi := b.table[i]!
    if l ≤ hi then
      let lo := b.table[i - 1]!
      let f := if hi > lo then (l - lo) / (hi - lo) else 0
      return ((i - 1).toFloat + f) / steps.toFloat
  return 1

/-- The unit direction at the start. -/
def startDir (b : Piece) : Point :=
  let far (p : Point) : Bool := (p - b.p₀).norm > 1e-6 * b.length
  Curve.unit ((if far b.p₁ then b.p₁ else if far b.p₂ then b.p₂ else b.p₃) - b.p₀)

/-- The unit direction at the end. -/
def endDir (b : Piece) : Point :=
  let far (p : Point) : Bool := (b.p₃ - p).norm > 1e-6 * b.length
  Curve.unit (b.p₃ - (if far b.p₂ then b.p₂ else if far b.p₁ then b.p₁ else b.p₀))

/-- The part of the piece from the parameter `t` to the parameter `u`. The ends of the piece are
kept as they are. -/
def cut (b : Piece) (t u : Float) : Piece :=
  if t ≤ 0 && u ≥ 1 then b
  else if b.straight then
    ofLine (if t ≤ 0 then b.p₀ else b.at_ t) (if u ≥ 1 then b.p₃ else b.at_ u)
  else
    let bz : Curve.Bez := ⟨#[b.p₀, b.p₁, b.p₂, b.p₃]⟩
    let head := if u ≥ 1 then bz else (bz.split u).1
    let part := if t ≤ 0 then head else (head.split (t / (if u ≥ 1 then 1 else u))).2
    match part.pts.toList with
    | [p, c₁, c₂, q] => ofCubic p c₁ c₂ q
    | _ => b

/-- The piece in the other direction. -/
def reverse (b : Piece) : Piece :=
  if b.straight then ofLine b.p₃ b.p₀ else ofCubic b.p₃ b.p₂ b.p₁ b.p₀

end Piece

/-- The number of points at equal steps of the length by which a contour is known. -/
def sampleCount : Nat := 64

/-- A contour: its pieces, none of length zero, and the fraction of the length at which each one
ends. -/
structure Contour where
  /-- The pieces. -/
  pieces : Array Piece
  /-- True if the contour is closed. -/
  closed : Bool
  /-- The fractions: 0, then the end of each piece; the last one is 1. -/
  knots : Array Float
  /-- The points at the fractions `i / sampleCount` of the length, for `i` below `sampleCount`
  (and at the end, for an open contour). -/
  samples : Array Point
  deriving Inhabited

namespace Contour

/-- The piece and the parameter at the fraction `s` of the length. -/
def locate (pieces : Array Piece) (knots : Array Float) (s : Float) : Nat × Float := Id.run do
  let mut lo := 0
  let mut hi := pieces.size - 1
  -- the first piece that ends at `s` or after it
  for _ in [0:32] do
    if lo ≥ hi then break
    let m := (lo + hi) / 2
    if knots[m + 1]! ≥ s then hi := m else lo := m + 1
  let a := knots[lo]!
  let b := knots[lo + 1]!
  let pc := pieces[lo]!
  let f := if b > a then max 0 (min 1 ((s - a) / (b - a))) else 0
  return (lo, pc.paramAt (f * pc.length))

/-- The contour with these pieces. Pieces of length zero are left out. -/
def ofPieces (ps : Array Piece) (closed : Bool) : Contour := Id.run do
  let ps := ps.filter fun b => b.length > 1e-9
  let total := ps.foldl (fun acc b => acc + b.length) 0
  let mut knots := #[0.0]
  let mut acc := 0.0
  for i in [0:ps.size] do
    acc := acc + ps[i]!.length
    knots := knots.push (if i + 1 == ps.size then 1 else acc / total)
  let mut samples := #[]
  if !ps.isEmpty then
    for i in [0:if closed then sampleCount else sampleCount + 1] do
      let (j, t) := locate ps knots (i.toFloat / sampleCount.toFloat)
      samples := samples.push (ps[j]!.at_ t)
  return ⟨ps, closed, knots, samples⟩

/-- The point at the fraction `s` of the length. -/
def pointAt (c : Contour) (s : Float) : Point :=
  let (i, t) := locate c.pieces c.knots s
  c.pieces[i]!.at_ t

/-- The contour in the other direction, from the same start. -/
def reverse (c : Contour) : Contour := ofPieces (c.pieces.reverse.map Piece.reverse) c.closed

/-- The number of the first knot that is `s` or more, the last one when there is none. -/
def knotAt (c : Contour) (s : Float) : Nat := Id.run do
  let mut lo := 0
  let mut hi := c.knots.size - 1
  for _ in [0:64] do
    if lo ≥ hi then break
    let m := (lo + hi) / 2
    if c.knots[m]! ≥ s then hi := m else lo := m + 1
  return lo

/-- The fraction `s` moved to the end of a piece that is next to it. -/
def snap (c : Contour) (s : Float) : Float :=
  let i := c.knotAt s
  let near := fun (k : Nat) => (c.knots[k]?.getD far - s).abs < 1e-7
  if i > 0 && near (i - 1) then c.knots[i - 1]! else if near i then c.knots[i]! else s
where
  /-- A fraction that is near no other one. -/
  far : Float := 1e9

/-- The pieces of the contour from the fraction `a` to the fraction `b` (`a ≤ b`). -/
def between (c : Contour) (a b : Float) : Array Piece := Id.run do
  let mut out := #[]
  for i in [c.knotAt a - 1:c.pieces.size] do
    let lo := c.knots[i]!
    let hi := c.knots[i + 1]!
    if lo ≥ b then break
    if hi ≤ a then continue
    let pc := c.pieces[i]!
    let t := if a ≤ lo then 0 else pc.paramAt ((a - lo) / (hi - lo) * pc.length)
    let u := if b ≥ hi then 1 else pc.paramAt ((b - lo) / (hi - lo) * pc.length)
    if u > t then out := out.push (pc.cut t u)
  return out

/-- The closed contour with its start at the fraction `s`. -/
def startAt (c : Contour) (s : Float) : Contour :=
  let s := c.snap s
  if s ≤ 0 || s ≥ 1 then c else ofPieces (c.between s 1 ++ c.between 0 s) c.closed

/-- The closed contour cut open at its start. -/
def opened (c : Contour) : Contour :=
  { c with closed := false, samples := match c.samples[0]? with
      | some p => if c.closed then c.samples.push p else c.samples
      | none => c.samples }

/-- Twice the area that the points of the contour enclose, positive for a counterclockwise
contour (`y` up). -/
def area2 (c : Contour) : Float := Id.run do
  let ps := c.samples
  let mut acc := 0.0
  for i in [0:ps.size] do
    acc := acc + Curve.cross ps[i]! ps[(i + 1) % ps.size]!
  return acc

/-- The box of the points of the contour. -/
def box (c : Contour) : Box := (Box.ofPoints c.samples).getD ⟨0, 0, 0, 0⟩

/-- The center of the box. -/
def center (c : Contour) : Point := let b := c.box; ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩

/-- The winding number of the polygon of the points of the contour about `p`. -/
def windingAt (c : Contour) (p : Point) : Int := Id.run do
  let ps := c.samples
  let mut w : Int := 0
  for i in [0:ps.size] do
    let a := ps[i]!
    let b := ps[(i + 1) % ps.size]!
    if a.y ≤ p.y then
      if b.y > p.y && Curve.cross (b - a) (p - a) > 0 then w := w + 1
    else if b.y ≤ p.y && Curve.cross (b - a) (p - a) < 0 then w := w - 1
  return w

/-- True if most of seven points of `d` are inside `c`. -/
def contains (c d : Contour) : Bool :=
  let b := c.box
  let e := d.box
  if e.x0 < b.x0 - 1e-6 || e.y0 < b.y0 - 1e-6 || e.x1 > b.x1 + 1e-6 || e.y1 > b.y1 + 1e-6 then
    false
  else
    let inside := (List.range 7).filter fun i =>
      c.windingAt (d.samples[(i * d.samples.size) / 7]!) != 0
    inside.length ≥ 4

/-- How sharp the corner at the start of piece `i` is: 0 where the contour is smooth, 1 where it
turns back. -/
def corner (c : Contour) (i : Nat) : Float :=
  let n := c.pieces.size
  if n == 0 || (!c.closed && i % n == 0) then 1
  else
    let d := Curve.dot c.pieces[(i + n - 1) % n]!.endDir c.pieces[i % n]!.startDir
    let k := (1 - d) / 2
    if k > 0.01 then k else 0

end Contour

/-- The contours of an outline, with its open subpaths closed by a line when `close` is true. A
subpath that is one point has none (`dots`). -/
def contours (o : Outline) (close : Bool := false) : Array Contour :=
  ((Curve.subs o).map fun s =>
    let ps := s.pieces.map Piece.ofBez
    if close && !s.closed then Contour.ofPieces (ps.push (Piece.ofLine s.last s.first)) true
    else Contour.ofPieces ps s.closed).filter fun c => !c.pieces.isEmpty

/-- The points of an outline: the subpaths that are one point, each with `true` when it is drawn: a
line with round ends draws a disk there. A place that no command follows is not drawn. -/
def dots (o : Outline) : Array (Point × Bool) := Id.run do
  let mut out := #[]
  let mut last : Option (Point × Bool) := none
  for c in o.cmds do
    match c, last with
    | .move p, _ =>
      out := out ++ last.toArray
      last := some (p, false)
    | c, some (p, _) => 
      last := if c.points.any (fun q => (q - p).norm > 1e-9) then none else some (p, true)
    | _, none => pure ()
  return out ++ last.toArray

/-! ### The correspondence of two contours -/

/-- The map of a box to the square with the corners `(-1, -1)` and `(1, 1)`. A box much narrower
in one direction than in the other keeps a part of its proportions. -/
def norm (b : Box) (p : Point) : Point :=
  let m := max b.width b.height
  let sx := max (max b.width (0.1 * m)) 1e-9
  let sy := max (max b.height (0.1 * m)) 1e-9
  ⟨(2 * p.x - b.x0 - b.x1) / sx, (2 * p.y - b.y0 - b.y1) / sy⟩

/-- A cost larger than every cost of a matching. -/
def far : Float := 1e18

/-- The square of the distance of two points. -/
def dist2 (p q : Point) : Float := Curve.dot (p - q) (p - q)

/-- The most products of numbers of ends of pieces for which `align` runs. -/
def maxAlign : Nat := 10000

/-- Pairs of fractions of the lengths of `a` and `b`, increasing in both, from `(0, 0)` to
`(1, 1)`: the corners and the ends of pieces that go to each other. It is the monotone alignment
of the least cost: two ends that go to each other cost the square of their distance (each
contour relative to its own box), the difference of their corners and of their fractions; an
end without a partner costs more the sharper its corner is. The second result is the cost. -/
def align (a b : Contour) : Array (Float × Float) × Float := Id.run do
  let ends := #[(0.0, 0.0), (1.0, 1.0)]
  let n := a.pieces.size - 1
  let m := b.pieces.size - 1
  if n == 0 && m == 0 || n * m > maxAlign then return (ends, 0)
  let (ba, bb) := (a.box, b.box)
  let info := fun (c : Contour) (bx : Box) (k : Nat) =>
    ((List.range k).map fun i =>
      (c.knots[i + 1]!, norm bx c.pieces[i + 1]!.p₀, c.corner (i + 1))).toArray
  let xs := info a ba n
  let ys := info b bb m
  let skip := fun (e : Float × Point × Float) => 0.06 + 0.5 * e.2.2
  -- `cost[i * w + j]`: the least cost of the first `i` ends of `a` and the first `j` of `b`
  let w := m + 1
  let mut cost : Array Float := Array.replicate ((n + 1) * w) 0
  let mut step : Array UInt8 := Array.replicate ((n + 1) * w) 0
  for i in [0:n + 1] do
    for j in [0:m + 1] do
      if i == 0 && j == 0 then continue
      let mut best := far
      let mut how : UInt8 := 0
      if i > 0 && j > 0 then
        let (s, p, c) := xs[i - 1]!
        let (t, q, d) := ys[j - 1]!
        let k := cost[(i - 1) * w + j - 1]! + 0.6 * dist2 p q + 0.5 * (c - d) * (c - d) +
          4 * (s - t) * (s - t)
        if k < best then best := k; how := 1
      if i > 0 then
        let k := cost[(i - 1) * w + j]! + skip xs[i - 1]!
        if k < best then best := k; how := 2
      if j > 0 then
        let k := cost[i * w + j - 1]! + skip ys[j - 1]!
        if k < best then best := k; how := 3
      cost := cost.set! (i * w + j) best
      step := step.set! (i * w + j) how
  let mut out : Array (Float × Float) := #[(1.0, 1.0)]
  let mut i := n
  let mut j := m
  for _ in [0:n + m] do
    match step[i * w + j]! with
    | 1 => out := out.push (xs[i - 1]!.1, ys[j - 1]!.1); i := i - 1; j := j - 1
    | 2 => i := i - 1
    | 3 => j := j - 1
    | _ => break
  return ((out.push (0.0, 0.0)).reverse, cost[n * w + m]!)

/-- The value at `x` of the increasing piecewise linear map through the pairs `ps`. -/
def interpolate (ps : Array (Float × Float)) (x : Float) : Float := Id.run do
  -- the first pair at `x` or after it
  let mut lo := 1
  let mut hi := ps.size
  for _ in [0:64] do
    if lo ≥ hi then break
    let m := (lo + hi) / 2
    if x ≤ ps[m]!.1 then hi := m else lo := m + 1
  if lo ≥ ps.size then return 1
  let (a, b) := ps[lo]!
  let (a₀, b₀) := ps[lo - 1]!
  return if a > a₀ then b₀ + (x - a₀) / (a - a₀) * (b - b₀) else b

/-- How far the corresponding points of two contours are from each other, each contour relative to
its own box: the mean square of the distances under the correspondence `ps`. -/
def distance (a b : Contour) (ps : Array (Float × Float)) : Float := Id.run do
  let (ba, bb) := (a.box, b.box)
  let n := 48
  let mut acc := 0.0
  for i in [0:n] do
    let s := (i.toFloat + 0.5) / n.toFloat
    acc := acc + dist2 (norm ba (a.pointAt s)) (norm bb (b.pointAt (interpolate ps s)))
  return acc / n.toFloat

/-- The mean square of the distances of the samples of `a` to those of the closed contour `b`
from its sample `k` on, for each `k`. -/
def offsetCosts (a b : Contour) : Array Float := Id.run do
  let xs := a.samples.map (norm a.box)
  let ys := b.samples.map (norm b.box)
  let n := sampleCount
  let mut out := #[]
  for k in [0:n] do
    let mut acc := 0.0
    for i in [0:n] do acc := acc + dist2 xs[i]! ys[(i + k) % n]!
    out := out.push (acc / n.toFloat)
  return out

/-- The closed contour `b` with its start put where it corresponds to the start of `a`, with the
correspondence and its cost. The starts that are tried are the ends of the pieces of `b` that
are best by the samples, and the best sample. -/
def bestStart (a b : Contour) : Contour × Array (Float × Float) × Float := Id.run do
  let costs := offsetCosts a b
  let near := fun (s : Float) =>
    costs[(s * sampleCount.toFloat).round.toUInt64.toNat % sampleCount]!
  let mut best := 0
  for k in [1:costs.size] do
    if costs[k]! < costs[best]! - 1e-9 then best := k
  let knots := ((b.knots.pop.map fun s => (s, near s)).qsort fun x y => x.2 < y.2).extract 0 6
  let starts := knots.map (·.1) |>.push (best.toFloat / sampleCount.toFloat)
  let c₀ := a.corner 0
  let mut out := (b, #[(0.0, 0.0), (1.0, 1.0)], far)
  for s in starts do
    let c := b.startAt s
    let (ps, k) := align a c
    let d := c₀ - c.corner 0
    let total := distance a c ps + 0.05 * (k + d * d)
    if total < out.2.2 - 1e-9 then out := (c, ps, total)
  return out

/-- The closed contour cut open where it corresponds best to the open contour `a`: at a sample
away from its corners, in the direction that is nearer. With `atStart` it is cut at its own
start. -/
def cutFor (a b : Contour) (atStart : Bool := false) : Contour := Id.run do
  let mut out := b
  let mut least := far
  for c in [b, b.reverse] do
    let costs := offsetCosts a c
    let corners := (List.range c.pieces.size).filter (c.corner · > 0) |>.map (c.knots[·]!)
    for k in [0:if atStart then 1 else costs.size] do
      let s := k.toFloat / sampleCount.toFloat
      let near := !atStart && corners.any fun x => (x - s).abs < 0.004 || (x - s).abs > 0.996
      if !near && costs[k]! < least - 1e-9 then
        least := costs[k]!
        out := c.startAt s
  return out.opened

/-- The two lists of marks, each increasing in the sum of its two numbers, as one. -/
def mergeMarks (xs ys : Array (Float × Float)) : Array (Float × Float) := Id.run do
  let mut out := Array.mkEmpty (xs.size + ys.size)
  let mut j := 0
  for x in xs do
    for _ in [j:ys.size] do
      let y := ys[j]!
      if y.1 + y.2 < x.1 + x.2 then
        out := out.push y
        j := j + 1
      else break
    out := out.push x
  return out ++ ys.extract j ys.size

/-- The commands of the contours `a` and `b` under the correspondence `ps`: each is cut at the
image of every end of a piece of the other, so the two have the same commands. A piece that is a
line in both is a line; every other piece is a cubic curve. -/
def join (a b : Contour) (ps : Array (Float × Float)) : Array OutlineCmd × Array OutlineCmd :=
  Id.run do
    let back := ps.map fun (x, y) => (y, x)
    let marks := mergeMarks (a.knots.map fun s => (s, b.snap (interpolate ps s)))
      (b.knots.map fun t => (a.snap (interpolate back t), t))
    let mut kept : Array (Float × Float) := #[(0, 0)]
    for (s, t) in marks do
      let (s₀, t₀) := kept.back?.getD (0, 0)
      if s > s₀ + 1e-7 && t > t₀ + 1e-7 then kept := kept.push (s, t)
    -- the last mark is the end of both contours
    kept := (if kept.size > 1 then kept.pop else kept).push (1, 1)
    let mut pairs : Array (Piece × Piece) := #[]
    for i in [1:kept.size] do
      let (s₀, t₀) := kept[i - 1]!
      let (s, t) := kept[i]!
      let xs := a.between s₀ s
      let ys := b.between t₀ t
      -- the marks have every end of a piece up to rounding, so each side is one piece; a sliver
      -- that rounding left goes to a point of the other side
      for k in [0:max xs.size ys.size] do
        let x := xs[k]?.getD (let p := (xs.back?.map (·.p₃)).getD (a.pointAt s); Piece.ofLine p p)
        let y := ys[k]?.getD (let p := (ys.back?.map (·.p₃)).getD (b.pointAt t); Piece.ofLine p p)
        pairs := pairs.push (x, y)
    let some (x, y) := pairs[0]? | return (#[], #[])
    let closed := a.closed && b.closed
    let mut src := #[OutlineCmd.move x.p₀]
    let mut dst := #[OutlineCmd.move y.p₀]
    for i in [0:pairs.size] do
      let (x, y) := pairs[i]!
      if x.straight && y.straight then
        -- the last line of a closed contour is drawn by its `close`
        if closed && i + 1 == pairs.size && i > 0 then continue
        src := src.push (.line x.p₃)
        dst := dst.push (.line y.p₃)
      else
        src := src.push (.cubic x.p₁ x.p₂ x.p₃)
        dst := dst.push (.cubic y.p₁ y.p₂ y.p₃)
    if closed then return (src.push .close, dst.push .close)
    return (src, dst)

/-- Two contours as two lists of the same commands: their starts, their directions and their
corners matched. The direction of a closed contour is kept. `atStart` is that of `cutFor`. -/
def matchContours (a b : Contour) (atStart : Bool := false) : Array OutlineCmd × Array OutlineCmd :=
  match a.closed, b.closed with
  | true, true =>
    -- the start is at the sharpest corner of the contour that has one
    let sharpest := fun (c : Contour) =>
      (List.range c.pieces.size).foldl (fun (best : Nat × Float) i =>
        if c.corner i > best.2 + 1e-6 then (i, c.corner i) else best) (0, 0)
    let a := a.startAt a.knots[(sharpest a).1]!
    let (b, ps, _) := bestStart a b
    join a b ps
  | false, false =>
    let (ps, k) := align a b
    let r := b.reverse
    let (qs, l) := align a r
    if distance a r qs + 0.05 * l + 0.01 < distance a b ps + 0.05 * k then join a r qs
    else join a b ps
  | false, true =>
    let b := cutFor a b atStart
    join a b (align a b).1
  | true, false =>
    let a := cutFor b a atStart
    join a b (align a b).1

/-- The commands of the contour, and the same commands with every point at `p`. -/
def collapse (c : Contour) (p : Point) : Array OutlineCmd × Array OutlineCmd :=
  let own := (join c c #[(0.0, 0.0), (1.0, 1.0)]).1
  (own, own.map fun k => zipCmd (fun _ _ => p) k k)

/-! ### Units -/

/-- A part of an outline that is matched as a whole: a contour with its holes. -/
structure MorphUnit where
  /-- The outer contour, or an open contour. -/
  outer : Contour
  /-- The contours inside it. -/
  inner : Array Contour := #[]
  deriving Inhabited

/-- The winding number of the contours, each closed, about `p`. -/
def windingOf (cs : Array Contour) (p : Point) : Int :=
  cs.foldl (init := 0) fun w c =>
    let b := c.box
    if p.x < b.x0 || p.y < b.y0 || p.x > b.x1 || p.y > b.y1 then w else w + c.windingAt p

/-- True if the contours `ds` under the rule `r` fill what the contours `cs` under the rule `q`
fill: at a point near each side of the polygon of each of `cs`, on both sides of it, the two are
filled or empty together. The contours of `ds` are those of `cs`, in any directions. -/
def fillsAs (cs : Array Contour) (q : Raster.FillRule) (ds : Array Contour)
    (r : Raster.FillRule) : Bool :=
  cs.all fun c =>
    let d := 0.003 * max c.box.width c.box.height
    let ps := c.samples
    (List.range ps.size).all fun i =>
      let u := ps[i]!
      let v := ps[(i + 1) % ps.size]!
      let n := d * Curve.perp (Curve.unit (v - u))
      [u.mid v + n, u.mid v - n].all fun p =>
        !p.isFinite || Region.inside q (windingOf cs p) == Region.inside r (windingOf ds p)

/-- The units of the contours of a fill under the rule `rule`, with the outer contours
counterclockwise and the holes clockwise. A contour that is neither is a unit of its own. -/
def units (cs : Array Contour) (rule : Raster.FillRule) : Array MorphUnit := Id.run do
  let sign := cs.map fun c => (if c.area2 < 0 then -1 else 1 : Int)
  let n := cs.size
  let evenOdd := rule == .evenOdd
  let isFilled := Region.inside rule
  let around := (List.range n).toArray.map fun i =>
    (List.range n).filter fun j => j != i && cs[j]!.contains cs[i]!
  -- the winding number outside each contour, and inside it
  let out : Array Int := around.map fun js =>
    js.foldl (fun acc j => acc + (if evenOdd then (1 : Int) else sign[j]!)) 0
  let into : Array Int := (List.range n).toArray.map fun i =>
    out[i]! + (if evenOdd then (1 : Int) else sign[i]!)
  let isOuter := fun (i : Nat) => !isFilled out[i]! && isFilled into[i]!
  let mut us : Array MorphUnit := #[]
  let mut place : Array (Option Nat) := Array.replicate n none
  for i in [0:n] do
    if isOuter i then
      place := place.set! i (some us.size)
      us := us.push ⟨if cs[i]!.closed && sign[i]! < 0 then cs[i]!.reverse else cs[i]!, #[]⟩
  for i in [0:n] do
    if isOuter i then continue
    -- the smallest outer contour around this one
    let parent := (around[i]!.filter isOuter).foldl (init := (none : Option Nat)) fun acc j =>
      match acc with
      | some k => if cs[j]!.area2.abs < cs[k]!.area2.abs then some j else acc
      | none => some j
    match parent.bind fun k => (place[k]!).map (k, ·) with
    | some (k, u) =>
      let flip := if evenOdd then sign[i]! > 0 else sign[k]! < 0
      let c := if flip then cs[i]!.reverse else cs[i]!
      us := us.modify u fun x => { x with inner := x.inner.push c }
    | none => us := us.push ⟨cs[i]!, #[]⟩
  return us

/-- The contours of the units. -/
def unitContours (us : Array MorphUnit) : Array Contour := us.flatMap fun u => #[u.outer] ++ u.inner

/-- The units of the shapes without a fill: each contour, a closed one counterclockwise. -/
def lineUnits (cs : Array Contour) : Array MorphUnit :=
  cs.map fun c => ⟨if c.closed && c.area2 < 0 then c.reverse else c, #[]⟩

/-- The units of two fills, a rule that fills both sets of units as the rules of the shapes fill the
shapes, and `true` when the units are no longer those of a line on the shapes. Open subpaths are
closed when there are several contours, so that a ring of open subpaths has its hole. When no rule
is right for both (contours of opposite directions that overlap or that lie on each other, or a
crossing outline of the even-odd rule), the outline is made simple (`Region.combine?`); `none` when
it has too many sides for that. -/
def fillUnits (a b : Region) :
    Option (Array MorphUnit × Array MorphUnit × Raster.FillRule × Bool) := do
  let raw := contours a.outline ++ contours b.outline
  let close := raw.size > 2 && raw.any (!·.closed)
  let (cs, ds) := (contours a.outline close, contours b.outline close)
  let (us, vs) := (units cs a.rule, units ds b.rule)
  let nzA := fillsAs cs a.rule (unitContours us) .nonZero
  let nzB := fillsAs ds b.rule (unitContours vs) .nonZero
  if nzA && nzB then return (us, vs, .nonZero, close)
  let evenOdd := fun (cs : Array Contour) (r : Raster.FillRule) =>
    r == .evenOdd || fillsAs cs r cs .evenOdd
  if evenOdd cs a.rule && evenOdd ds b.rule then return (us, vs, .evenOdd, close)
  let simple := fun (r : Region) => (Region.combine? .union r.outline {} r.rule).map fun o =>
    units (contours o) .nonZero
  return (← if nzA then some us else simple a, ← if nzB then some vs else simple b, .nonZero, true)

/-- The box of the units. -/
def unitsBox (us : Array MorphUnit) : Box :=
  (us.foldl (init := none) fun acc u =>
    some ((acc.map (·.union u.outer.box)).getD u.outer.box)).getD ⟨0, 0, 0, 0⟩

/-- The pairs `(i, j)` of an assignment of `n` things to `m` things, each used at most once, of a
small cost: the pairs are taken in the order of their costs, and two pairs exchange their
partners while that lowers the cost. -/
def assign (n m : Nat) (cost : Nat → Nat → Float) : Array (Nat × Nat) := Id.run do
  let table := (List.range (n * m)).toArray.map fun k => cost (k / m) (k % m)
  let at_ := fun (i j : Nat) => table[i * m + j]!
  let order := (List.range (n * m)).toArray.qsort fun k l =>
    table[k]! < table[l]! || (table[k]! == table[l]! && k < l)
  let mut left : Array Bool := Array.replicate n false
  let mut right : Array Bool := Array.replicate m false
  let mut out : Array (Nat × Nat) := #[]
  for k in order do
    let (i, j) := (k / m, k % m)
    if !left[i]! && !right[j]! then
      left := left.set! i true
      right := right.set! j true
      out := out.push (i, j)
  for _ in [0:8] do
    let mut changed := false
    for x in [0:out.size] do
      for y in [x + 1:out.size] do
        let (i, j) := out[x]!
        let (k, l) := out[y]!
        if at_ i l + at_ k j < at_ i j + at_ k l - 1e-9 then
          out := (out.set! x (i, l)).set! y (k, j)
          changed := true
    if !changed then break
  return out.qsort fun x y => x.1 < y.1

/-- The cost of the pair of two contours in the boxes `ba` and `bb` of their outlines: the square
of the distance of their centers and of the difference of their sizes, relative to the boxes. -/
def pairCost (ba bb : Box) (a b : Contour) : Float :=
  let size := fun (bx : Box) (c : Contour) =>
    (c.area2.abs / 2).sqrt / max 1e-9 (max bx.width bx.height)
  let d := size ba a - size bb b
  dist2 (norm ba a.center) (norm bb b.center) + d * d

/-- A point inside the unit, away from its contours, near `p` when `p` is inside. -/
def insidePoint (u : MorphUnit) (p : Point) : Point := Id.run do
  let good := fun (q : Point) =>
    u.outer.windingAt q != 0 && u.inner.all fun c => c.windingAt q == 0
  if good p then return p
  let room := fun (q : Point) => u.inner.foldl (init := u.outer.samples) (· ++ ·.samples) |>.foldl
    (fun acc s => min acc (dist2 q s)) far
  let b := u.outer.box
  let mut best := u.outer.samples[0]?.getD p
  let mut most := -1.0
  for i in [0:12] do
    for j in [0:12] do
      let q : Point := ⟨b.x0 + (i.toFloat + 0.5) / 12 * b.width,
        b.y0 + (j.toFloat + 0.5) / 12 * b.height⟩
      if good q then
        let r := room q
        if r > most then most := r; best := q
  return best

/-- The point in the box `b` at the relative place of the center of `c` in the box `a`. -/
def carried (a b : Box) (c : Contour) : Point :=
  let q := c.center
  let f := fun (x lo hi lo' hi' : Float) =>
    if hi > lo then lo' + (x - lo) / (hi - lo) * (hi' - lo') else (lo' + hi') / 2
  ⟨f q.x a.x0 a.x1 b.x0 b.x1, f q.y a.y0 a.y1 b.y0 b.y1⟩

/-- Two units as two lists of the same commands. `atStart` is that of `cutFor`. -/
def matchUnits (u v : MorphUnit) (atStart : Bool := false) :
    Array OutlineCmd × Array OutlineCmd := Id.run do
  let (src, dst) := matchContours u.outer v.outer atStart
  let mut src := src
  let mut dst := dst
  let (ba, bb) := (u.outer.box, v.outer.box)
  let both := u.outer.closed && v.outer.closed
  let pairs := if both then assign u.inner.size v.inner.size fun i j =>
      pairCost ba bb u.inner[i]! v.inner[j]!
    else #[]
  for (i, j) in pairs do
    let (x, y) := matchContours u.inner[i]! v.inner[j]!
    src := src ++ x
    dst := dst ++ y
  let point := fun (w : MorphUnit) (p : Point) =>
    if w.outer.closed then insidePoint w p else w.outer.pointAt 0.5
  for i in [0:u.inner.size] do
    if pairs.all (·.1 != i) then
      let (x, y) := collapse u.inner[i]! (point v (carried ba bb u.inner[i]!))
      src := src ++ x
      dst := dst ++ y
  for j in [0:v.inner.size] do
    if pairs.all (·.2 != j) then
      let (y, x) := collapse v.inner[j]! (point u (carried bb ba v.inner[j]!))
      src := src ++ x
      dst := dst ++ y
  return (src, dst)

/-! ### Outlines -/

/-- The scaling `k` and the translation `t` with `b = k a + t`, when the outlines have the same
commands and every point of `b` is that image of the point of `a` to `tol` of the size of
`b`. -/
def similar? (a b : Outline) (tol : Float := 0.01) : Option (Float × Point) := do
  guard (compatible a b)
  let ba ← a.controlBounds
  let bb ← b.controlBounds
  let size := max ba.width ba.height
  guard (size > 1e-9 && size.isFinite)
  let k := max bb.width bb.height / size
  guard (k > 1e-9 && k.isFinite)
  let t : Point := ⟨(bb.x0 + bb.x1 - k * (ba.x0 + ba.x1)) / 2,
    (bb.y0 + bb.y1 - k * (ba.y0 + ba.y1)) / 2⟩
  let room := tol * k * size
  guard ((a.cmds.zip b.cmds).all fun (c, d) =>
    (c.points.zip d.points).all fun (p, q) => ((k * p) + t - q).norm ≤ room)
  return (k, t)

/-- The place in the list that has the least cost. -/
def least? (n : Nat) (cost : Nat → Float) : Option Nat :=
  (List.range n).foldl (init := (none : Option Nat)) fun acc k => match acc with
    | some l => if cost k < cost l then some k else acc
    | none => some k

/-- Two outlines with the same commands, the first of which draws what `a` draws and the second
what `b` draws (see the module docstring). With a fill, that is the fill; the two also carry a line
on the shapes unless `Pair.fillOnly` is true. The contours of an outline go to the points of an
outline without a contour, each to the nearest one, and to a point in their own middle when the
other outline has no command. `none` when a point is not a finite number, and when an outline that
has to be made simple has too many sides. -/
def match? (a b : Region) : Option Pair := do
  let finite := fun (o : Outline) => o.cmds.all fun c => c.points.all Point.isFinite
  guard (finite a.outline && finite b.outline)
  let filled := a.filled || b.filled
  if (!filled || a.rule == b.rule) && (similar? a.outline b.outline).isSome then
    return ⟨a.outline, b.outline, if b.filled then b.rule else a.rule, false⟩
  let (us, vs, rule, fillOnly) ← if filled then fillUnits a b
    else some (lineUnits (contours a.outline), lineUnits (contours b.outline), .nonZero, false)
  let (src, dst) := pairUp us vs (rule == .nonZero) (a.cutAtStart || b.cutAtStart)
  let (src', dst') := pairDots us vs (dots a.outline) (dots b.outline) filled
  return ⟨⟨src ++ src'⟩, ⟨dst ++ dst'⟩, rule, fillOnly⟩
where
  /-- The commands of the units, when both outlines have some. A unit without a partner goes to a
  copy of the nearest unit of the other outline, or to a point in it when `copies` is false. -/
  pairUp (us vs : Array MorphUnit) (copies atStart : Bool) :
      Array OutlineCmd × Array OutlineCmd := Id.run do
    if us.isEmpty || vs.isEmpty then return (#[], #[])
    let (ba, bb) := (unitsBox us, unitsBox vs)
    let cost := fun (i j : Nat) => pairCost ba bb us[i]!.outer vs[j]!.outer
    let indices := fun (ws : Array MorphUnit) (closed : Bool) =>
      (List.range ws.size).toArray.filter fun i => ws[i]!.outer.closed == closed
    let mut pairs : Array (Nat × Nat) := #[]
    -- units of one kind, one to one; then the units left, one to one
    for closed in [true, false] do
      let (is, js) := (indices us closed, indices vs closed)
      pairs := pairs ++ (assign is.size js.size fun x y => cost is[x]! js[y]!).map fun (x, y) =>
        (is[x]!, js[y]!)
    let restA := (List.range us.size).toArray.filter fun i => pairs.all (·.1 != i)
    let restB := (List.range vs.size).toArray.filter fun j => pairs.all (·.2 != j)
    pairs := pairs ++ (assign restA.size restB.size fun x y => cost restA[x]! restB[y]!).map
      fun (x, y) => (restA[x]!, restB[y]!)
    let mut src : Array OutlineCmd := #[]
    let mut dst : Array OutlineCmd := #[]
    for (i, j) in pairs do
      let (x, y) := matchUnits us[i]! vs[j]! atStart
      src := src ++ x
      dst := dst ++ y
    -- the nearest unit of one kind among `ws`, or the nearest of any kind
    let nearest := fun (ws : Array MorphUnit) (closed : Bool) (c : Nat → Float) =>
      least? ws.size fun k => c k + if ws[k]!.outer.closed == closed then 0 else 1e9
    let point := fun (u : MorphUnit) =>
      if u.outer.closed then insidePoint u u.outer.center else u.outer.center
    for i in [0:us.size] do
      if pairs.any (·.1 == i) then continue
      let u := us[i]!
      match if copies then nearest vs u.outer.closed (cost i) else none with
      | some j =>
        let (x, y) := matchUnits u vs[j]! atStart
        src := src ++ x
        dst := dst ++ y
      | none =>
        for c in #[u.outer] ++ u.inner do
          let (x, y) := collapse c (point u)
          src := src ++ x
          dst := dst ++ y
    for j in [0:vs.size] do
      if pairs.any (·.2 == j) then continue
      let v := vs[j]!
      match if copies then nearest us v.outer.closed (cost · j) else none with
      | some i =>
        let (x, y) := matchUnits us[i]! v atStart
        src := src ++ x
        dst := dst ++ y
      | none =>
        for c in #[v.outer] ++ v.inner do
          let (y, x) := collapse c (point v)
          src := src ++ x
          dst := dst ++ y
    return (src, dst)
  /-- The commands of the points `dotsA` and `dotsB` of the two outlines, and of the units of an
  outline whose partner has no unit. A line draws a point of an outline that has units too; a fill
  does not show it. -/
  pairDots (us vs : Array MorphUnit) (dotsA dotsB : Array (Point × Bool)) (filled : Bool) :
      Array OutlineCmd × Array OutlineCmd := Id.run do
    let mut src : Array OutlineCmd := #[]
    let mut dst : Array OutlineCmd := #[]
    let (ps, qs) := (dotsA.map (·.1), dotsB.map (·.1))
    let dot := fun (p : Point) => #[OutlineCmd.move p, OutlineCmd.line p]
    if us.isEmpty && vs.isEmpty then
      let far := fun (i j : Nat) => dist2 ps[i]! qs[j]!
      let one := assign ps.size qs.size far
      let mut pairs := one.map fun (i, j) => (ps[i]!, qs[j]!)
      for i in [0:ps.size] do
        if one.all (·.1 != i) then
          pairs := pairs.push (ps[i]!, ((least? qs.size (far i)).map (qs[·]!)).getD ps[i]!)
      for j in [0:qs.size] do
        if one.all (·.2 != j) then
          pairs := pairs.push (((least? ps.size (far · j)).map (ps[·]!)).getD qs[j]!, qs[j]!)
      for (p, q) in pairs do
        src := src ++ dot p
        dst := dst ++ dot q
      return (src, dst)
    -- the units `ws` and the points of the other outline: `alone` is true when it has no unit
    let gather := fun (ws : Array MorphUnit) (dots : Array (Point × Bool)) (alone : Bool) =>
        Id.run do
      let ps := dots.map (·.1)
      let mut own : Array OutlineCmd := #[]
      let mut other : Array OutlineCmd := #[]
      let mut met : Array Nat := #[]
      if alone then
        for w in ws do
          let near := least? ps.size fun k => dist2 ps[k]! w.outer.center
          let p := (near.map (ps[·]!)).getD
            (if w.outer.closed then insidePoint w w.outer.center else w.outer.center)
          met := met ++ near.toArray
          for c in #[w.outer] ++ w.inner do
            let (x, y) := collapse c p
            own := own ++ x
            other := other ++ y
      if !filled then
        for k in [0:ps.size] do
          if met.contains k || !dots[k]!.2 then continue
          let some i := least? ws.size fun i => dist2 ps[k]! ws[i]!.outer.center | continue
          let (x, y) := collapse ws[i]!.outer ps[k]!
          own := own ++ x
          other := other ++ y
      return (own, other)
    let (x, y) := gather us dotsB vs.isEmpty
    let (z, w) := gather vs dotsA us.isEmpty
    return (x ++ w, y ++ z)

/-! ### The start of a line -/

/-- A command of a subpath with its start, in two outlines. -/
structure Step where
  /-- The start in the first outline. -/
  p : Point
  /-- The command in the first outline. -/
  c : OutlineCmd
  /-- The start in the second outline. -/
  q : Point
  /-- The command in the second outline. -/
  d : OutlineCmd
  deriving Inhabited

/-- The command from `p`, read backward: its end is `p`. -/
def backward (p : Point) : OutlineCmd → OutlineCmd
  | .line _ => .line p
  | .quad c _ => .quad c p
  | .cubic c₁ c₂ _ => .cubic c₂ c₁ p
  | c => c

/-- The end of a command that has one. -/
def endOf (p : Point) (c : OutlineCmd) : Point := c.points.getLast?.getD p

/-- The step read backward. -/
def Step.reverse (s : Step) : Step :=
  ⟨endOf s.p s.c, backward s.p s.c, endOf s.q s.d, backward s.q s.d⟩

/-- The subpaths of a pair, each with `true` when it is closed. -/
def Pair.steps (m : Pair) : Array (Array Step × Bool) := Id.run do
  let mut out : Array (Array Step × Bool) := #[]
  let mut cur : Array Step := #[]
  let mut starts : Point × Point := default
  let mut now : Point × Point := default
  for (c, d) in m.src.cmds.zip m.dst.cmds do
    match c, d with
    | .move p, .move q =>
      if !cur.isEmpty then out := out.push (cur, false)
      cur := #[]
      starts := (p, q)
      now := (p, q)
    | .close, .close =>
      if (now.1 - starts.1).norm > 1e-9 || (now.2 - starts.2).norm > 1e-9 then
        cur := cur.push ⟨now.1, .line starts.1, now.2, .line starts.2⟩
      out := out.push (cur, true)
      cur := #[]
      now := starts
    | c, d =>
      cur := cur.push ⟨now.1, c, now.2, d⟩
      now := (endOf now.1 c, endOf now.2 d)
  return if cur.isEmpty then out else out.push (cur, false)

/-- The pair with each subpath started where the outline `o` starts its contour, and read in the
direction of that contour. `o` is the outline that `src` draws (`first`), or the one that `dst`
draws. The dashes of a line on the pair are then those of a line on `o`. The outlines that the pair
draws do not change. -/
def Pair.startedAs (m : Pair) (o : Outline) (first : Bool) : Pair := Id.run do
  let cs := contours o
  let mut src : Array OutlineCmd := #[]
  let mut dst : Array OutlineCmd := #[]
  for (steps, closed) in m.steps do
    let some s₀ := steps[0]? | continue
    let own : Outline := ⟨#[.move (if first then s₀.p else s₀.q)] ++
      steps.map (fun s => if first then s.c else s.d) ++ if closed then #[.close] else #[]⟩
    let mut steps := steps
    if let some k := (contours own)[0]? then
      let start := fun (s : Step) => if first then s.p else s.q
      -- the contour of `o` that this subpath draws, by its box and by a common start
      let apart := fun (i : Nat) =>
        let c := cs[i]!
        let (b, e) := (k.box, c.box)
        let from_ := c.pieces[0]!.p₀
        let reach := steps.foldl (fun acc s => min acc (dist2 (start s) from_)) 1e18
        (b.x0 - e.x0).abs + (b.y0 - e.y0).abs + (b.x1 - e.x1).abs + (b.y1 - e.y1).abs + reach.sqrt
      if let some i := least? cs.size apart then
        let c := cs[i]!
        let from_ := c.pieces[0]!.p₀
        if closed then
          let at_ := (least? steps.size fun i => dist2 (start steps[i]!) from_).getD 0
          steps := steps.extract at_ steps.size ++ steps.extract 0 at_
        let turned := steps.reverse.map Step.reverse
        let next := fun (ss : Array Step) =>
          let o : Outline := ⟨#[.move (((ss[0]?).map start).getD from_)] ++
            ss.map (fun s => if first then s.c else s.d) ++ if closed then #[.close] else #[]⟩
          (((contours o)[0]?).map fun k =>
            dist2 k.samples[0]! c.samples[0]! + dist2 k.samples[1]! c.samples[1]!).getD 1e18
        if next turned < next steps then steps := turned
    let some s₀ := steps[0]? | continue
    src := (src.push (.move s₀.p)) ++ steps.map (·.c)
    dst := (dst.push (.move s₀.q)) ++ steps.map (·.d)
    if closed then
      src := src.push .close
      dst := dst.push .close
  return { m with src := ⟨src⟩, dst := ⟨dst⟩ }

/-! ### Matchings that are kept -/

/-- Matchings that were made, by the bits of their outlines. -/
structure Table where
  /-- The matchings, with the outlines that they are of, under a hash of these. -/
  entries : Std.HashMap UInt64 (Array (Region × Region × Option Pair)) := {}
  deriving Inhabited

namespace Table

/-- The hash of two regions. -/
def key (a b : Region) : UInt64 :=
  let of := fun (k : UInt64) (r : Region) => r.outline.cmds.foldl (init := k) fun k c =>
    c.points.foldl (init := mixHash k 7) fun k p => mixHash (mixHash k p.x.toBits) p.y.toBits
  of (of 11 a) b

/-- The matching of the two regions, when the table has it. -/
def find? (t : Table) (a b : Region) : Option (Option Pair) :=
  ((t.entries[key a b]?).bind fun es => es.find? fun e => e.1 == a && e.2.1 == b).map (·.2.2)

/-- The table with a matching. -/
def insert (t : Table) (a b : Region) (m : Option Pair) : Table :=
  let k := key a b
  ⟨t.entries.insert k ((t.entries.getD k #[]).push (a, b, m))⟩

/-- The number of matchings. -/
def size (t : Table) : Nat := t.entries.fold (fun n _ es => n + es.size) 0

/-- The matchings of both tables. -/
def union (t u : Table) : Table :=
  u.entries.fold (init := t) fun t _ es => es.foldl (init := t) fun t (a, b, m) =>
    if (t.find? a b).isSome then t else t.insert a b m

end Table

/-- What a computation with matchings reads and makes: the matchings that are known, and those that
it used. -/
abbrev Matching := StateM (Table × Table)

/-- The matching of the two regions (`match?`): read when it is known, and else made. -/
def matched? (a b : Region) : Matching (Option Pair) := do
  let (known, used) ← get
  match used.find? a b with
  | some m => return m
  | none =>
    let m := (known.find? a b).getD (match? a b)
    set (known, used.insert a b m)
    return m

end PILean.Morph
