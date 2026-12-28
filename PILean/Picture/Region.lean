/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Data.HashMap
import PILean.Raster.Coverage
import PILean.Picture.Intersect

/-!
# Boolean operations on outlines, in floating point

The union, the intersection, the difference and the symmetric difference of the regions of two
outlines of a drawing, for any two outlines: each is made polygons within a tolerance, and the
outline of the result is a set of closed polygons.

This is the floating operation of the renderer. The exact outlines are those of
`PILean.Picture.Boolean` (`Path.outline?`: two disks, two convex polygons), which are paths over the
field of the picture. For every other pair of operands, the mark of a picture keeps the operation
and its two resolved operands; the outline that is drawn comes from this module.

## Method

* Every side of the polygons of the two operands is cut where it meets another side: at a
  crossing, and at an end of a side that lies on it. The points are put on a grid of `grid`, so
  that a point found from two sides is one point.
* A part of a side is on the outline of the result when the result holds the points on one side
  of it and not those on the other. The two sides are tested at the distance `probe` from its
  middle, by the winding numbers of the two operands and their fill rules. The part is kept in the
  direction that has the result on its left, once.
* The kept parts are joined into closed polygons: at a point with several ways on, the way that
  turns most to the left is taken, so that two parts of the result that touch at a point are two
  polygons. When a chain of parts ends at a point that is not its start, the operation is done
  again on another grid (`grids`); when that does not help on any of them, it has no outline, and
  the drawing has an error.

The result has the non-zero fill rule (it is also right under the even-odd rule).

## Main definitions

* `Region.Op`, `Region.winding`, `Region.inside`.
* `Region.combine`: the outline of an operation on two outlines.
* `Region.combine?`, `Region.maxSides`: the same, `none` over a number of sides and when the parts
  of the sides do not join into closed polygons.

## Cost

Every side is compared with every other side, so the work grows with the square of the number
of sides: on the machine of the measurement, an operation took more than ten seconds near
15,000 sides or 40,000 crossings. `Region.combine?` gives nothing for operands of more than
`Region.maxSides` sides together, and the drawing then has an error.
-/

namespace PILean.Picture.Region

open PILean Curve Intersect

/-- An operation on two regions. -/
inductive Op where
  /-- The points of either region. -/
  | union
  /-- The points of both regions. -/
  | inter
  /-- The points of the first region that are not of the second. -/
  | diff
  /-- The points of exactly one region. -/
  | xor
  deriving DecidableEq, Repr, Inhabited

/-- The result of the operation for a point that is in the first region (`a`) and in the second
(`b`). -/
def Op.holds : Op → Bool → Bool → Bool
  | .union, a, b => a || b
  | .inter, a, b => a && b
  | .diff, a, b => a && !b
  | .xor, a, b => a != b

/-- The winding number of the closed polygons `polys` about the point `p`. -/
def winding (polys : Array (Array Point)) (p : Point) : Int := Id.run do
  let mut w : Int := 0
  for poly in polys do
    let n := poly.size
    for i in [0:n] do
      let a := poly[i]?.getD ⟨0, 0⟩
      let b := poly[(i + 1) % n]?.getD ⟨0, 0⟩
      if a.y ≤ p.y then
        if b.y > p.y && cross (b - a) (p - a) > 0 then w := w + 1
      else if b.y ≤ p.y && cross (b - a) (p - a) < 0 then w := w - 1
  return w

/-- True if a winding number is of a point inside, by the fill rule. -/
def inside (rule : Raster.FillRule) (w : Int) : Bool :=
  match rule with
  | .nonZero => w != 0
  | .evenOdd => w % 2 != 0

/-- The closed polygons of an outline: every subpath is closed. -/
def polygons (o : Outline) (tol : Float) : Array (Array Point) :=
  ((o.flatten tol).map (·.points)).filter (·.size ≥ 3)

/-- The point on the grid of the step `g`. -/
def snap (g : Float) (p : Point) : Point := ⟨(p.x / g).round * g, (p.y / g).round * g⟩

/-- The key of a point of the grid, for a table. The two zeros `0.0` and `-0.0` are one number
with two patterns of bits; the sum with 0 is `0.0` for both, so they have one key. -/
def key (p : Point) : UInt64 × UInt64 := ((p.x + 0).toBits, (p.y + 0).toBits)

/-- The sides of polygons, as pairs of points. -/
def sides (polys : Array (Array Point)) : Array (Point × Point) := Id.run do
  let mut out := #[]
  for poly in polys do
    let n := poly.size
    for i in [0:n] do
      let a := poly[i]?.getD ⟨0, 0⟩
      let b := poly[(i + 1) % n]?.getD ⟨0, 0⟩
      if a.x != b.x || a.y != b.y then out := out.push (a, b)
  return out

/-- The parts of the sides `es`, each cut where another side meets it: at a crossing, and at an
end of another side that lies on it (within `near`). -/
def cutSides (es : Array (Point × Point)) (near : Float) : Array (Point × Point) := Id.run do
  let n := es.size
  let mut cuts : Array (Array (Float × Point)) := Array.replicate n #[]
  for i in [0:n] do
    let (a, b) := es[i]?.getD default
    let lo : Point := ⟨min a.x b.x - near, min a.y b.y - near⟩
    let hi : Point := ⟨max a.x b.x + near, max a.y b.y + near⟩
    let ab := b - a
    let len2 := dot ab ab
    for j in [0:n] do
      if i != j then
        let (c, d) := es[j]?.getD default
        -- the boxes of the two sides do not meet: no cut
        if !(max c.x d.x < lo.x || min c.x d.x > hi.x || max c.y d.y < lo.y || min c.y d.y > hi.y)
        then
          if i < j then
            if let some (t, u, x) := segMeet a b c d then
              cuts := cuts.modify i (·.push (t, x))
              cuts := cuts.modify j (·.push (u, x))
          -- an end of the other side on this side
          for e in [c, d] do
            let t := dot (e - a) ab / len2
            if t > 0 && t < 1 && ((a + (t * ab)) - e).norm < near then
              cuts := cuts.modify i (·.push (t, e))
  let mut out := #[]
  for i in [0:n] do
    let (a, b) := es[i]?.getD default
    let mut prev := a
    for (_, x) in (cuts[i]?.getD #[]).qsort (fun u v => u.1 < v.1) do
      if x.x != prev.x || x.y != prev.y then
        out := out.push (prev, x)
        prev := x
    if b.x != prev.x || b.y != prev.y then out := out.push (prev, b)
  return out

/-- A measure of the angle from the direction `r` counterclockwise to the direction `d`, which
grows with the angle: from 0 to 4 for one turn. -/
def pseudoAngle (r d : Point) : Float :=
  let n := d.norm * r.norm
  if !(n > 0) then 0
  else
    let c := dot r d / n
    if cross r d ≥ 0 then 1 - c else 3 + c

/-- The closed polygons that the directed parts `es` make: from a part, the way on is the part
that turns most to the left. The second result is true when every part is on a polygon that comes
back to its start. A chain of parts that ends at another point is not closed: it is left out of the
polygons, and the second result is false. -/
def chain (es : Array (Point × Point)) : Array (Array Point) × Bool := Id.run do
  let mut from_ : Std.HashMap (UInt64 × UInt64) (Array Nat) := {}
  for i in [0:es.size] do
    let k := key (es[i]?.getD default).1
    from_ := from_.insert k ((from_.getD k #[]).push i)
  let mut used : Array Bool := Array.replicate es.size false
  let mut out := #[]
  let mut whole := true
  for i in [0:es.size] do
    if !(used[i]?.getD true) then
      let (start, _) := es[i]?.getD default
      let mut loop : Array Point := #[]
      let mut cur := i
      let mut live := true
      let mut closed := false
      for _ in [0:es.size + 1] do
        if live then
          used := used.set! cur true
          let (a, b) := es[cur]?.getD default
          loop := loop.push a
          if b.x == start.x && b.y == start.y then
            live := false
            closed := true
          else
            let back := a - b
            let mut best : Option (Nat × Float) := none
            for j in from_.getD (key b) #[] do
              if !(used[j]?.getD true) then
                let (_, c) := es[j]?.getD default
                let q := pseudoAngle back (c - b)
                let better := match best with
                  | some (_, q0) => decide (q > q0)
                  | none => true
                if better then best := some (j, q)
            match best with
            | some (j, _) => cur := j
            | none => live := false
      if !closed then whole := false
      else if loop.size ≥ 3 then out := out.push loop
  return (out, whole)

/-- The outline of the operation `op` on the regions of the outlines `p` and `q`, with their fill
rules: closed polygons, with the result on their left. Each curve is within `tol` of its polygon;
`grid` is the step of the grid of the points and `probe` the distance at which the two sides of a
part are tested. The second result is false when the parts do not all join into closed polygons
(`chain`). -/
def combineOn (op : Op) (p q : Outline) (ruleP ruleQ : Raster.FillRule) (tol grid probe : Float) :
    Outline × Bool := Id.run do
  let pp := (polygons p tol).map (·.map (snap grid))
  let qq := (polygons q tol).map (·.map (snap grid))
  let parts := (cutSides (sides pp ++ sides qq) (4 * grid)).map fun (a, b) =>
    (snap grid a, snap grid b)
  let holds := fun (x : Point) =>
    op.holds (inside ruleP (winding pp x)) (inside ruleQ (winding qq x))
  let mut seen : Std.HashMap ((UInt64 × UInt64) × (UInt64 × UInt64)) Unit := {}
  let mut kept : Array (Point × Point) := #[]
  for (a, b) in parts do
    if a.x != b.x || a.y != b.y then
      let m := a.mid b
      let n := probe * perp (unit (b - a))
      let l := holds (m + n)
      let r := holds (m - n)
      if l != r then
        let e := if l then (a, b) else (b, a)
        let k := (key e.1, key e.2)
        if !seen.contains k then
          seen := seen.insert k ()
          kept := kept.push e
  let (polys, whole) := chain kept
  let mut cmds : Array OutlineCmd := #[]
  for poly in polys do
    cmds := cmds.push (.move (poly[0]?.getD ⟨0, 0⟩))
    for i in [1:poly.size] do cmds := cmds.push (.line (poly[i]?.getD ⟨0, 0⟩))
    cmds := cmds.push .close
  return (⟨cmds⟩, whole)

/-- The steps of the grid that `combineClosed` takes, in this order. Two points that are one point
of the exact outlines can be two points of a grid when they are near the middle between its lines,
and they are then one point of another grid. -/
def grids : List Float := [1 / 1048576, 1 / 65536, 1 / 16777216, 1 / 262144]

/-- The outline of the operation (`combineOn`) on the first of the `grids` on which all its parts
join into closed polygons; `none` when there is none. -/
def combineClosed (op : Op) (p q : Outline) (ruleP ruleQ : Raster.FillRule := .nonZero)
    (tol : Float := 0.02) : Option Outline :=
  grids.findSome? fun grid =>
    let (o, whole) := combineOn op p q ruleP ruleQ tol grid (1 / 8192)
    if whole then some o else none

/-- The outline of the operation (`combineClosed`), without a limit for the number of sides, for
operands that are known. It is empty when the parts do not join into closed polygons; `combine?`
tells this from an empty region. -/
def combine (op : Op) (p q : Outline) (ruleP ruleQ : Raster.FillRule := .nonZero)
    (tol : Float := 0.02) : Outline :=
  (combineClosed op p q ruleP ruleQ tol).getD {}

/-- The most sides of the polygons of the two operands together for which `combine?` computes
an operation. -/
def maxSides : Nat := 8000

/-- The outline of the operation (`combineClosed`), or `none` when the polygons of the two operands
have more than `maxSides` sides together, and when the parts of the sides do not join into closed
polygons on any of the `grids`: an outline that is not closed is never closed by a guess. -/
def combine? (op : Op) (p q : Outline) (ruleP ruleQ : Raster.FillRule := .nonZero)
    (tol : Float := 0.02) : Option Outline :=
  let count := fun (o : Outline) => (polygons o tol).foldl (fun n poly => n + poly.size) 0
  if count p + count q > maxSides then none else combineClosed op p q ruleP ruleQ tol

end PILean.Picture.Region
