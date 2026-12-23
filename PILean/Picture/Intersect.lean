/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Curve

/-!
# Intersections of outlines, in floating point

The points where two outlines of a drawing meet, found in floating point: each outline is made a
polyline within a tolerance, and the straight pieces are intersected.

This is the floating operation. The exact one is `PILean.Picture.Meet` (`Path.meets?`), which
gives the meeting points of straight segments, circles and circular arcs as numbers of the field
of the picture, or nothing. Resolution uses only the exact one. A coordinate at an intersection
that the exact operation does not give is left to the renderer with the reason `meet` or `root`,
the picture lists it as a floating part (`Picture.inexact`), and the renderer then finds the
point with this module. No theorem speaks about a result of this module.

The order of the points is the order of the exact operation: in the order of the first outline,
piece by piece, and on one piece from its start to its end; a point found twice is given once.

## Main definitions

* `Intersect.segMeet`: where two straight pieces cross.
* `Intersect.meets`: the meeting points of two outlines.
-/

namespace PILean.Picture.Intersect

open PILean Curve

/-- The least size of the cross product of two directions that are not parallel. A constant by itself:
the literal is a quotient by a large power of ten, which is worked out one time and not at each use. -/
def parallelTol : Float := 1e-300

/-- How much wider than a piece its box is in `meets`: more than `endSlack` of any piece of a
picture. -/
def boxRoom : Float := 1e-3

/-- How far beyond the ends of a segment, as a fraction of it, a meeting point still counts. -/
def endSlack : Float := 1e-9

/-- The parameter on the segment from `a` to `b`, and the point, where it crosses the segment
from `c` to `d`; `none` when they do not cross or are parallel. The ends count, with the slack
`slack` in the parameters. -/
def segMeet (a b c d : Point) (slack : Float := endSlack) : Option (Float × Float × Point) :=
  let r := b - a
  let s := d - c
  let den := cross r s
  if den.abs < parallelTol || !den.isFinite then none
  else
    let t := cross (c - a) s / den
    let u := cross (c - a) r / den
    if t ≥ -slack && t ≤ 1 + slack && u ≥ -slack && u ≤ 1 + slack then
      let t := max 0 (min 1 t)
      some (t, max 0 (min 1 u), a + (t * r))
    else none

/-- The closed or open polylines of an outline: a closed subpath has its first point again at
its end. -/
def polylines (o : Outline) (tol : Float) : Array (Array Point) :=
  (o.flatten tol).map fun pl =>
    if pl.closed then pl.points ++ (pl.points[0]?.map (#[·])).getD #[] else pl.points

/-- The meeting points of the outlines `p` and `q`, in the order of `p`; a point found twice
(within `same`) is given once. Each curve is within `tol` of the polyline that stands for it. -/
def meets (p q : Outline) (tol : Float := 0.005) (same : Float := 1e-4) : Array Point := Id.run do
  let qs := polylines q tol
  let mut out : Array Point := #[]
  for pl in polylines p tol do
    for i in [0:pl.size - 1] do
      let a := pl[i]?.getD ⟨0, 0⟩
      let b := pl[i + 1]?.getD ⟨0, 0⟩
      let mut found : Array (Float × Point) := #[]
      -- the box of the piece, a little wider: a piece of `q` that is outside of it does not meet it
      let (x0, x1) := (min a.x b.x - boxRoom, max a.x b.x + boxRoom)
      let (y0, y1) := (min a.y b.y - boxRoom, max a.y b.y + boxRoom)
      for ql in qs do
        for j in [0:ql.size - 1] do
          let c := ql[j]?.getD ⟨0, 0⟩
          let d := ql[j + 1]?.getD ⟨0, 0⟩
          if (c.x < x0 && d.x < x0) || (c.x > x1 && d.x > x1) || (c.y < y0 && d.y < y0) ||
            (c.y > y1 && d.y > y1) then continue
          if let some (t, _, x) := segMeet a b c d then found := found.push (t, x)
      for (_, x) in found.qsort (fun u v => u.1 < v.1) do
        if !(out.any fun y => (y - x).norm < same) then out := out.push x
  return out

end PILean.Picture.Intersect
