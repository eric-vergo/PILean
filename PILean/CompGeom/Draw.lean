/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Delaunay
import PILean.CompGeom.Voronoi
import PILean.CompGeom.Newton
import PILean.Picture.Build

/-!
# Drawing computational geometry

The elements of a picture for hulls, Minkowski sums, Delaunay triangulations, Voronoi diagrams and
Newton polygons. Each element computes its polygon, tests the answer (`IsHull` and the like), and
draws the exact rational vertices. When the test fails, the element is a problem of the picture, and
a picture with a problem has no output.

```
[ drawVoronoi (0, 0) (8, 6) sites, drawDelaunay sites |>.accent 0, drawSites sites ]
```

A modifier (`accent`, `dashed`, `tint`, …) applies to the whole element when it is one path, as for
`drawHull` and `drawDelaunay`. The cells of a Voronoi diagram are separate elements, and `cellTint`
selects their colors.

## Main definitions

* `drawSites`, `drawPolygon`, `drawHull`, `drawMinkowski`.
* `drawDelaunay`, `drawEmptyCircles`, `drawVoronoi`.
* `drawNewtonPolytope`, `drawNewtonPolygon`.
-/

namespace PILean.CompGeom

open PILean.Picture

/-- The path `p`; when the test `ok` fails, the problem that `what` does not apply to it. -/
def Impl.checked (ok : Bool) (what : String) (p : Picture.Path (Coord Rat)) (style : StyleDelta :=
    {}) :
    Elem Rat :=
  if ok then .leaf (.path "" p style)
  else .leaf (.misused (what ++ " (its certificate fails)") (.path "" p style))

/-- A dot at each point. -/
def drawSites (ps : List Pt) : Elem Rat := .scope {} (ps.map fun p => dot (.pt p))

/-- The closed path through the vertices: a polygon, and a segment for two vertices. For one vertex
the path has no line (`Impl.checkedPolygon`). -/
def polygonPath : List Pt → Picture.Path (Coord Rat)
  | [] => .segs []
  | [v, w] => .segment (.pt v) (.pt w)
  | vs => .polygon (vs.map .pt)

/-- `Impl.checked` for the polygon with the vertices `vs`. One vertex is a dot, which is all that a
polygon with one point has. -/
def Impl.checkedPolygon (ok : Bool) (what : String) (vs : List Pt) (style : StyleDelta := {}) :
    Elem Rat :=
  match ok, vs with
  | true, [v] => dot (.pt v)
  | _, _ => Impl.checked ok what (polygonPath vs) style

/-- The convex polygon with the vertices `vs`: a segment for two vertices, and a dot for one. A list
that is not a convex polygon, counterclockwise, is a problem of the picture. -/
def drawPolygon (vs : List Pt) : Elem Rat :=
  Impl.checkedPolygon (!vs.isEmpty && decide (IsConvex vs)) "a convex polygon" vs

/-- The convex hull of the points: a segment for points on one line, and a dot for one point. A list
without a point is a problem of the picture. -/
def drawHull (ps : List Pt) : Elem Rat :=
  Impl.checkedPolygon (!ps.isEmpty && decide (IsHull ps (hull ps))) "a convex hull" (hull ps)

/-- The Minkowski sum of the convex hulls of two sets of points. -/
def drawMinkowski (ps qs : List Pt) : Elem Rat := drawHull (sums ps qs)

/-- What a problem says when a triangulation has no triangle. -/
def Impl.noTriangle : String := " (the points have no triangle, as when all are on one line)"

/-- The Delaunay triangulation of the points: its sides as one path. Points without a triangle, such
as points on one line, are a problem of the picture. -/
def drawDelaunay (ps : List Pt) : Elem Rat :=
  let ts := delaunay ps
  if ts.isEmpty then .leaf (.misused ("a Delaunay triangulation" ++ Impl.noTriangle)
    (.path "" (.segs []) {}))
  else Impl.checked (decide (IsDelaunay ps ts)) "a Delaunay triangulation"
    (.segs ((triangulationEdges ts).flatMap fun e => [.move (.pt e.1), .line (.pt e.2)]))

/-- The circles through the vertices of the triangles of the Delaunay triangulation: no point is
inside one. Points without a triangle, such as points on one line, are a problem of the picture. -/
def drawEmptyCircles (ps : List Pt) : Elem Rat :=
  let ts := delaunay ps
  if ts.isEmpty then .leaf (.misused ("the empty circles" ++ Impl.noTriangle)
    (.path "" (.segs []) {}))
  else
  let ok := decide (IsDelaunay ps ts)
  -- triangles of one cell have one circle, which is drawn one time
  let circles := ts.foldl (fun acc t =>
    let o := Geo.circumcenter t.a t.b t.c
    if acc.any (·.1 == o) then acc else (o, t.a) :: acc) []
  .scope {} (circles.reverse.map fun c =>
    Impl.checked ok "a circle of a Delaunay triangulation" (.circle (.pt c.1) (.pt c.2)))

/-- The Voronoi diagram of the points in the box with the corners `lo` and `hi`: a polygon for each
point, in the order of the points. `cellTint` gives the color of the cell with each index; by
default the cells have no color. A list without a point is a problem of the picture. -/
def drawVoronoi (lo hi : Pt) (ps : List Pt) (cellTint : Nat → Option Ink := fun _ => none) :
    Elem Rat :=
  if ps.isEmpty then .leaf (.misused "a Voronoi diagram (it has no point)"
    (.path "" (.segs []) {}))
  else .scope {} ((voronoi lo hi ps).zipIdx.map fun (c, i) =>
    Impl.checked (IsVoronoiCell lo hi ps c.1 c.2) "a Voronoi cell" (polygonPath c.2)
      { fill := (cellTint i).map (.flat ·) })

/-- The Newton polytope of a polynomial in two variables, from the exponents of its monomials: the
polygon, with a dot at each exponent. -/
def drawNewtonPolytope (exponents : List (Nat × Nat)) : Elem Rat :=
  .scope {} [(drawHull (exponentPoints exponents)).tint, drawSites (exponentPoints exponents)]

/-- The Newton polygon at the prime `p` of the polynomial with the coefficients `a₀, a₁, …`: its
sides, and a dot at each point `(i, v)`. The color is that of the first accent. A number `p` that is
not prime, for which the exponent is not a valuation, and a polynomial without a coefficient that is
not zero, are problems of the picture. -/
def drawNewtonPolygon (p : Nat) (coeffs : List Rat) : Elem Rat :=
  let ps := newtonPoints p coeffs
  let vs := newtonPolygon p coeffs
  .scope {}
    [ if isPrime p then
        Impl.checked (!ps.isEmpty && decide (IsLowerHull ps vs)) "a Newton polygon"
          (.polyline (vs.map .pt)) { stroke := some (.accent 0) }
      else .leaf (.misused "a Newton polygon (the number is not prime)"
        (.path "" (.polyline (vs.map .pt)))),
      drawSites ps ]

end PILean.CompGeom
