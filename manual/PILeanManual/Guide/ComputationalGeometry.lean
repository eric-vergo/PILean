/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Computational Geometry" =>
%%%
tag := "computational-geometry"
%%%

```lean -show
namespace CompGeomGuide
```

The library `PILean.CompGeom` calculates convex hulls, Minkowski sums, Delaunay triangulations,
Voronoi cells and Newton polygons. All points are rational, and all calculations are exact.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture PILean.CompGeom
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

An algorithm gives a result, and a *certificate* is a decidable proposition that states that the
result is correct. The kernel of Lean decides the certificate for your data. Thus you do not trust
the algorithm. The elements that draw a result also decide its certificate: if the certificate is
false, the picture has a problem.

With the package `pilean-mathlib`, you can draw the convex hull of a `Finset` of points, and the
Newton polygon of a polynomial of Mathlib
({ref "mathlib-objects-plane"}[Drawing Mathlib Objects]).

# Convex Hulls and Minkowski Sums
%%%
tag := "compgeom-hulls"
%%%

{name}`PILean.CompGeom.hull` gives the vertices of the convex hull of a list of points,
counterclockwise. {name}`PILean.CompGeom.IsHull` is the certificate: each vertex is a point of
the list, the polygon is convex with a left turn at each vertex, and each point of the list is
on the left of each side or on it. {name}`PILean.CompGeom.minkowski` gives the Minkowski sum of
two sets of points.

{name}`PILean.CompGeom.drawHull` draws the hull of the points, and
{name}`PILean.CompGeom.drawSites` draws the points.

```lean
/-- Thirteen points. -/
def hullPoints : List Pt :=
  [(0, 1), (1, 4), (2, 2), (5 / 2, 5), (3, 1 / 2), (3, 3), (4, 3),
    (9 / 2, 2), (5, 5), (11 / 2, 9 / 2), (6, 1), (13 / 2, 7 / 2), (7, 2)]
```

```lean
/-- The convex hull of thirteen points. -/
@[figure]
def convexHull : Picture Rat where
  title := "The convex hull of a set of points"
  elems := [ drawHull hullPoints |>.tint |>.accent 0, drawSites hullPoints ]
```

:::figure CompGeomGuide.convexHull (alt := "Thirteen points and a blue polygon with eight sides around them. The vertices of the polygon are points of the set. One more point is on a side, and the other four are in the inside.")
:::

```lean
theorem hullPoints_certified :
    IsHull hullPoints
      [(0, 1), (3, 1 / 2), (6, 1), (7, 2), (13 / 2, 7 / 2), (5, 5),
        (5 / 2, 5), (1, 4)] := by
  decide +kernel
```

A point on a side of the hull is not a vertex. The next picture shows the Minkowski sum of two
polygons.

```lean
/-- The vertices of a triangle and of a square. -/
def P : List Pt := [(0, 0), (3, 0), (1, 2)]
def Q : List Pt := [(0, 0), (1, 0), (1, 1), (0, 1)]
```

```lean
/-- A triangle, a square, and the Minkowski sum. -/
@[figure]
def hullSum : Picture Rat where
  title := "The Minkowski sum of two polygons"
  elems :=
    [ drawPolygon P |>.tint |>.accent 0 |>.shift (-5, 0),
      drawPolygon Q |>.tint (.accent 1) |>.accent 1 |>.shift (-7, 0),
      drawMinkowski P Q |>.tint .faint,
      drawPolygon P |>.accent 0 |>.dashed,
      drawSites (sums P Q),
      node "" "$P$" |>.pos at(-11 / 3, 2 / 3),
      node "" "$Q$" |>.pos at(-13 / 2, 1 / 2),
      node "" "$P + Q$" |>.pos at(5 / 2, 3 / 2) ]
```

:::figure CompGeomGuide.hullSum (alt := "An orange square Q, a blue triangle P, and the gray polygon P + Q with six sides. The twelve sums of a vertex of P and a vertex of Q are dots, and the dashed copy of P is in the lower left corner of the sum.")
:::

```lean
theorem hullSum_certified :
    IsHull (sums P Q)
      [(0, 0), (4, 0), (4, 1), (2, 3), (1, 3), (0, 1)] := by
  decide +kernel
```

The theorem {name}`PILean.CompGeom.IsHull.halfPlane_iff` gives the certificate its meaning: a
half-plane contains all points of the list if and only if it contains all vertices of the hull.
{name}`PILean.CompGeom.IsHull.halfPlane_minkowski` is the same statement for a sum.

# Delaunay Triangulations and Voronoi Cells
%%%
tag := "compgeom-delaunay"
%%%

{name}`PILean.CompGeom.delaunay` gives a Delaunay triangulation. The certificate
{name}`PILean.CompGeom.IsDelaunay` states these conditions:

* The vertices of each triangle are points of the list, and each triangle is counterclockwise.
* No point of the list is in the inside of the circle of a triangle.
* If two triangles are on one circle, a line divides them.
* The sum of the areas of the triangles is the area of the convex hull.

{name}`PILean.CompGeom.voronoiCell` gives the cell of a point in a box. The certificate
{name}`PILean.CompGeom.IsVoronoi` states that each cell is the intersection of the box and of
one half-plane for each different point: the points that are not nearer to the different point.

```lean
/-- Nine points. -/
def sites : List Pt :=
  [(1, 1), (4, 1 / 2), (7, 1), (5 / 2, 3), (5, 5 / 2), (8, 7 / 2),
    (1, 5), (4, 6), (13 / 2, 11 / 2)]
```

```lean
/-- A Delaunay triangulation on the Voronoi diagram of its points, with one
cell filled. -/
@[figure]
def delaunayVoronoi : Picture Rat where
  title := "A Voronoi diagram and its Delaunay triangulation"
  elems :=
    [ drawVoronoi (-1, -1) (10, 7) sites
          (fun i => if i = 4 then some (.accent 1) else none)
        |>.faint,
      drawDelaunay sites |>.accent 0,
      drawSites sites ]
```

:::figure CompGeomGuide.delaunayVoronoi (alt := "Nine points in a box. Gray lines divide the box into the cells of the points, and one cell is orange. Blue segments connect the points whose cells have a common side, and make triangles.")
:::

```lean
theorem sites_certified :
    IsDelaunay sites (delaunay sites) ∧
      IsVoronoi (-1, -1) (10, 7) sites
        (voronoi (-1, -1) (10, 7) sites) := by
  decide +kernel
```

These theorems give the certificates their meaning:

* {name}`PILean.CompGeom.IsDelaunay.empty`: a point of the list is not nearer to the center of
  the circle of a triangle than the vertices are.
* {name}`PILean.CompGeom.IsDelaunay.disjoint`: no point is in the inside of two triangles.
* {name}`PILean.CompGeom.IsVoronoiCell.mem_iff`: a point of the box is in the cell if and only
  if no other point of the list is nearer to it.

A Delaunay triangulation is not always unique. If four points of the list are on one circle and the
circle is empty, the function selects one of the diagonals.

{name}`PILean.CompGeom.drawEmptyCircles` draws the circles of the triangles.

```lean
/-- The empty circles of the triangulation. -/
@[figure]
def emptyCircles : Picture Rat where
  title := "The empty circles of a Delaunay triangulation"
  elems :=
    [ drawEmptyCircles sites |>.faint,
      drawDelaunay sites |>.accent 0,
      drawSites sites ]
```

:::figure CompGeomGuide.emptyCircles (alt := "The same nine points with the blue triangles. A gray circle goes through the vertices of each triangle, and no point is in a circle.")
:::

# Newton Polytopes and Newton Polygons
%%%
tag := "compgeom-newton"
%%%

The *Newton polytope* of a polynomial in two variables is the convex hull of its exponents.
{name}`PILean.CompGeom.newtonPolytope` takes the list of the exponents. The picture shows the
polytope of $`1 + x^3 + y^2 + xy + x^2y^3 + x^4y^2`.

```lean
/-- The exponents of `1 + x³ + y² + x y + x² y³ + x⁴ y²`. -/
def exponents : List (Nat × Nat) :=
  [(0, 0), (3, 0), (0, 2), (1, 1), (2, 3), (4, 2)]
```

```lean
/-- The Newton polytope of `1 + x³ + y² + x y + x² y³ + x⁴ y²`. -/
@[figure]
def newtonTwo : Picture Rat where
  title := "The Newton polytope of a polynomial in two variables"
  elems :=
    [ grid (0, 0) (5, 4) (5, 4) |>.faint,
      drawNewtonPolytope exponents |>.accent 0,
      arrow at(0, 0) at(6, 0) |>.label "$x$" .below 1,
      arrow at(0, 0) at(0, 5) |>.label "$y$" .left 1 ]
```

:::figure CompGeomGuide.newtonTwo (alt := "A grid of whole numbers with the axes x and y, and a blue pentagon with the vertices (0,0), (3,0), (4,2), (2,3) and (0,2). The exponent (1,1) is a dot in the pentagon.")
:::

The *Newton polygon* of a polynomial in one variable at a prime number is the lower hull of the
points $`(i, v_p(a_i))`. {name}`PILean.CompGeom.newtonPolygon` takes the prime number and the
coefficients, from the constant term. If you draw a polygon at a number that is not prime, the
picture has a problem. The picture shows the polygon at 2 of
$`8 + 4x + 6x^3 + x^4 + 4x^5 + 2x^6`.

```lean
/-- The coefficients of `8 + 4 x + 6 x³ + x⁴ + 4 x⁵ + 2 x⁶`. -/
def coefficients : List Rat := [8, 4, 0, 6, 1, 4, 2]
```

```lean
/-- The Newton polygon at 2 of `8 + 4 x + 6 x³ + x⁴ + 4 x⁵ + 2 x⁶`. -/
@[figure]
def newton : Picture Rat where
  title := "A Newton polygon at the prime 2"
  elems :=
    [ grid (0, 0) (6, 4) (6, 4) |>.faint,
      drawNewtonPolygon 2 coefficients |>.thick,
      arrow at(0, 0) at(7, 0) |>.label "$i$" .below 1,
      arrow at(0, 0) at(0, 5) |>.label "$v_2(a_i)$" .left 1 ]
```

:::figure CompGeomGuide.newton (alt := "A grid with the axes i and v2 of a_i. Six dots show the valuations of the coefficients. A blue polygon of three segments goes from (0,3) through (1,2) and (4,0) to (6,1), and no dot is below it.")
:::

{name}`PILean.CompGeom.slopes` gives the slope and the width of each side.

```lean (name := newtonSlopes)
#eval slopes (newtonPolygon 2 coefficients)
```

```PILeanManual.leanResult newtonSlopes
```

The theorem {name}`PILean.CompGeom.IsLowerHull.le` states that no point is below a side. The
library has no proof that the slopes give the valuations of the roots. This is a theorem of
number theory, and the tests compare the two for polynomials with known roots.

```lean -show
end CompGeomGuide
```
