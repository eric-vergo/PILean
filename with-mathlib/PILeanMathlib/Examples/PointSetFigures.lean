/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Trust.Attr
import PILeanMathlib.Voronoi

/-!
# Figures of finite sets of points

Each figure draws finite sets of Mathlib, `Finset (ℚ × ℚ)`. `PILeanMathlib.Examples.PointSet` proves
what each shows: Mathlib's `convexHull`, the sum of two hulls, the Voronoi cells of the sites, and
the empty circles of a Delaunay triangulation.

## Main definitions

* `cloud`, `hullFigure`: the convex hull of 14 points.
* `triangleCorners`, `squareCorners`, `sumFigure`: a Minkowski sum.
* `sites`, `voronoiFigure`, `emptyCirclesFigure`: a Voronoi diagram and a Delaunay triangulation.
* `pointSetFigures`: the pictures by the names of their files.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture

/-- Fourteen points of the plane. -/
def cloud : Finset (ℚ × ℚ) :=
  {(0, 2), (1, 4), (1, 3), (2, 1 / 2), (5 / 2, 3), (3, 11 / 2), (7 / 2, 3 / 2), (4, 4), (5, 0),
    (5, 5 / 2), (6, 6), (13 / 2, 7 / 2), (8, 1), (9, 4)}

/-- The convex hull of the points. -/
@[figure] def hullFigure : Picture ℚ where
  title := "The convex hull of a finite set of points"
  elems := [cloud.drawHull |>.tint |>.accent 0, cloud.drawSites]

/-- The corners of a triangle. -/
def triangleCorners : Finset (ℚ × ℚ) := {(4, -3 / 2), (8, -1 / 2), (5, 3 / 2)}

/-- The corners of a square. -/
def squareCorners : Finset (ℚ × ℚ) := {(10, -1), (12, -1), (12, 1), (10, 1)}

/-- A triangle, a square, and the sum of the two, each at its place in the plane. -/
@[figure] def sumFigure : Picture ℚ where
  title := "The Minkowski sum of a triangle and a square"
  elems :=
    [ triangleCorners.drawMinkowski squareCorners |>.tint (.accent 2) |>.accent 2,
      triangleCorners.drawHull |>.accent 0,
      squareCorners.drawHull |>.accent 1,
      node "" "$+$" |>.pos at(9, 0),
      node "" "$=$" |>.pos at(13, 0) ]

/-- The sites of the Voronoi diagram. -/
def sites : Finset (ℚ × ℚ) :=
  {(1, 1), (4, 1 / 2), (7, 1), (5 / 2, 3), (5, 5 / 2), (8, 7 / 2), (1, 5), (4, 6),
    (13 / 2, 11 / 2)}

/-- A Voronoi diagram, with the cell of one site filled, and a Delaunay triangulation. -/
@[figure] def voronoiFigure : Picture ℚ where
  title := "A Voronoi diagram and a Delaunay triangulation"
  elems :=
    [ sites.drawVoronoiCell (-1, -1) (10, 7) (5, 5 / 2) |>.tint (.accent 1),
      sites.drawVoronoi (-1, -1) (10, 7),
      sites.drawDelaunay |>.accent 0,
      sites.drawSites ]

/-- The circles through the corners of the triangles. No site is inside one. -/
@[figure] def emptyCirclesFigure : Picture ℚ where
  title := "The empty circles of a Delaunay triangulation"
  elems :=
    [ sites.drawEmptyCircles |>.faint,
      sites.drawDelaunay |>.accent 0,
      sites.drawSites ]

/-- The pictures of finite sets of points, by the names of their files. -/
def pointSetFigures : List (String × (Picture.DrawOptions → Picture.Drawing)) :=
  [("finset-hull", (hullFigure.drawing ·)), ("finset-sum", (sumFigure.drawing ·)),
    ("finset-voronoi", (voronoiFigure.drawing ·)),
    ("finset-empty-circles", (emptyCirclesFigure.drawing ·))]

end PILeanMathlib.Examples
