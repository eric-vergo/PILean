/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.PointSetFigures

/-!
# The figures of finite sets of points draw Mathlib's sets

For each figure of `PILeanMathlib.Examples.PointSetFigures`, a theorem that determines the whole
figure and says what it shows in terms of Mathlib. `toReal` puts a rational point in the real plane
`ℝ × ℝ`, `region vs` is the convex set with the corners `vs`, and distances are those of the
Euclidean plane.

## Main results

* `hullFigure_spec`: the polygon is `convexHull ℝ` of the set.
* `sumFigure_spec`: the polygon on the right is the pointwise sum of the two others.
* `voronoiFigure_spec`: each cell is the set of the points of the box with a given nearest site, and
  the cells cover the box.
* `emptyCirclesFigure_spec`: no site is inside the circumsphere of a triangle. No theorem says that
  the triangles fill the hull of the sites.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Picture PILean.CompGeom

/-- **The figure of the hull draws Mathlib's convex hull.** The polygon has eight corners, and its
region is `convexHull ℝ` of the fourteen points.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem hullFigure_spec :
    figure_pins% hullFigure trusting Mathlib ∧
    hullFigure = {
      title := "The convex hull of a finite set of points"
      elems := [cloud.drawHull |>.tint |>.accent 0, cloud.drawSites] } ∧
    cloud = (
      {(0, 2), (1, 4), (1, 3), (2, 1 / 2), (5 / 2, 3), (3, 11 / 2), (7 / 2, 3 / 2), (4, 4), (5, 0),
      (5, 5 / 2), (6, 6), (13 / 2, 7 / 2), (8, 1), (9, 4)} : Finset (ℚ × ℚ)) ∧
    hull cloud.toPoints =
      [(0, 2), (2, 1 / 2), (5, 0), (8, 1), (9, 4), (6, 6), (3, 11 / 2), (1, 4)] ∧
    region (hull cloud.toPoints) = convexHull ℝ (toReal '' (cloud : Set (ℚ × ℚ))) ∧
    hullFigure.problems = [] ∧ hullFigure.inexact = [] :=
  ⟨by figure_pins, rfl, rfl, by decide +kernel, Finset.region_hull (by decide +kernel),
    by decide +kernel⟩

figure_links hullFigure hullFigure_spec trusting Mathlib

open scoped Pointwise in
/-- **The figure of the Minkowski sum draws the sum of two of Mathlib's convex hulls.** The polygons
on the left and in the middle are the hulls of the two sets, and the region of the third one is
their pointwise sum.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem sumFigure_spec :
    figure_pins% sumFigure trusting Mathlib ∧
    sumFigure = {
      title := "The Minkowski sum of a triangle and a square"
      elems :=
        [ triangleCorners.drawMinkowski squareCorners |>.tint (.accent 2) |>.accent 2,
          triangleCorners.drawHull |>.accent 0,
          squareCorners.drawHull |>.accent 1,
          node "" "$+$" |>.pos at(9, 0),
          node "" "$=$" |>.pos at(13, 0) ] } ∧
    triangleCorners = ({(4, -3 / 2), (8, -1 / 2), (5, 3 / 2)} : Finset (ℚ × ℚ)) ∧
    squareCorners = ({(10, -1), (12, -1), (12, 1), (10, 1)} : Finset (ℚ × ℚ)) ∧
    region (hull triangleCorners.toPoints) =
      convexHull ℝ (toReal '' (triangleCorners : Set (ℚ × ℚ))) ∧
    region (hull squareCorners.toPoints) =
      convexHull ℝ (toReal '' (squareCorners : Set (ℚ × ℚ))) ∧
    region (minkowski triangleCorners.toPoints squareCorners.toPoints) =
      convexHull ℝ (toReal '' (triangleCorners : Set (ℚ × ℚ))) +
        convexHull ℝ (toReal '' (squareCorners : Set (ℚ × ℚ))) ∧
    sumFigure.problems = [] ∧ sumFigure.inexact = [] :=
  ⟨by figure_pins, rfl, rfl, rfl, Finset.region_hull (by decide +kernel),
    Finset.region_hull (by decide +kernel), Finset.region_minkowski (by decide +kernel),
    by decide +kernel⟩

figure_links sumFigure sumFigure_spec trusting Mathlib

/-- **The figure of the Voronoi diagram draws the cells of the sites.** Each polygon belongs to a
site, and its region is the set of the points of the box for which that site is a nearest one, in
Mathlib's Euclidean distance. The filled polygon is the cell of the site `(5, 5 / 2)`. The cells
cover the box. No site is inside the circumsphere of a triangle of the triangulation.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem voronoiFigure_spec :
    figure_pins% voronoiFigure trusting Mathlib ∧
    voronoiFigure = {
      title := "A Voronoi diagram and a Delaunay triangulation"
      elems :=
        [ sites.drawVoronoiCell (-1, -1) (10, 7) (5, 5 / 2) |>.tint (.accent 1),
          sites.drawVoronoi (-1, -1) (10, 7),
          sites.drawDelaunay |>.accent 0,
          sites.drawSites ] } ∧
    sites = (
      {(1, 1), (4, 1 / 2), (7, 1), (5 / 2, 3), (5, 5 / 2), (8, 7 / 2), (1, 5), (4, 6),
      (13 / 2, 11 / 2)} : Finset (ℚ × ℚ)) ∧
    (∀ c ∈ voronoi (-1, -1) (10, 7) sites.toPoints, c.1 ∈ sites ∧
      region c.2 = Set.Icc (toReal (-1, -1)) (toReal (10, 7)) ∩
        {x | ∀ q ∈ sites, dist (toPlane x) (realPoint c.1) ≤ dist (toPlane x) (realPoint q)}) ∧
    (5, 5 / 2) ∈ sites ∧
    region (voronoiCell (-1, -1) (10, 7) sites.toPoints (5, 5 / 2)) =
      Set.Icc (toReal (-1, -1)) (toReal (10, 7)) ∩
        {x | ∀ q ∈ sites, dist (toPlane x) (realPoint ((5, 5 / 2) : ℚ × ℚ)) ≤
          dist (toPlane x) (realPoint q)} ∧
    (⋃ c ∈ voronoi (-1, -1) (10, 7) sites.toPoints, region c.2) =
      Set.Icc (toReal (-1, -1)) (toReal (10, 7)) ∧
    (∀ t ∈ delaunay sites.toPoints, ∃ h : 0 < t.area, ∀ p ∈ sites,
      (t.toMathlib h).circumradius ≤ dist (realPoint p) (t.toMathlib h).circumcenter) ∧
    voronoiFigure.problems = [] ∧ voronoiFigure.inexact = [] :=
  have h : IsVoronoi (-1, -1) (10, 7) sites.toPoints (voronoi (-1, -1) (10, 7) sites.toPoints) := by
    decide +kernel
  ⟨by figure_pins, rfl, rfl, Finset.region_voronoi h, by decide +kernel,
    Finset.region_voronoiCell (by decide +kernel),
    Finset.iUnion_voronoi ⟨(1, 1), by simp [sites]⟩ h,
    Finset.empty_circumsphere (by decide +kernel), by decide +kernel⟩

figure_links voronoiFigure voronoiFigure_spec trusting Mathlib

/-- **The circles of the figure are empty.** Each triangle of the triangulation has its corners in
the set of sites, and no site is inside its circumsphere. The theorem does not say that the
triangles fill the hull of the sites.

The statement begins with the pins that `figure_pins%` writes and the figure written out, so that it
determines the whole figure. -/
theorem emptyCirclesFigure_spec :
    figure_pins% emptyCirclesFigure trusting Mathlib ∧
    emptyCirclesFigure = {
      title := "The empty circles of a Delaunay triangulation"
      elems :=
        [ sites.drawEmptyCircles |>.faint,
          sites.drawDelaunay |>.accent 0,
          sites.drawSites ] } ∧
    sites = (
      {(1, 1), (4, 1 / 2), (7, 1), (5 / 2, 3), (5, 5 / 2), (8, 7 / 2), (1, 5), (4, 6),
      (13 / 2, 11 / 2)} : Finset (ℚ × ℚ)) ∧
    (∀ t ∈ delaunay sites.toPoints, ∀ v ∈ t.toList, v ∈ sites) ∧
    (∀ t ∈ delaunay sites.toPoints, ∃ h : 0 < t.area, ∀ p ∈ sites,
      (t.toMathlib h).circumradius ≤ dist (realPoint p) (t.toMathlib h).circumcenter) ∧
    emptyCirclesFigure.problems = [] ∧ emptyCirclesFigure.inexact = [] :=
  ⟨by figure_pins, rfl, rfl, by decide +kernel,
    Finset.empty_circumsphere (by decide +kernel), by decide +kernel⟩

figure_links emptyCirclesFigure emptyCirclesFigure_spec trusting Mathlib

end PILeanMathlib.Examples
