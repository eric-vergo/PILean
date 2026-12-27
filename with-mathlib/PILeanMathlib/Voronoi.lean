/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.ConvexHull
import PILeanMathlib.Triangle

/-!
# Voronoi diagrams and Delaunay triangulations of finite sets of Mathlib

A finite set of rational points draws its Voronoi diagram in a box, and a Delaunay triangulation:

```
def sites : Finset (ℚ × ℚ) := {(1, 1), (6, 2), (3, 5), (7, 6)}

def picture : Picture ℚ where
  elems := [sites.drawVoronoi (0, 0) (8, 7), sites.drawDelaunay, sites.drawSites]
```

Mathlib has no Voronoi diagram and no Delaunay triangulation. The cell of a site `p` is the set of
the points of the box for which `p` is a nearest site. In a Delaunay triangulation no site is inside
the circumcircle of a triangle. The calls test the cells and the triangles that they compute, and a
picture whose test fails has a problem.

Sites on one line have no triangle, and then `drawDelaunay` and `drawEmptyCircles` are problems of
the picture. The picture type needs `import PILean.Picture`, or `import PILeanMathlib` for the whole
library.

## Main definitions

* `Finset.drawVoronoi`, `Finset.drawVoronoiCell`, `Finset.drawDelaunay`, `Finset.drawEmptyCircles`.
-/

namespace PILean.CompGeom

open PILean.Picture RealScalar

/-! ### Voronoi cells -/

/-- The Voronoi diagram of the set in the box with the corners `lo` and `hi`, drawn: a polygon for
each site, in the lexicographic order of the sites. `cellTint` gives the color of the cell with each
number. The box must be so large that the cell of each site is a polygon in it, for example a box
with all sites inside; when the cell of one site does not meet the box, the diagram is a problem of
the picture. -/
def _root_.Finset.drawVoronoi (s : Finset (ℚ × ℚ)) (lo hi : Pt)
    (cellTint : ℕ → Option Ink := fun _ => none) : Elem ℚ :=
  CompGeom.drawVoronoi lo hi s.toPoints cellTint

/-- The Voronoi cell of the site `p` in the box with the corners `lo` and `hi`, drawn. A point that
is not in the set is a problem of the picture. -/
def _root_.Finset.drawVoronoiCell (s : Finset (ℚ × ℚ)) (lo hi p : Pt) : Elem ℚ :=
  let vs := voronoiCell lo hi s.toPoints p
  let cell : Leaf ℚ := .path "" (polygonPath vs) {}
  if p ∈ s.toPoints ∧ IsVoronoiCell lo hi s.toPoints p vs then .leaf cell
  else .leaf (.misused "a Voronoi cell (its certificate fails)" cell)

/-! ### Delaunay triangulations -/

/-- The Delaunay triangulation of the set, drawn: its sides as one path. Points on one line have no
triangle, and are a problem of the picture. -/
def _root_.Finset.drawDelaunay (s : Finset (ℚ × ℚ)) : Elem ℚ := CompGeom.drawDelaunay s.toPoints

/-- The circumcircles of the triangles of the Delaunay triangulation, drawn: no site is inside one.
Points on one line have no triangle, and are a problem of the picture. -/
def _root_.Finset.drawEmptyCircles (s : Finset (ℚ × ℚ)) : Elem ℚ :=
  CompGeom.drawEmptyCircles s.toPoints

end PILean.CompGeom
