/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.CompGeom.Convex
import PILean.CompGeom.Delaunay
import PILean.CompGeom.Voronoi
import PILean.CompGeom.Newton
import PILean.CompGeom.Draw

/-!
# Computational geometry over the rationals

Convex hulls, Minkowski sums, Delaunay triangulations, Voronoi cells and Newton polygons of rational
points. Each element of a picture tests its result with a decidable condition, and a result that
does not pass is a problem of the picture. The names are in `PILean.CompGeom`.

* `PILean.CompGeom.Convex`: polygons, hulls, Minkowski sums.
* `PILean.CompGeom.Delaunay`: empty circles and triangulations.
* `PILean.CompGeom.Voronoi`: cells in a box.
* `PILean.CompGeom.Newton`: Newton polytopes, and Newton polygons at a prime.
* `PILean.CompGeom.Draw`: the elements of a picture.
-/
