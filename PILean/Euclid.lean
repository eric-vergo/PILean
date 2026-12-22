/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Line
import PILean.Euclid.Circle
import PILean.Euclid.Triangle
import PILean.Euclid.Conic
import PILean.Euclid.Draw
import PILean.Euclid.Field
import PILean.Euclid.Proofs
import PILean.Euclid.TriangleProofs

/-!
# Constructions of Euclidean geometry

Lines, circles, triangles and conics of a construction, with exact coordinates in the field of the
picture. `import PILean.Euclid` gives the constructions, the elements that draw them, and the
theorems on them. The names are in `PILean.Picture` and `PILean.Picture.Geo`.

* `PILean.Euclid.Line`: perpendiculars, bisectors, altitudes, points on a line.
* `PILean.Euclid.Circle`: circles, tangents, polars, the radical axis, inversion.
* `PILean.Euclid.Triangle`: centers, circles and triangles of a triangle; polygons on a segment.
* `PILean.Euclid.Conic`: conics by equation, exact arcs, loci.
* `PILean.Euclid.Draw`: the elements of a picture, and the marks that the data must satisfy.
* `PILean.Euclid.Field`: the rationals and `ℚ(√d)` as lawful fields.
* `PILean.Euclid.Proofs`, `PILean.Euclid.TriangleProofs`: the theorems.
-/
