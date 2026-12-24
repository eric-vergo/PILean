/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILeanMathlib.NewtonPolygon
import PILeanMathlib.SimplicialComplex
import PILeanMathlib.Voronoi

/-!
# Objects of geometry, drawn: examples

Short calls of the geometry of this library on other data than that of the figures, each checked by
the kernel. Some have a problem on purpose: a picture that cannot show its object has a problem, and
then it has no output. A change to what is refused breaks this file.

## Main definitions

* `errors`: the number of problems of a picture with one element.
* `solidTetrahedron`, `tetrahedronBorder`, `corner`: complexes on `Fin 4`, and their positions.
* `oneEdge`: a complex on `Fin 3` where the element `2` is no vertex.
-/

namespace PILeanMathlib.Examples.Calls

open PILean PILean.Diagram PILean.Picture PILean.Topology PILean.CompGeom Polynomial

/-- The number of problems of the picture with one element. -/
def errors (e : Elem ℚ) : ℕ := ({ elems := [e] } : Picture ℚ).problems.length

/-! ### Lists of coefficients and terms -/

/-- A polynomial with a fraction that is subtracted. -/
noncomputable def fractions : ℚ[X] := X ^ 3 - C (3 / 4) * X + C (1 / 9)

/-- Its coefficients. -/
def fractionsCoeffs : CoeffList fractions := ⟨[1 / 9, -3 / 4, 0, 1], by poly_list fractions⟩

example : errors (fractionsCoeffs.drawNewtonPolygon 3) = 0 := by decide +kernel
-- `4` is not prime
example : errors (fractionsCoeffs.drawNewtonPolygon 4) = 1 := by decide +kernel

/-- A polynomial with a constant that is not multiplied out. -/
noncomputable def product : ℚ[X] := X ^ 3 + 2 * C (3 / 4) * X

example : CoeffList product := ⟨[0, 3 / 2, 0, 1], by poly_list product⟩

/-- A polynomial with factors that are not multiplied out. -/
noncomputable def factors : ℚ[X] := (X - C (2 / 3)) ^ 3 + (1 / 2 : ℚ) • X

example : CoeffList factors := ⟨[-8 / 27, 11 / 6, -2, 1], by poly_list factors⟩

/-- A polynomial in two variables with factors that are not multiplied out. -/
noncomputable def curve : MvPolynomial (Fin 2) ℚ :=
  (.X 0 + .X 1) ^ 2 - 3 * .X 0 * .X 1 ^ 3 + 7 - .C (1 / 2) * .X 0 * .C 3

/-- Its terms. -/
def curveTerms : TermList curve where
  terms := [((2, 0), 1), ((1, 1), 2), ((0, 2), 1), ((1, 3), -3), ((0, 0), 7), ((1, 0), -3 / 2)]
  eq := by poly_list curve

example : errors curveTerms.drawNewtonPolytope = 0 := by decide +kernel

/-! ### Abstract complexes -/

/-- The tetrahedron with its inside: each set that is not empty is a face. -/
def solidTetrahedron : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ h => ⟨h, fun _ _ ht => ht⟩

instance : DecidablePred (· ∈ solidTetrahedron.faces) := fun s =>
  inferInstanceAs (Decidable s.Nonempty)

/-- The border of the tetrahedron: the faces with at most three vertices. -/
def tetrahedronBorder : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s.card ≤ 3}
  isRelLowerSet_faces := fun _ h =>
    ⟨h.1, fun _ hts ht => ⟨ht, (Finset.card_le_card hts).trans h.2⟩⟩

instance : DecidablePred (· ∈ tetrahedronBorder.faces) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ s.card ≤ 3))

/-- The corners of a triangle, and a point inside. -/
def corner : Fin 4 → ℚ × ℚ := ![(0, 0), (6, 0), (3, 5), (3, 2)]

example : errors (tetrahedronBorder.draw corner (enumNames (Fin 4)).toList) = 0 := by
  decide +kernel
-- a face with four vertices
example : errors (solidTetrahedron.draw corner) = 1 := by decide +kernel
-- two vertices at one point
example : errors (tetrahedronBorder.draw ![(0, 0), (6, 0), (3, 5), (6, 0)]) = 1 := by
  decide +kernel
-- three corners on one line
example : errors (tetrahedronBorder.draw ![(0, 0), (6, 0), (3, 5), (3, 0)]) = 1 := by
  decide +kernel

/-- One edge on a type with three elements: `2` is no vertex. -/
def oneEdge : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ 2 ∉ s}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ hts ht => ⟨ht, fun h2 => h.2 (hts h2)⟩⟩

instance : DecidablePred (· ∈ oneEdge.faces) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ 2 ∉ s))

-- the element that is no vertex has no name and can be anywhere
example : (oneEdge.toComplex ![(0, 0), (1, 0), (0, 0)] ["a", "b", "c"]).names = ["a", "b", ""] := by
  decide +kernel
example : errors (oneEdge.draw ![(0, 0), (1, 0), (0, 0)] ["a", "b", "c"]) = 0 := by decide +kernel

/-! ### Finite sets of points -/

example : errors (Finset.drawVoronoi {(1, 1), (6, 2), (3, 5)} (0, 0) (8, 7)) = 0 := by
  decide +kernel
-- the cell of `(6, 2)` does not meet the box
example : errors (Finset.drawVoronoi {(1, 1), (6, 2), (3, 5)} (0, 0) (2, 2)) ≠ 0 := by
  decide +kernel
-- `(2, 2)` is not in the set
example : errors (Finset.drawVoronoiCell {(1, 1), (6, 2)} (0, 0) (8, 7) (2, 2)) = 1 := by
  decide +kernel
-- points on one line have no triangle
example : errors (Finset.drawDelaunay {(0, 0), (1, 1), (2, 2)}) = 1 := by decide +kernel
example : errors (Finset.drawEmptyCircles {(0, 0), (1, 1), (2, 2)}) = 1 := by decide +kernel

end PILeanMathlib.Examples.Calls
