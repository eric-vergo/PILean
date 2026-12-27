/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import PILean.Algebra.SpectralSequence

/-!
# Where the differentials of a page of a spectral sequence are

Page `r` of a cohomological spectral sequence of Mathlib
(`CategoryTheory.CohomologicalSpectralSequence`) is a homological complex on `ℤ × ℤ` whose shape is
`ComplexShape.up' (r, 1 - r)`: a differential `d x y` is zero unless `y = x + (r, 1 - r)`.
`SpectralPage.ofShape r c places` draws such a shape `c` on a list of places, with an arrow for each
pair that the shape relates, and `SpectralPage.cohomological r places` is the page `r`.

This is a drawing of the grading: it does not say which differentials are not zero.
-/

namespace PILean.Algebra

open CategoryTheory

/-- The page with the number `r`, a class at each place, and an arrow for each pair of places that
the shape `c` relates. The name of the group at `(p, q)` is `E_r^{p,q}`. -/
def SpectralPage.ofShape (r : ℕ) (c : ComplexShape (ℤ × ℤ)) [DecidableRel c.Rel]
    (places : List (ℤ × ℤ)) : SpectralPage where
  number := r
  classes := places.map fun p =>
    let name := s!"E_\{{r}}^\{{p.1},{p.2}}"
    ⟨p, name, name⟩
  arrows := (List.range places.length).flatMap fun i =>
    (List.range places.length).filterMap fun j =>
      match places[i]?, places[j]? with
      | some x, some y => if c.Rel x y then some (i, j) else none
      | _, _ => none

instance (v : ℤ × ℤ) : DecidableRel (ComplexShape.up' v).Rel :=
  fun x y => inferInstanceAs (Decidable (x + v = y))

/-- The page `r` of a cohomological spectral sequence on the given places. -/
def SpectralPage.cohomological (r : ℕ) (places : List (ℤ × ℤ)) : SpectralPage :=
  ofShape r (ComplexShape.up' (r, 1 - r)) places

end PILean.Algebra
