/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import PILean.Algebra.SpectralSequence

/-!
# Where the differentials of a page of a spectral sequence are

Page `r` of a cohomological spectral sequence of Mathlib
(`CategoryTheory.CohomologicalSpectralSequence`) is a homological complex on `ℤ × ℤ` whose shape is
`ComplexShape.up' (r, 1 - r)`: a differential `d x y` is zero unless `y = x + (r, 1 - r)`.
`SpectralPage.ofShape r c places` draws such a shape `c` on a list of places, with an arrow for each
pair that the shape relates, and `SpectralPage.cohomological r places` is the page `r`.

This is a drawing of the grading. No theorem here says which differentials are not zero, or that
the data of a `PILean.Algebra.SpectralSequence` belongs to a spectral sequence of Mathlib.

## Main results

* `SpectralPage.mem_arrows_ofShape`: the arrows are the pairs that the shape relates.
* `SpectralPage.arrow_of_d_ne_zero`: between the places drawn, a differential of Mathlib's page `r`
  that is not zero has an arrow.
* `SpectralPage.graded_iff_rel`: the core's check of the bidegrees (`SpectralPage.Graded`) says the
  same as Mathlib's shape.
* `kernel_step`, `image_step`: the numbers that the core computes for a class with a differential
  are the kernel and the image of the map between cyclic groups.
-/

namespace PILean.Algebra

open CategoryTheory

/-- The arrows of a page in the cohomological grading are where Mathlib's differentials can be. -/
theorem SpectralPage.graded_iff_rel (P : SpectralPage) (h : P.grading = .cohomological) :
    P.Graded ↔ ∀ a ∈ P.arrows, ∃ x ∈ P.classes[a.1]?, ∃ y ∈ P.classes[a.2]?,
      (ComplexShape.up' ((P.number, 1 - P.number) : ℤ × ℤ)).Rel x.place y.place := by
  simp only [Graded, h, Grading.shift, ComplexShape.up', Prod.ext_iff, eq_comm, Prod.fst_add,
    Prod.snd_add]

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

/-- There is an arrow from place `i` to place `j` exactly when the shape relates them. -/
theorem SpectralPage.mem_arrows_ofShape (r : ℕ) (c : ComplexShape (ℤ × ℤ)) [DecidableRel c.Rel]
    (places : List (ℤ × ℤ)) (i j : ℕ) :
    (i, j) ∈ (ofShape r c places).arrows ↔
      ∃ x y, places[i]? = some x ∧ places[j]? = some y ∧ c.Rel x y := by
  simp only [ofShape, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i', hi, j', hj, h⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    exact ⟨_, _, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨i, (List.getElem?_eq_some_iff.1 hx).1, j, (List.getElem?_eq_some_iff.1 hy).1, ?_⟩
    simp [hx, hy, h]

instance (v : ℤ × ℤ) : DecidableRel (ComplexShape.up' v).Rel :=
  fun x y => inferInstanceAs (Decidable (x + v = y))

/-- The page `r` of a cohomological spectral sequence on the given places. -/
def SpectralPage.cohomological (r : ℕ) (places : List (ℤ × ℤ)) : SpectralPage :=
  ofShape r (ComplexShape.up' (r, 1 - r)) places

/-- The arrows of `SpectralPage.cohomological` are the pairs of places that the shape of Mathlib's
page relates. -/
theorem SpectralPage.mem_arrows_cohomological (r : ℕ) (places : List (ℤ × ℤ)) (i j : ℕ) :
    (i, j) ∈ (cohomological r places).arrows ↔ ∃ x y, places[i]? = some x ∧
      places[j]? = some y ∧ (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel x y :=
  mem_arrows_ofShape r (ComplexShape.up' (r, 1 - r)) places i j

/-- Between places that are drawn, a differential of page `r` of a spectral sequence of Mathlib that
is not zero has an arrow. -/
theorem SpectralPage.arrow_of_d_ne_zero {C : Type*} [Category* C] [Abelian C] {r₀ : ℤ}
    (E : CohomologicalSpectralSequence C r₀) (r : ℕ) (hr : r₀ ≤ r) (places : List (ℤ × ℤ))
    {i j : ℕ} {x y : ℤ × ℤ} (hx : places[i]? = some x) (hy : places[j]? = some y)
    (h : (E.page r hr).d x y ≠ 0) : (i, j) ∈ (cohomological r places).arrows := by
  rw [mem_arrows_cohomological]
  refine ⟨x, y, hx, hy, ?_⟩
  by_contra hc
  exact h ((E.page r hr).shape x y hc)

/-- The generator that `kernelGen` gives: the multiple `t` of the generator of `ZMod m` is in the
kernel of the map to `ZMod n` that takes `1` to `c` exactly when `kernelGen n c` divides `t`. -/
theorem kernel_step (m n c : ℕ) (f : ZMod m →+ ZMod n) (hf : f 1 = c) (t : ℕ) :
    f t = 0 ↔ kernelGen n c ∣ t := by
  rw [← kernelGen_spec, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← hf]
  have : f (t : ZMod m) = t • f 1 := by rw [← map_nsmul, nsmul_one]
  rw [this, nsmul_eq_mul]

/-- The image of the same map: the multiple `z` of the generator of `ZMod n` is hit exactly when
`Nat.gcd c n` divides `z`. -/
theorem image_step (m n c : ℕ) (f : ZMod m →+ ZMod n) (hf : f 1 = c) (z : ℕ) :
    (z : ZMod n) ∈ f.range ↔ Nat.gcd c n ∣ z := by
  rw [← image_spec]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    have : f (x : ZMod m) = x • f 1 := by rw [← map_zsmul, zsmul_one]
    rw [this, hf, zsmul_eq_mul] at hx
    have h : ((z - c * x : ℤ) : ZMod n) = 0 := by push_cast; rw [← hx]; ring
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    exact ⟨x, y, by rw [← hy]; ring⟩
  · rintro ⟨x, y, h⟩
    refine ⟨(x : ZMod m), ?_⟩
    have : f (x : ZMod m) = x • f 1 := by rw [← map_zsmul, zsmul_one]
    rw [this, hf, zsmul_eq_mul]
    have := congrArg (Int.cast (R := ZMod n)) h
    push_cast at this
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at this
    rw [this]; ring

end PILean.Algebra
