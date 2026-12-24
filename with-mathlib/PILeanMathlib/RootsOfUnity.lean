/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.PathTrace

/-!
# Roots of unity

`drawRootsOfUnity n` draws the complex numbers `z` with `z ^ n = 1` at their exact places, which are
the vertices of the regular `n`-gon in the unit circle, and gives the primitive ones an accent.

## Main results

* `point_vertex`: the dot `k` is at `exp (2πik/n)`.
* `exists_point_vertex_iff`: a complex number is the place of a dot exactly when `z ^ n = 1`.
* `isPrimitiveRoot_point_vertex_iff`: a dot has the accent exactly when it is a primitive root.
-/

namespace PILeanMathlib

open PILean PILean.Exact PILean.Picture PathTrace

/-- The vertex `k` of the regular `n`-gon is the number `exp (2πik/n)`. -/
theorem point_vertex {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    point (vertex n k : PolygonField n × PolygonField n) =
      Complex.exp (2 * Real.pi * Complex.I * (k / n)) := by
  obtain ⟨-, h1, h2⟩ := RealCyc.val_vertex hn k
  rw [show (2 * Real.pi * Complex.I * (k / n) : ℂ) =
    ((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I by push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, ← h1]
    rfl
  · rw [Complex.exp_ofReal_mul_I_im, ← h2]
    rfl

/-- **The dots are the roots of unity.** A complex number is the place of one of the `n` dots
exactly when its `n`-th power is 1. -/
theorem exists_point_vertex_iff {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    (∃ k < n, z = point (vertex n k : PolygonField n × PolygonField n)) ↔ z ^ n = 1 := by
  have : NeZero n := ⟨hn⟩
  constructor
  · rintro ⟨k, -, rfl⟩
    rw [point_vertex hn, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by field_simp; push_cast; ring⟩
  · intro h
    obtain ⟨i, hi, hz⟩ := (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h
    refine ⟨i, hi, ?_⟩
    rw [point_vertex hn, ← hz, ← Complex.exp_nat_mul]
    congr 1
    ring

/-- **The accent marks the primitive roots**: the condition of `rootOfUnity` for the accent is that
the number is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_point_vertex_iff {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    IsPrimitiveRoot (point (vertex n k : PolygonField n × PolygonField n)) n ↔ k.Coprime n := by
  rw [← (Complex.isPrimitiveRoot_exp n hn).pow_iff_coprime (Nat.pos_of_ne_zero hn) k,
    point_vertex hn, ← Complex.exp_nat_mul,
    show (2 * Real.pi * Complex.I * (k / n) : ℂ) = k * (2 * Real.pi * Complex.I / n) by ring]

end PILeanMathlib
