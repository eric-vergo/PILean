/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import PILeanMathlib.RealValue

/-!
# The exact fields of a picture as fields of Mathlib

A picture is written over a field of exact numbers. An object of Mathlib over such a field, for
example `Affine.Triangle K (K × K)`, needs the field structure of Mathlib. `ℚ` has it. This module
gives it to `QSqrt d`, the field `ℚ(√d)`.

The structure on `QSqrt d` is a scoped instance: write `open scoped PILean.Picture.ExactField` to
use it.

## Main definitions

* `ExactField.instFieldQSqrt`: the field `ℚ(√d)`.
-/

namespace PILean.Picture

open PILean.Exact RealScalar

namespace ExactField

variable {d : ℕ} [QSqrt.NonSquare d]

private theorem val_zero' : val (⟨0, 0⟩ : QSqrt d) = 0 := by simp [val_qsqrt]

private theorem val_one' : val (⟨1, 0⟩ : QSqrt d) = 1 := by simp [val_qsqrt]

/-- The field `ℚ(√d)`, for a `d` that is not a square. Its sum, product, opposite and quotient are
those of the picture. -/
scoped instance instFieldQSqrt : Field (QSqrt d) where
  add := (· + ·)
  sub := (· - ·)
  neg := (- ·)
  mul := (· * ·)
  div := (· / ·)
  inv x := ⟨1, 0⟩ / x
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _
  add_assoc x y z := val_injective <| by
    change val (x + y + z) = val (x + (y + z))
    simp [add_assoc]
  zero_add x := val_injective <| by
    change val (⟨0, 0⟩ + x) = val x
    simp [val_zero']
  add_zero x := val_injective <| by
    change val (x + (⟨0, 0⟩ : QSqrt d)) = val x
    simp [val_zero']
  add_comm x y := val_injective <| by
    change val (x + y) = val (y + x)
    simp [add_comm]
  neg_add_cancel x := val_injective <| by
    change val (-x + x) = val (⟨0, 0⟩ : QSqrt d)
    simp [val_zero']
  sub_eq_add_neg x y := val_injective <| by
    change val (x - y) = val (x + -y)
    simp [sub_eq_add_neg]
  mul_assoc x y z := val_injective <| by
    change val (x * y * z) = val (x * (y * z))
    simp [mul_assoc]
  one_mul x := val_injective <| by
    change val (⟨1, 0⟩ * x) = val x
    simp [val_one']
  mul_one x := val_injective <| by
    change val (x * (⟨1, 0⟩ : QSqrt d)) = val x
    simp [val_one']
  mul_comm x y := val_injective <| by
    change val (x * y) = val (y * x)
    simp [mul_comm]
  zero_mul x := val_injective <| by
    change val (⟨0, 0⟩ * x) = val (⟨0, 0⟩ : QSqrt d)
    simp [val_zero']
  mul_zero x := val_injective <| by
    change val (x * (⟨0, 0⟩ : QSqrt d)) = val (⟨0, 0⟩ : QSqrt d)
    simp [val_zero']
  left_distrib x y z := val_injective <| by
    change val (x * (y + z)) = val (x * y + x * z)
    simp [mul_add]
  right_distrib x y z := val_injective <| by
    change val ((x + y) * z) = val (x * z + y * z)
    simp [add_mul]
  div_eq_mul_inv x y := val_injective <| by
    change val (x / y) = val (x * (⟨1, 0⟩ / y))
    simp [val_one', div_eq_mul_inv]
  exists_pair_ne := ⟨(⟨0, 0⟩ : QSqrt d), (⟨1, 0⟩ : QSqrt d), fun h => zero_ne_one' ℝ <| by
    rw [← val_zero' (d := d), h, val_one']⟩
  mul_inv_cancel x hx := val_injective <| by
    have : val x ≠ 0 := fun h => hx (val_injective (h.trans val_zero'.symm))
    change val (x * (⟨1, 0⟩ / x)) = val (⟨1, 0⟩ : QSqrt d)
    simp [val_one', this]
  inv_zero := val_injective <| by
    change val (⟨1, 0⟩ / (⟨0, 0⟩ : QSqrt d)) = val (⟨0, 0⟩ : QSqrt d)
    simp [val_zero']

end ExactField

end PILean.Picture
