/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Geometry

/-!
# The laws of the numbers of a picture

`Scalar` gives the operations that the picture core computes with. `LawfulScalar` states that
these operations are those of a field: it holds a field structure on the numbers (the class
`Lean.Grind.Field` of Lean's library, with its laws as propositions) and the statements that the
operations of `Scalar` are the operations of that field, that `isZero` holds exactly for zero,
and that a square root that `sqrt?` gives is one.

Under these laws the constructions of `PILean.Picture.Geo` are correct for every field, not for
one field at a time.

## Main definitions

* `LawfulScalar`: the laws, with an instance for the rationals.

## Main results

* `Geo.between_zero`, `Geo.between_one`, `Geo.between_collinear`: the point between two points.
* `Geo.foot_collinear`, `Geo.foot_perp`: the foot of a perpendicular is on the line, and the
  segment to it is perpendicular to the line.
* `Geo.reflectPoint_midpoint`, `Geo.reflectLine_foot`: a point and its reflection are opposite
  about the center, and about the foot on the line.
* `Geo.lineMeet?_collinear`: the point where two lines meet is on both lines.

## Implementation notes

The field `ℚ(√d)` has no instance here: that a number of it that is not zero has an inverse
needs that `√d` is irrational for a `d` that is not a square, which is not proved in this
library.
-/

namespace PILean.Picture

open Vec Geo

/-! ### The operations of a field, by name

A law of `LawfulScalar` states them beside the operations of `Scalar`. -/

namespace Law

variable {K : Type} [Lean.Grind.Field K]

/-- The sum in the field. -/
def add (a b : K) : K := a + b

/-- The difference in the field. -/
def sub (a b : K) : K := a - b

/-- The product in the field. -/
def mul (a b : K) : K := a * b

/-- The opposite in the field. -/
def neg (a : K) : K := -a

/-- The quotient in the field. -/
def div (a b : K) : K := a / b

/-- The zero of the field. -/
def zero : K := 0

/-- The point between, in the field: at the parameter zero it is the first point. -/
theorem between_zero (p q : K) : p + 0 * (q - p) = p := by grind

/-- The point between, in the field: at the parameter one it is the second point. -/
theorem between_one (p q : K) : p + 1 * (q - p) = q := by grind

/-- The point between two points is on their line, in the field. -/
theorem between_collinear (p1 p2 q1 q2 t : K) :
    (q1 - p1) * (p2 + t * (q2 - p2) - p2) - (q2 - p2) * (p1 + t * (q1 - p1) - p1) = 0 := by grind

/-- The foot is on the line, in the field. -/
theorem foot_collinear (p1 p2 a1 a2 b1 b2 : K) :
    (b1 - a1) * (a2 + ((p1 - a1) * (b1 - a1) + (p2 - a2) * (b2 - a2)) /
        ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2)) * (b2 - a2) - a2) -
      (b2 - a2) * (a1 + ((p1 - a1) * (b1 - a1) + (p2 - a2) * (b2 - a2)) /
        ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2)) * (b1 - a1) - a1) = 0 := by grind

/-- The segment to the foot is perpendicular to the line, in the field. -/
theorem foot_perp (p1 p2 a1 a2 b1 b2 : K)
    (h : ¬ (b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2) = 0) :
    (p1 - (a1 + ((p1 - a1) * (b1 - a1) + (p2 - a2) * (b2 - a2)) /
        ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2)) * (b1 - a1))) * (b1 - a1) +
      (p2 - (a2 + ((p1 - a1) * (b1 - a1) + (p2 - a2) * (b2 - a2)) /
        ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2)) * (b2 - a2))) * (b2 - a2) = 0 := by grind

/-- A number and what another number has more than it add up to the other, in the field. -/
theorem add_sub_self (a b : K) : a + (b - a) = b := by grind

/-- Two numbers whose difference is zero are equal, in the field. -/
theorem eq_of_sub_zero (a b : K) (h : b - a = 0) : a = b := by grind

/-- A point and its reflection in a point are opposite about it, in the field. -/
theorem reflect_mid (p o : K) : o + o - p - o = o - p := by grind

/-- The point where two lines meet is on the first line, in the field. -/
theorem meet_first (a1 a2 u1 u2 t : K) :
    u1 * (a2 + t * u2 - a2) - u2 * (a1 + t * u1 - a1) = 0 := by grind

/-- The point where two lines meet is on the second line, in the field. -/
theorem meet_second (a1 a2 c1 c2 u1 u2 v1 v2 : K) (h : ¬ u1 * v2 - u2 * v1 = 0) :
    v1 * (a2 + ((c1 - a1) * v2 - (c2 - a2) * v1) / (u1 * v2 - u2 * v1) * u2 - c2) -
      v2 * (a1 + ((c1 - a1) * v2 - (c2 - a2) * v1) / (u1 * v2 - u2 * v1) * u1 - c1) = 0 := by
  grind

end Law

/-- The laws of the numbers of a picture: the operations of `Scalar` are those of a field. -/
class LawfulScalar (K : Type) [Scalar K] where
  /-- The field structure, with its laws. -/
  field : Lean.Grind.Field K
  /-- The sum of `Scalar` is the sum of the field. -/
  add_eq : ∀ a b : K, a + b = Law.add a b
  /-- The difference of `Scalar` is the difference of the field. -/
  sub_eq : ∀ a b : K, a - b = Law.sub a b
  /-- The product of `Scalar` is the product of the field. -/
  mul_eq : ∀ a b : K, a * b = Law.mul a b
  /-- The opposite of `Scalar` is the opposite of the field. -/
  neg_eq : ∀ a : K, -a = Law.neg a
  /-- The quotient of `Scalar` is the quotient of the field. -/
  div_eq : ∀ a b : K, a / b = Law.div a b
  /-- `isZero` holds exactly for the zero of the field. -/
  isZero_iff : ∀ a : K, Scalar.isZero a = true ↔ a = Law.zero
  /-- The rational zero is the zero of the field. -/
  ofRat_zero : Scalar.ofRat 0 = (Law.zero : K)
  /-- A square root that `sqrt?` gives is one. -/
  sqrt?_sq : ∀ a r : K, Scalar.sqrt? a = some r → Law.mul r r = a

/-- The rationals are a lawful field of numbers. -/
instance : LawfulScalar Rat where
  field := inferInstance
  add_eq _ _ := rfl
  sub_eq _ _ := rfl
  mul_eq _ _ := rfl
  neg_eq _ := rfl
  div_eq _ _ := rfl
  isZero_iff a := by show (a == 0) = true ↔ a = 0; simp
  ofRat_zero := rfl
  sqrt?_sq _ _ h := ratSqrt?_sq h

namespace Geo

variable {K : Type} [Scalar K] [L : LawfulScalar K]

/-- The point between two points on their line: the cross product of `q - p` and
`between p q t - p` is zero. -/
theorem between_collinear (p q : K × K) (t : K) :
    Scalar.isZero (vcross (vsub q p) (vsub (between p q t) p)) = true := by
  letI := L.field
  rw [L.isZero_iff]
  simp only [between, vcross, vsub, L.add_eq, L.sub_eq, L.mul_eq]
  exact Law.between_collinear ..

/-- The foot of the perpendicular from `p` to the line through `a` and `b` is on the line. -/
theorem foot_collinear (p a b : K × K) :
    Scalar.isZero (vcross (vsub b a) (vsub (foot p a b) a)) = true := by
  letI := L.field
  rw [L.isZero_iff]
  simp only [foot, vcross, vdot, vsub, L.add_eq, L.sub_eq, L.mul_eq, L.div_eq]
  exact Law.foot_collinear ..

/-- The segment from `p` to the foot of its perpendicular on the line through two different
points `a` and `b` is perpendicular to the line. -/
theorem foot_perp (p a b : K × K) (h : Scalar.isZero (vnormSq (vsub b a)) = false) :
    Scalar.isZero (vdot (vsub p (foot p a b)) (vsub b a)) = true := by
  letI := L.field
  rw [L.isZero_iff]
  have h' : ¬ vnormSq (vsub b a) = Law.zero := by
    intro e; rw [← L.isZero_iff] at e; rw [e] at h; cases h
  simp only [foot, vnormSq, vdot, vsub, L.add_eq, L.sub_eq, L.mul_eq, L.div_eq] at h' ⊢
  exact Law.foot_perp _ _ _ _ _ _ h'

/-- A point and its reflection in the point `o` are opposite about `o`: `p' - o = o - p`. -/
theorem reflectPoint_opposite (p o : K × K) :
    vsub (reflectPoint p o) o = vsub o p := by
  letI := L.field
  simp only [reflectPoint, vsub, L.add_eq, L.sub_eq]
  exact Prod.ext (Law.reflect_mid ..) (Law.reflect_mid ..)

/-- A point and its reflection in a line are opposite about the foot of the point on the line. -/
theorem reflectLine_opposite (p a b : K × K) :
    vsub (reflectLine p a b) (foot p a b) = vsub (foot p a b) p :=
  reflectPoint_opposite p (foot p a b)

/-- The point where the line through `a` and `b` meets the line through `c` and `d` is on both
lines. -/
theorem lineMeet?_collinear (a b c d m : K × K) (h : lineMeet? a b c d = some m) :
    Scalar.isZero (vcross (vsub b a) (vsub m a)) = true ∧
      Scalar.isZero (vcross (vsub d c) (vsub m c)) = true := by
  letI := L.field
  unfold lineMeet? at h
  simp only at h
  split at h
  · cases h
  · next hz =>
    cases h
    have hz' : ¬ vcross (vsub b a) (vsub d c) = Law.zero := by
      intro e; rw [← L.isZero_iff] at e; exact hz e
    rw [L.isZero_iff, L.isZero_iff]
    simp only [vcross, vsub, L.add_eq, L.sub_eq, L.mul_eq, L.div_eq] at hz' ⊢
    exact ⟨Law.meet_first .., Law.meet_second _ _ _ _ _ _ _ _ hz'⟩

end Geo

end PILean.Picture
