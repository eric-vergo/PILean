/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import PILean.Picture.Geometry
import PILeanMathlib.RealCyc

/-!
# The real value of an exact number

`PILean.Picture.Scalar K` has the operations and the tests of a type `K` of exact numbers.
`RealScalar K` is the map `val : K → ℝ` to the real number that an element of `K` stands for, with
the laws for the operations and the tests. The module is about arithmetic, not about drawings. There
are instances for `ℚ`, `QSqrt d` (`d` not a square) and `RealCyc m`.

## Numbers in normal form

A number of `RealCyc m` is a list of coefficients, and `isZero`, `pos` and the product are right
only for a list in normal form. So the class has a predicate `Normal`. Every operation keeps it,
and the laws that need it have it as a hypothesis (`val_mul_of_normal`, `isZero_iff_of_normal`).
In `ℚ` and in `QSqrt d` every number is normal: this is the class `AllNormal K`, under which the
same laws have no hypothesis (`val_mul`, `isZero_iff`).

## How to use it

* For a lemma on the numbers of `ℚ` and `QSqrt d`, write
  `variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]` after `open RealScalar`. The laws
  are `simp` lemmas, which turn a statement about `K` into one about `ℝ`.
* For a number of `QSqrt d` that is written out, use `simp [val_qsqrt]`: `val_qsqrt` is not a `simp`
  lemma by itself, because the laws should meet a sum or a product first.
* For a lemma that holds over `RealCyc m` too, leave out `AllNormal K`, assume `Normal` of the
  numbers given (or `NormalPoint` of the points) and use the lemmas `…_of_normal`.
* A map from the points `K × K` to a plane of Mathlib is made from `val` of the two coordinates,
  for example `!₂[val p.1, val p.2]`, `⟨val p.1, val p.2⟩ : ℂ` or `![val p.1, val p.2]`.

## Main definitions

* `RealScalar`: the real value of the exact numbers of a type.
* `RealScalar.AllNormal`: every number of the field is in normal form.
* `RealScalar.NormalPoint`: both coordinates of a point are in normal form.

## Main results

* `RealScalar.val_mul`, `val_div`, `isZero_iff`, `pos_iff`, `val_injective`: the laws without a
  hypothesis; `val_add`, `val_sub`, `val_neg` and `val_ofRat` are fields of the class.
* `RealScalar.keq_iff`, `klt_iff`, `veq_iff`: the comparisons of `PILean.Picture.Vec`; the tests
  that fail are `isZero_eq_false_iff`, `pos_eq_false_iff`, `keq_eq_false_iff`, `klt_eq_false_iff`.
* `RealScalar.val_vdot`, `val_vcross`, `val_vnormSq`, `val_radiusSq`: the products and the lengths.
* `RealScalar.val_sqrt?`: a square root that a field gives is `Real.sqrt`.
* `RealScalar.val_rat`, `val_qsqrt`, `val_realCyc`: the values in the three fields.
-/

namespace PILean.Picture

open PILean.Exact Vec Geo

/-- Exact numbers as real numbers: `val x` is the real number that `x` stands for, and
the operations and the tests of `Scalar K` are those of `ℝ` on the values. -/
class RealScalar (K : Type) [Scalar K] where
  /-- The real number that `x` stands for. -/
  val : K → ℝ
  /-- The property that a number is in the form for which the tests are right. The operations keep
  it. -/
  Normal : K → Prop
  /-- A rational number is in normal form. -/
  normal_ofRat (q : ℚ) : Normal (Scalar.ofRat q)
  /-- A sum is in normal form. -/
  normal_add {x y : K} : Normal x → Normal y → Normal (x + y)
  /-- A difference is in normal form. -/
  normal_sub {x y : K} : Normal x → Normal y → Normal (x - y)
  /-- An opposite is in normal form. -/
  normal_neg {x : K} : Normal x → Normal (-x)
  /-- A product is in normal form. -/
  normal_mul {x y : K} : Normal x → Normal y → Normal (x * y)
  /-- A quotient is in normal form. -/
  normal_div {x y : K} : Normal x → Normal y → Normal (x / y)
  /-- A square root that the field gives is in normal form. -/
  normal_sqrt? {x r : K} : Scalar.sqrt? x = some r → Normal r
  /-- The value of a rational number is that number. -/
  val_ofRat (q : ℚ) : val (Scalar.ofRat q) = q
  /-- The value of a sum is the sum of the values. -/
  val_add (x y : K) : val (x + y) = val x + val y
  /-- The value of a difference is the difference of the values. -/
  val_sub (x y : K) : val (x - y) = val x - val y
  /-- The value of the opposite is the opposite of the value. -/
  val_neg (x : K) : val (-x) = -val x
  /-- The value of a product is the product of the values. -/
  val_mul_of_normal {x y : K} : Normal x → Normal y → val (x * y) = val x * val y
  /-- The value of a quotient is the quotient of the values; a quotient by zero is zero. -/
  val_div_of_normal {x y : K} : Normal x → Normal y → val (x / y) = val x / val y
  /-- The test for zero is right. -/
  isZero_iff_of_normal {x : K} : Normal x → (Scalar.isZero x = true ↔ val x = 0)
  /-- The test for a positive number is right. -/
  pos_iff_of_normal {x : K} : Normal x → (Scalar.pos x = true ↔ 0 < val x)
  /-- Two numbers in normal form with one value are equal. -/
  val_injective_of_normal {x y : K} : Normal x → Normal y → val x = val y → x = y
  /-- A square root that the field gives is the square root of the real numbers. -/
  val_sqrt? {x r : K} : Scalar.sqrt? x = some r → val r = √(val x)

namespace RealScalar

attribute [simp] val_ofRat val_add val_sub val_neg

/-- The property of a field that each of its numbers is in normal form, so that the laws of
`RealScalar` need no hypothesis. -/
class AllNormal (K : Type) [Scalar K] [RealScalar K] : Prop where
  /-- The number is in normal form. -/
  normal (x : K) : Normal x

/-! ### The laws of a field whose numbers are all normal -/

section AllNormal

variable {K : Type} [Scalar K] [RealScalar K] [AllNormal K]

/-- The value of a product is the product of the values. -/
@[simp] theorem val_mul (x y : K) : val (x * y) = val x * val y :=
  val_mul_of_normal (AllNormal.normal x) (AllNormal.normal y)

/-- The value of a quotient is the quotient of the values; a quotient by zero is zero. -/
@[simp] theorem val_div (x y : K) : val (x / y) = val x / val y :=
  val_div_of_normal (AllNormal.normal x) (AllNormal.normal y)

/-- `Scalar.isZero` holds exactly for the numbers with the value zero. -/
@[simp] theorem isZero_iff (x : K) : Scalar.isZero x = true ↔ val x = 0 :=
  isZero_iff_of_normal (AllNormal.normal x)

/-- `Scalar.pos` holds exactly for the numbers with a positive value. -/
@[simp] theorem pos_iff (x : K) : Scalar.pos x = true ↔ 0 < val x :=
  pos_iff_of_normal (AllNormal.normal x)

/-- `Scalar.isZero` fails exactly for the numbers with a value that is not zero. -/
@[simp] theorem isZero_eq_false_iff (x : K) : Scalar.isZero x = false ↔ val x ≠ 0 := by
  rw [← Bool.not_eq_true, isZero_iff]

/-- `Scalar.pos` fails exactly for the numbers with a value that is not positive. -/
@[simp] theorem pos_eq_false_iff (x : K) : Scalar.pos x = false ↔ val x ≤ 0 := by
  rw [← Bool.not_eq_true, pos_iff, not_lt]

/-- Two numbers with one value are equal. -/
theorem val_injective : Function.Injective (val : K → ℝ) := fun x y =>
  val_injective_of_normal (AllNormal.normal x) (AllNormal.normal y)

/-- Two values are equal exactly when the numbers are. -/
theorem val_inj {x y : K} : val x = val y ↔ x = y := val_injective.eq_iff

end AllNormal

/-! ### Constants, comparisons and vectors -/

section Vec

variable {K : Type} [Scalar K] [RealScalar K]

/-- The value of the zero of the field. -/
@[simp] theorem val_zero : val (Vec.zero : K) = 0 := by simp [Vec.zero]

/-- The value of the one of the field. -/
@[simp] theorem val_one : val (Vec.one : K) = 1 := by simp [Vec.one]

/-- The property that both coordinates of a point are in normal form. -/
def NormalPoint (p : K × K) : Prop := Normal p.1 ∧ Normal p.2

/-- The sum of two points in normal form is in normal form. -/
theorem NormalPoint.vadd {p q : K × K} (hp : NormalPoint p) (hq : NormalPoint q) :
    NormalPoint (vadd p q) :=
  ⟨normal_add hp.1 hq.1, normal_add hp.2 hq.2⟩

/-- The difference of two points in normal form is in normal form. -/
theorem NormalPoint.vsub {p q : K × K} (hp : NormalPoint p) (hq : NormalPoint q) :
    NormalPoint (vsub p q) :=
  ⟨normal_sub hp.1 hq.1, normal_sub hp.2 hq.2⟩

/-- A multiple of a point in normal form is in normal form. -/
theorem NormalPoint.vsmul {k : K} {p : K × K} (hk : Normal k) (hp : NormalPoint p) :
    NormalPoint (vsmul k p) :=
  ⟨normal_mul hk hp.1, normal_mul hk hp.2⟩

/-- `keq` holds exactly for numbers with equal values. -/
theorem keq_iff_of_normal {a b : K} (ha : Normal a) (hb : Normal b) :
    keq a b = true ↔ val a = val b := by
  rw [keq, isZero_iff_of_normal (normal_sub ha hb), val_sub, sub_eq_zero]

/-- `klt a b` holds exactly when the value of `a` is less than that of `b`. -/
theorem klt_iff_of_normal {a b : K} (ha : Normal a) (hb : Normal b) :
    klt a b = true ↔ val a < val b := by
  rw [klt, pos_iff_of_normal (normal_sub hb ha), val_sub, sub_pos]

/-- `veq` holds exactly for points whose coordinates have equal values. -/
theorem veq_iff_of_normal {p q : K × K} (hp : NormalPoint p) (hq : NormalPoint q) :
    veq p q = true ↔ val p.1 = val q.1 ∧ val p.2 = val q.2 := by
  rw [veq, Bool.and_eq_true, keq_iff_of_normal hp.1 hq.1, keq_iff_of_normal hp.2 hq.2]

/-- The value of the dot product. -/
theorem val_vdot_of_normal {p q : K × K} (hp : NormalPoint p) (hq : NormalPoint q) :
    val (vdot p q) = val p.1 * val q.1 + val p.2 * val q.2 := by
  rw [vdot, val_add, val_mul_of_normal hp.1 hq.1, val_mul_of_normal hp.2 hq.2]

/-- The value of the cross product. -/
theorem val_vcross_of_normal {p q : K × K} (hp : NormalPoint p) (hq : NormalPoint q) :
    val (vcross p q) = val p.1 * val q.2 - val p.2 * val q.1 := by
  rw [vcross, val_sub, val_mul_of_normal hp.1 hq.2, val_mul_of_normal hp.2 hq.1]

variable [AllNormal K]

/-- Every point is in normal form. -/
theorem normalPoint (p : K × K) : NormalPoint p := ⟨AllNormal.normal _, AllNormal.normal _⟩

/-- `keq` holds exactly for numbers with equal values. -/
@[simp] theorem keq_iff (a b : K) : keq a b = true ↔ val a = val b :=
  keq_iff_of_normal (AllNormal.normal a) (AllNormal.normal b)

/-- `klt a b` holds exactly when the value of `a` is less than that of `b`. -/
@[simp] theorem klt_iff (a b : K) : klt a b = true ↔ val a < val b :=
  klt_iff_of_normal (AllNormal.normal a) (AllNormal.normal b)

/-- `keq` fails exactly for numbers with different values. -/
@[simp] theorem keq_eq_false_iff (a b : K) : keq a b = false ↔ val a ≠ val b := by
  rw [← Bool.not_eq_true, keq_iff]

/-- `klt a b` fails exactly when the value of `b` is at most that of `a`. -/
@[simp] theorem klt_eq_false_iff (a b : K) : klt a b = false ↔ val b ≤ val a := by
  rw [← Bool.not_eq_true, klt_iff, not_lt]

/-- `veq` holds exactly for points whose coordinates have equal values. -/
@[simp] theorem veq_iff (p q : K × K) :
    veq p q = true ↔ val p.1 = val q.1 ∧ val p.2 = val q.2 :=
  veq_iff_of_normal (normalPoint p) (normalPoint q)

/-- The value of the dot product. -/
@[simp] theorem val_vdot (p q : K × K) :
    val (vdot p q) = val p.1 * val q.1 + val p.2 * val q.2 :=
  val_vdot_of_normal (normalPoint p) (normalPoint q)

/-- The value of the cross product. -/
@[simp] theorem val_vcross (p q : K × K) :
    val (vcross p q) = val p.1 * val q.2 - val p.2 * val q.1 :=
  val_vcross_of_normal (normalPoint p) (normalPoint q)

/-- The value of the square of the length. -/
@[simp] theorem val_vnormSq (p : K × K) : val (vnormSq p) = val p.1 ^ 2 + val p.2 ^ 2 := by
  rw [vnormSq, val_vdot, sq, sq]

/-- The value of the square of the radius: the square of the distance of the two points. -/
@[simp] theorem val_radiusSq (c p : K × K) :
    val (radiusSq c p) = (val p.1 - val c.1) ^ 2 + (val p.2 - val c.2) ^ 2 := by
  simp [radiusSq, vsub]

end Vec

/-! ### The rational numbers -/

/-- A square root that `ratSqrt?` gives is not negative. -/
theorem ratSqrt?_nonneg {q r : ℚ} (h : ratSqrt? q = some r) : 0 ≤ r := by
  unfold ratSqrt? at h
  simp only at h
  split_ifs at h
  cases h
  positivity

/-- The rational numbers as real numbers. -/
instance : RealScalar ℚ where
  val q := q
  Normal _ := True
  normal_ofRat _ := trivial
  normal_add _ _ := trivial
  normal_sub _ _ := trivial
  normal_neg _ := trivial
  normal_mul _ _ := trivial
  normal_div _ _ := trivial
  normal_sqrt? _ := trivial
  val_ofRat _ := rfl
  val_add := Rat.cast_add
  val_sub := Rat.cast_sub
  val_neg := Rat.cast_neg
  val_mul_of_normal _ _ := Rat.cast_mul _ _
  val_div_of_normal _ _ := Rat.cast_div _ _
  isZero_iff_of_normal {x} _ := by
    change (x == 0) = true ↔ _
    simp
  pos_iff_of_normal {x} _ := by
    change decide (0 < x) = true ↔ _
    simp
  val_injective_of_normal _ _ h := Rat.cast_injective h
  val_sqrt? {x r} h := by
    have h1 : r * r = x := ratSqrt?_sq h
    have h0 : (0 : ℝ) ≤ r := by exact_mod_cast ratSqrt?_nonneg h
    rw [← h1, Rat.cast_mul, Real.sqrt_mul_self h0]

instance : AllNormal ℚ := ⟨fun _ => trivial⟩

/-- The value of a rational number is its cast. -/
@[simp] theorem val_rat (q : ℚ) : val q = (q : ℝ) := rfl

/-! ### The quadratic fields -/

section QSqrt

variable {d : ℕ}

/-- Two numbers of `ℚ(√d)` with equal parts are equal. -/
private theorem ext_parts {x y : QSqrt d} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; rw [ha, hb]

/-- An alternative that gives a value has it from one of its two sides. -/
private theorem orElse_some {α : Type} {o p : Option α} {r : α}
    (h : (o.orElse fun _ => p) = some r) : o = some r ∨ p = some r := by
  cases o with
  | none => exact .inr h
  | some _ => exact .inl h

/-- A square root that `QSqrtField.sqrt?` gives is one. -/
private theorem sqrt?_sq [QSqrt.NonSquare d] {v r : QSqrt d}
    (h : QSqrtField.sqrt? v = some r) : r * r = v := by
  have check : ∀ (s : QSqrt d) (r : QSqrt d),
      (let s := if QSqrt.nonneg s then s else s.neg; if s.mul s = v then some s else none) =
          some r →
      r * r = v := by
    intro s r h
    simp only at h
    generalize (if QSqrt.nonneg s then s else s.neg) = t at h
    by_cases e : t.mul t = v
    · rw [ite_eq_left e] at h; cases h; exact e
    · rw [ite_eq_right e] at h; cases h
  unfold QSqrtField.sqrt? at h
  simp only at h
  split at h
  · next hb =>
    split at h
    · next q hq =>
      cases h
      have := ratSqrt?_sq hq
      apply ext_parts
      · change q * q + d * 0 * 0 = v.a; grind
      · change q * 0 + 0 * q = v.b; grind
    · obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.mp h
      exact check _ _ hq
  · obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.mp h
    have try_ : ∀ x2, (ratSqrt? x2).bind (fun x => if x = 0 then none else
        (let s := if QSqrt.nonneg (⟨x, v.b / (2 * x)⟩ : QSqrt d) then ⟨x, v.b / (2 * x)⟩
          else QSqrt.neg ⟨x, v.b / (2 * x)⟩; if s.mul s = v then some s else none)) = some r →
        r * r = v := by
      intro x2 h
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp h
      split at hx
      · cases hx
      · exact check _ _ hx
    rcases orElse_some hn with h | h
    · exact try_ _ h
    · exact try_ _ h

/-- The real number `a + b √d`. -/
noncomputable def qsqrtVal (x : QSqrt d) : ℝ := x.a + x.b * √(d : ℝ)

private theorem sqrt_mul_sqrt : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt (Nat.cast_nonneg d)

private theorem qsqrtVal_mul (x y : QSqrt d) :
    qsqrtVal (x.mul y) = qsqrtVal x * qsqrtVal y := by
  simp only [qsqrtVal, QSqrt.mul]
  push_cast
  linear_combination -(x.b : ℝ) * y.b * sqrt_mul_sqrt (d := d)

variable [N : QSqrt.NonSquare d]

/-- The square root of a `d` that is not a square is irrational. -/
theorem irrational_sqrt_of_nonSquare (d : ℕ) [N : QSqrt.NonSquare d] : Irrational √(d : ℝ) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨r, rfl⟩
  have := N.not_square
  simp [QSqrt.isSquare] at this

private theorem qsqrtVal_eq_zero (x : QSqrt d) : qsqrtVal x = 0 ↔ x.a = 0 ∧ x.b = 0 := by
  constructor
  · intro h
    by_cases hb : x.b = 0
    · simpa [qsqrtVal, hb] using h
    · refine absurd ⟨-x.a / x.b, ?_⟩ (irrational_sqrt_of_nonSquare d)
      have hb' : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
      unfold qsqrtVal at h
      push_cast
      field_simp
      linarith
  · rintro ⟨h, h'⟩
    simp [qsqrtVal, h, h']

private theorem nonneg_iff (x : QSqrt d) : QSqrt.nonneg x = true ↔ 0 ≤ qsqrtVal x := by
  have hs : (0 : ℝ) ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hq := sqrt_mul_sqrt (d := d)
  have hsq : ((x.b : ℝ) * √(d : ℝ)) ^ 2 = d * x.b * x.b := by
    linear_combination (x.b : ℝ) * x.b * hq
  have cast1 : (d * x.b * x.b ≤ x.a * x.a) ↔ ((x.b : ℝ) * √(d : ℝ)) ^ 2 ≤ (x.a : ℝ) ^ 2 := by
    rw [hsq, sq]
    exact_mod_cast Iff.rfl
  have cast2 : (x.a * x.a ≤ d * x.b * x.b) ↔ (x.a : ℝ) ^ 2 ≤ ((x.b : ℝ) * √(d : ℝ)) ^ 2 := by
    rw [hsq, sq]
    exact_mod_cast Iff.rfl
  unfold QSqrt.nonneg
  split_ifs with h1 h2 h3
  · simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨ha, hb⟩ := h1
    simp only [true_iff, qsqrtVal]
    positivity
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← qsqrtVal_eq_zero]
    have ha : (x.a : ℝ) ≤ 0 := by exact_mod_cast h2.1
    have hb : (x.b : ℝ) * √(d : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2.2) hs
    exact ⟨fun h => h.ge, fun h => le_antisymm (add_nonpos ha hb) h⟩
  · simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h1
    have hb : (x.b : ℝ) * √(d : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (h1 h3.le).le) hs
    have ha : (0 : ℝ) < x.a := by exact_mod_cast h3
    simp only [ge_iff_le, decide_eq_true_eq]
    rw [cast1, sq_le_sq, abs_of_pos ha, abs_of_nonpos hb, qsqrtVal]
    constructor <;> intro h <;> linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le, gt_iff_lt, not_lt] at h2 h3
    have hb : 0 ≤ (x.b : ℝ) * √(d : ℝ) := mul_nonneg (by exact_mod_cast (h2 h3).le) hs
    have ha : (x.a : ℝ) ≤ 0 := by exact_mod_cast h3
    simp only [ge_iff_le, decide_eq_true_eq]
    rw [cast2, sq_le_sq, abs_of_nonpos ha, abs_of_nonneg hb, qsqrtVal]
    constructor <;> intro h <;> linarith

private theorem qsqrtVal_div (x y : QSqrt d) :
    qsqrtVal (QSqrtField.div x y) = qsqrtVal x / qsqrtVal y := by
  by_cases hy : qsqrtVal y = 0
  · obtain ⟨h1, h2⟩ := (qsqrtVal_eq_zero y).1 hy
    simp [QSqrtField.div, QSqrt.mul, QSqrt.conj, QSqrt.norm, qsqrtVal, h1, h2]
  · have hn : (y.norm : ℝ) = qsqrtVal y * qsqrtVal y.conj := by
      simp only [QSqrt.norm, QSqrt.conj, qsqrtVal]
      push_cast
      linear_combination (y.b : ℝ) * y.b * sqrt_mul_sqrt (d := d)
    have hc : qsqrtVal y.conj ≠ 0 := by
      rw [qsqrtVal_eq_zero] at hy
      rw [ne_eq, qsqrtVal_eq_zero]
      simpa [QSqrt.conj] using hy
    have h : qsqrtVal (QSqrtField.div x y) = qsqrtVal (x.mul y.conj) / y.norm := by
      simp only [QSqrtField.div, qsqrtVal]
      push_cast
      ring
    rw [h, hn, qsqrtVal_mul]
    field_simp

/-- A square root that `QSqrtField.sqrt?` gives is not negative. -/
private theorem sqrt?_nonneg {v r : QSqrt d} (h : QSqrtField.sqrt? v = some r) :
    0 ≤ qsqrtVal r := by
  have check : ∀ s r : QSqrt d,
      (let s := if QSqrt.nonneg s then s else s.neg; if s.mul s = v then some s else none) =
          some r → 0 ≤ qsqrtVal r := by
    intro s r h
    simp only at h
    split_ifs at h with h1 h2 h2 <;> cases h
    · exact (nonneg_iff _).1 h1
    · have := mt (nonneg_iff _).2 h1
      have e : qsqrtVal s.neg = -qsqrtVal s := by simp [qsqrtVal, QSqrt.neg]; ring
      rw [e]
      linarith
  unfold QSqrtField.sqrt? at h
  simp only at h
  split at h
  · split at h
    · next q hq =>
      cases h
      simpa [qsqrtVal] using ratSqrt?_nonneg hq
    · obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.mp h
      exact check _ _ hq
  · obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.orElse_eq_or, Option.or_eq_some_iff] at hn
    rcases hn with h | ⟨-, h⟩
    all_goals
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp h
      split at hx
      · cases hx
      · exact check _ _ hx

/-- The numbers `a + b √d` as real numbers, for a `d` that is not a square. -/
noncomputable instance : RealScalar (QSqrt d) where
  val := qsqrtVal
  Normal _ := True
  normal_ofRat _ := trivial
  normal_add _ _ := trivial
  normal_sub _ _ := trivial
  normal_neg _ := trivial
  normal_mul _ _ := trivial
  normal_div _ _ := trivial
  normal_sqrt? _ := trivial
  val_ofRat q := by
    change qsqrtVal (QSqrt.ofRat q) = _
    simp [qsqrtVal, QSqrt.ofRat]
  val_add x y := by
    change qsqrtVal (QSqrt.add x y) = _
    simp [qsqrtVal, QSqrt.add]
    ring
  val_sub x y := by
    change qsqrtVal (QSqrt.sub x y) = _
    simp [qsqrtVal, QSqrt.sub]
    ring
  val_neg x := by
    change qsqrtVal (QSqrt.neg x) = _
    simp [qsqrtVal, QSqrt.neg]
    ring
  val_mul_of_normal {x y} _ _ := qsqrtVal_mul x y
  val_div_of_normal {x y} _ _ := qsqrtVal_div x y
  isZero_iff_of_normal {x} _ := by
    change (x.a == 0 && x.b == 0) = true ↔ _
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, qsqrtVal_eq_zero]
  pos_iff_of_normal {x} _ := by
    change (QSqrt.nonneg x && !(x.a == 0 && x.b == 0)) = true ↔ _
    rw [Bool.and_eq_true, nonneg_iff, Bool.not_eq_true', Bool.eq_false_iff, Ne, Bool.and_eq_true,
      beq_iff_eq, beq_iff_eq, ← qsqrtVal_eq_zero, lt_iff_le_and_ne, ne_comm]
  val_injective_of_normal {x y} _ _ h := by
    have h0 : qsqrtVal (QSqrt.sub x y) = 0 := by
      simp only [qsqrtVal, QSqrt.sub] at h ⊢
      push_cast
      linear_combination h
    obtain ⟨ha, hb⟩ := (qsqrtVal_eq_zero _).1 h0
    exact ext_parts (sub_eq_zero.1 ha) (sub_eq_zero.1 hb)
  val_sqrt? {x r} h := by
    have h1 : r.mul r = x := sqrt?_sq h
    rw [← h1, qsqrtVal_mul, Real.sqrt_mul_self (sqrt?_nonneg h)]

instance : AllNormal (QSqrt d) := ⟨fun _ => trivial⟩

/-- The value of a number of `ℚ(√d)`. -/
theorem val_qsqrt (x : QSqrt d) : val x = x.a + x.b * √(d : ℝ) := rfl

end QSqrt

/-! ### The fields of the regular polygons -/

section RealCyc

variable {m : ℕ}

/-- The numbers of the field of the regular polygons as real numbers (`RealCyc.val`). Their normal
form is `RealCyc.Normal`. -/
noncomputable instance : RealScalar (RealCyc m) where
  val := RealCyc.val
  Normal := RealCyc.Normal
  normal_ofRat := RealCyc.normal_ofRat
  normal_add := RealCyc.normal_add
  normal_sub := RealCyc.normal_sub
  normal_neg := RealCyc.normal_neg
  normal_mul := RealCyc.normal_mul
  normal_div := RealCyc.normal_scalar_div
  normal_sqrt? h := (RealCyc.sqrt?_spec h).1
  val_ofRat := RealCyc.val_scalar_ofRat
  val_add := RealCyc.val_scalar_add
  val_sub := RealCyc.val_scalar_sub
  val_neg := RealCyc.val_scalar_neg
  val_mul_of_normal {x _} _ hy := RealCyc.val_scalar_mul x hy
  val_div_of_normal {x _} _ hy := RealCyc.val_scalar_div x hy
  isZero_iff_of_normal := RealCyc.isZero_iff
  pos_iff_of_normal := RealCyc.pos_iff
  val_injective_of_normal := RealCyc.val_injective
  val_sqrt? := RealCyc.val_sqrt?

/-- The value of a number of `RealCyc m`. -/
theorem val_realCyc (x : RealCyc m) : val x = RealCyc.val x := rfl

/-- The normal form of `RealScalar` is that of `RealCyc m`, which can be decided. -/
theorem normal_realCyc (x : RealCyc m) : Normal x ↔ RealCyc.Normal x := Iff.rfl

instance (x : RealCyc m) : Decidable (Normal x) :=
  inferInstanceAs (Decidable (RealCyc.Normal x))

end RealCyc

end RealScalar

end PILean.Picture
