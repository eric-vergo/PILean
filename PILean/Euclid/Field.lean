/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Lawful

/-!
# The rationals and the square roots in a lawful field

`LawfulScalar` states that the operations of a picture's numbers are those of a field. The theorems
on constructions need two more things.

* `LawfulOfRat`: the rationals sit in the field by a homomorphism (`Scalar.ofRat`). So a half is a
  half, and the field has characteristic zero.
* The field `ℚ(√d)` is lawful for each `d` that is not a square. The proof has one point: the
  norm `a² - d b²` of a number that is not zero is not zero, because no rational has the square
  `d`.

With these instances, a theorem on constructions holds over `ℚ`, over `ℚ(√2)`, over `ℚ(√3)` and
over every other field of the picture core that is exact.

## Main definitions

* `LawfulOfRat`: the laws of the rationals inside the field, with instances for `Rat` and `QSqrt d`.
* `scalar_laws`: the tactic that writes a statement on `Scalar` as one on the field.

## Main results

* `QSqrtField.sq_ne`: no rational has the square `d`, for a `d` that is not a square.
* the instances `LawfulScalar (QSqrt d)` and `LawfulOfRat (QSqrt d)`.
-/

namespace PILean.Picture

open Vec PILean.Exact

/-- The one of the field, by name. -/
def Law.one {K : Type} [Lean.Grind.Field K] : K := 1

/-- The rationals are in the field: `Scalar.ofRat` takes one to one, sums to sums and products to
products. -/
class LawfulOfRat (K : Type) [Scalar K] [L : LawfulScalar K] : Prop where
  /-- The rational one is the one of the field. -/
  ofRat_one : Scalar.ofRat 1 = @Law.one K L.field
  /-- A sum of rationals is a sum in the field. -/
  ofRat_add : ∀ p q : Rat, (Scalar.ofRat (p + q) : K) = Scalar.ofRat p + Scalar.ofRat q
  /-- A product of rationals is a product in the field. -/
  ofRat_mul : ∀ p q : Rat, (Scalar.ofRat (p * q) : K) = Scalar.ofRat p * Scalar.ofRat q

instance : LawfulOfRat Rat where
  ofRat_one := rfl
  ofRat_add _ _ := rfl
  ofRat_mul _ _ := rfl

/-- Writes every operation of `Scalar` in the goal and in the hypotheses as the operation of the
field that `LawfulScalar` gives. The field must be an instance in the context:
`letI := LawfulScalar.field (K := K)`. -/
macro "scalar_laws" : tactic => `(tactic|
  (simp only [LawfulScalar.isZero_iff, LawfulScalar.ofRat_zero, LawfulOfRat.ofRat_one,
      LawfulScalar.add_eq, LawfulScalar.sub_eq, LawfulScalar.mul_eq, LawfulScalar.neg_eq,
      LawfulScalar.div_eq] at *
   simp only [Law.add, Law.sub, Law.mul, Law.neg, Law.div, Law.zero, Law.one] at *))

section OfRat

variable (K : Type) [Scalar K] [L : LawfulScalar K] [LawfulOfRat K]

/-- Two is one and one. -/
theorem ofRat_two : (Scalar.ofRat 2 : K) = Scalar.ofRat 1 + Scalar.ofRat 1 := by
  rw [← LawfulOfRat.ofRat_add]; exact congrArg _ (by decide +kernel)

/-- A half and a half are one. -/
theorem ofRat_half : (Scalar.ofRat (1 / 2) : K) + Scalar.ofRat (1 / 2) = Scalar.ofRat 1 := by
  rw [← LawfulOfRat.ofRat_add]; exact congrArg _ (by decide +kernel)

/-- Three thirds are one. -/
theorem ofRat_third : (Scalar.ofRat (1 / 3) : K) + Scalar.ofRat (1 / 3) + Scalar.ofRat (1 / 3) =
    Scalar.ofRat 1 := by
  rw [← LawfulOfRat.ofRat_add, ← LawfulOfRat.ofRat_add]; exact congrArg _ (by decide +kernel)

end OfRat

/-! ### ℚ(√d) -/

namespace QSqrtField

variable {d : Nat}

/-- A rational times its denominator is its numerator. -/
theorem num_eq (r : Rat) : r * (r.den : Rat) = (r.num : Rat) := by
  have h : (r.num : Rat) / (r.den : Rat) = r := by
    rw [← Rat.mkRat_eq_div]; exact Rat.mkRat_self r
  have hd : (r.den : Rat) ≠ 0 := fun e => r.den_nz (Rat.natCast_inj.mp e)
  generalize (r.num : Rat) = n at h ⊢
  generalize (r.den : Rat) = m at h hd ⊢
  subst h; grind

/-- A rational whose square is a natural number is, up to its sign, a natural number. -/
theorem isSquare_of_sq {r : Rat} (h : r * r = (d : Rat)) : QSqrt.isSquare d = true := by
  have h1 : r * (r.den : Rat) = (r.num : Rat) := num_eq r
  have h2 : ((r.num * r.num : Int) : Rat) = (((d : Int) * (r.den * r.den) : Int) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_natCast, ← h1, ← h]; grind
  have h3 : r.num * r.num = (d : Int) * (r.den * r.den) := by exact_mod_cast h2
  have h4 : r.num.natAbs * r.num.natAbs = d * (r.den * r.den) := by
    have := congrArg Int.natAbs h3
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hden : r.den = 1 := by
    refine Nat.Coprime.eq_one_of_dvd (r.reduced.symm.mul_right r.reduced.symm) ?_
    rw [h4]; exact ⟨d * r.den, by grind⟩
  simp only [hden, Nat.mul_one] at h4
  generalize r.num.natAbs = k at h4
  subst h4
  have hs : Nat.sqrt (k * k) = k := by
    have h5 := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (k * k))
    have h6 := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (k * k))
    omega
  simp only [QSqrt.isSquare, hs, beq_self_eq_true]

/-- No rational has the square `d`, for a `d` that is not the square of a natural number. -/
theorem sq_ne [N : QSqrt.NonSquare d] (r : Rat) : r * r ≠ (d : Rat) := fun h => by
  have := isSquare_of_sq h
  rw [N.not_square] at this; cases this

/-- The norm `a² - d b²` is zero only for zero. -/
theorem norm_ne [QSqrt.NonSquare d] {x : QSqrt d} (h : x ≠ ⟨0, 0⟩) : x.norm ≠ 0 := by
  intro e
  simp only [QSqrt.norm] at e
  by_cases hb : x.b = 0
  · have ha : x.a = 0 := by grind
    exact h (by cases x; simp only at ha hb; rw [ha, hb])
  · exact sq_ne (d := d) (x.a / x.b) (by grind)

/-- Two numbers of `ℚ(√d)` with equal parts are equal. -/
theorem ext {x y : QSqrt d} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; rw [ha, hb]

/-- The inverse in `ℚ(√d)`: the conjugate over the norm; zero for zero. -/
def inv (x : QSqrt d) : QSqrt d := ⟨x.a / x.norm, -x.b / x.norm⟩

/-- The power by a natural number. -/
def npow (x : QSqrt d) : Nat → QSqrt d
  | 0 => ⟨1, 0⟩
  | n + 1 => npow x n * x

/-- The power by an integer. -/
def zpow (x : QSqrt d) : Int → QSqrt d
  | .ofNat n => npow x n
  | .negSucc n => inv (npow x (n + 1))

/-! The laws of the ring, part by part. -/

private theorem add_zero' (q : Rat) : q + 0 = q := by grind
private theorem neg_zero' : -(0 : Rat) = 0 := by decide +kernel
private theorem assoc_a (x y z : QSqrt d) : (x * y * z).a = (x * (y * z)).a := by
  show (x.a * y.a + d * x.b * y.b) * z.a + d * (x.a * y.b + x.b * y.a) * z.b =
    x.a * (y.a * z.a + d * y.b * z.b) + d * x.b * (y.a * z.b + y.b * z.a)
  grind
private theorem assoc_b (x y z : QSqrt d) : (x * y * z).b = (x * (y * z)).b := by
  show (x.a * y.a + d * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
    x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + d * y.b * z.b)
  grind
private theorem one_a (x : QSqrt d) : (x * ⟨1, 0⟩).a = x.a := by
  show x.a * 1 + d * x.b * 0 = x.a; grind
private theorem one_b (x : QSqrt d) : (x * ⟨1, 0⟩).b = x.b := by
  show x.a * 0 + x.b * 1 = x.b; grind
private theorem zero_a (x : QSqrt d) : (x * ⟨0, 0⟩).a = 0 := by
  show x.a * 0 + d * x.b * 0 = 0; grind
private theorem zero_b (x : QSqrt d) : (x * ⟨0, 0⟩).b = 0 := by
  show x.a * 0 + x.b * 0 = 0; grind
private theorem mul_comm' (x y : QSqrt d) : x * y = y * x := by
  apply ext
  · show x.a * y.a + d * x.b * y.b = y.a * x.a + d * y.b * x.b; grind
  · show x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; grind
private theorem distrib (x y z : QSqrt d) : x * (y + z) = x * y + x * z := by
  apply ext
  · show x.a * (y.a + z.a) + d * x.b * (y.b + z.b) =
      x.a * y.a + d * x.b * y.b + (x.a * z.a + d * x.b * z.b)
    grind
  · show x.a * (y.b + z.b) + x.b * (y.a + z.a) =
      x.a * y.b + x.b * y.a + (x.a * z.b + x.b * z.a)
    grind
private theorem smul_a (i : Int) (x : QSqrt d) :
    ((⟨((-i : Int) : Rat), 0⟩ : QSqrt d) * x).a = (-((⟨(i : Rat), 0⟩ : QSqrt d) * x)).a := by
  show ((-i : Int) : Rat) * x.a + d * 0 * x.b = -((i : Rat) * x.a + d * 0 * x.b)
  rw [Rat.intCast_neg]; grind
private theorem smul_b (i : Int) (x : QSqrt d) :
    ((⟨((-i : Int) : Rat), 0⟩ : QSqrt d) * x).b = (-((⟨(i : Rat), 0⟩ : QSqrt d) * x)).b := by
  show ((-i : Int) : Rat) * x.b + 0 * x.a = -((i : Rat) * x.b + 0 * x.a)
  rw [Rat.intCast_neg]; grind
private theorem div_eq (x y : QSqrt d) : div x y = x * inv y := by
  apply ext
  · show (x.a * y.a + d * x.b * (-y.b)) / y.norm =
      x.a * (y.a / y.norm) + d * x.b * (-y.b / y.norm)
    grind
  · show (x.a * (-y.b) + x.b * y.a) / y.norm = x.a * (-y.b / y.norm) + x.b * (y.a / y.norm)
    grind

private theorem orElse_some {α : Type} {o p : Option α} {r : α}
    (h : (o.orElse fun _ => p) = some r) : o = some r ∨ p = some r := by
  cases o with
  | none => exact .inr h
  | some _ => exact .inl h

/-- A square root that `QSqrtField.sqrt?` gives is one. -/
theorem sqrt?_sq [QSqrt.NonSquare d] {v r : QSqrt d} (h : sqrt? v = some r) : r * r = v := by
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
  unfold sqrt? at h
  simp only at h
  split at h
  · next hb =>
    split at h
    · next q hq =>
      cases h
      have := ratSqrt?_sq hq
      apply ext
      · show q * q + d * 0 * 0 = v.a; grind
      · show q * 0 + 0 * q = v.b; grind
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

/-- The inverse of the inverse. -/
theorem inv_inv [QSqrt.NonSquare d] (x : QSqrt d) : inv (inv x) = x := by
  by_cases h : x = ⟨0, 0⟩
  · subst h; apply ext <;> simp only [inv, QSqrt.norm] <;> grind
  · have := norm_ne h
    apply ext <;> simp only [inv, QSqrt.norm] at this ⊢ <;> grind

/-- The power by a natural number and one more. -/
theorem npow_succ (x : QSqrt d) (n : Nat) : npow x (n + 1) = npow x n * x := rfl

/-- `ℚ(√d)` is a commutative ring. -/
@[instance_reducible]
def commRing : Lean.Grind.CommRing (QSqrt d) :=
  letI : NatCast (QSqrt d) := ⟨fun n => ⟨n, 0⟩⟩
  letI : (n : Nat) → OfNat (QSqrt d) n := fun n => ⟨⟨n, 0⟩⟩
  letI : SMul Nat (QSqrt d) := ⟨fun n x => (⟨n, 0⟩ : QSqrt d) * x⟩
  letI : HPow (QSqrt d) Nat (QSqrt d) := ⟨npow⟩
  letI : IntCast (QSqrt d) := ⟨fun n => ⟨n, 0⟩⟩
  letI : SMul Int (QSqrt d) := ⟨fun n x => (⟨n, 0⟩ : QSqrt d) * x⟩
  { add_zero := fun x => ext (add_zero' x.a) (add_zero' x.b)
    add_comm := fun x y => ext (Rat.add_comm ..) (Rat.add_comm ..)
    add_assoc := fun x y z => ext (Rat.add_assoc ..) (Rat.add_assoc ..)
    mul_assoc := fun x y z => ext (assoc_a ..) (assoc_b ..)
    mul_one := fun x => ext (one_a ..) (one_b ..)
    one_mul := fun x => (mul_comm' _ x).trans (ext (one_a ..) (one_b ..))
    left_distrib := distrib
    right_distrib := fun x y z => by
      rw [mul_comm', distrib, mul_comm' z x, mul_comm' z y]
    zero_mul := fun x => (mul_comm' _ x).trans (ext (zero_a ..) (zero_b ..))
    mul_zero := fun x => ext (zero_a ..) (zero_b ..)
    pow_zero := fun _ => rfl
    pow_succ := fun _ _ => rfl
    ofNat_succ := fun n => ext (Rat.natCast_add n 1) (add_zero' 0).symm
    neg_add_cancel := fun x => ext (Rat.neg_add_cancel x.a) (Rat.neg_add_cancel x.b)
    sub_eq_add_neg := fun x y => ext (Rat.sub_eq_add_neg ..) (Rat.sub_eq_add_neg ..)
    neg_zsmul := fun i x => ext (smul_a ..) (smul_b ..)
    intCast_neg := fun i => ext (Rat.intCast_neg i) neg_zero'.symm
    mul_comm := mul_comm' }

/-- `ℚ(√d)` is a field, for a `d` that is not a square. -/
@[instance_reducible]
def field [QSqrt.NonSquare d] : Lean.Grind.Field (QSqrt d) :=
  letI := commRing (d := d)
  letI : Inv (QSqrt d) := ⟨inv⟩
  letI : Div (QSqrt d) := ⟨div⟩
  letI : HPow (QSqrt d) Int (QSqrt d) := ⟨zpow⟩
  { div_eq_mul_inv := div_eq
    zero_ne_one := fun h => by
      have h : (0 : Rat) = 1 := congrArg QSqrt.a h
      exact absurd h (by decide +kernel)
    inv_zero := by
      show inv (⟨0, 0⟩ : QSqrt d) = ⟨0, 0⟩
      apply ext <;> simp only [inv, QSqrt.norm] <;> grind
    mul_inv_cancel := fun {x} h => by
      have h := norm_ne (x := x) h
      simp only [QSqrt.norm] at h
      apply ext
      · show x.a * (x.a / x.norm) + d * x.b * (-x.b / x.norm) = 1
        simp only [QSqrt.norm]; grind
      · show x.a * (-x.b / x.norm) + x.b * (x.a / x.norm) = 0
        simp only [QSqrt.norm]; grind
    zpow_zero := fun _ => rfl
    zpow_succ := fun _ _ => rfl
    zpow_neg := fun x n => by
      show zpow x (-n) = inv (zpow x n)
      match n with
      | .ofNat 0 =>
        show (⟨1, 0⟩ : QSqrt d) = inv ⟨1, 0⟩
        apply ext <;> simp only [inv, QSqrt.norm] <;> grind
      | .ofNat (n + 1) => rfl
      | .negSucc n => exact (inv_inv _).symm }

/-- `ℚ(√d)` is a lawful field of numbers, for a `d` that is not a square. -/
instance [QSqrt.NonSquare d] : LawfulScalar (QSqrt d) where
  field := field
  add_eq _ _ := rfl
  sub_eq _ _ := rfl
  mul_eq _ _ := rfl
  neg_eq _ := rfl
  div_eq _ _ := rfl
  isZero_iff x := by
    show (x.a == 0 && x.b == 0) = true ↔ x = ⟨0, 0⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  ofRat_zero := rfl
  sqrt?_sq v r h := sqrt?_sq h

instance [QSqrt.NonSquare d] : LawfulOfRat (QSqrt d) where
  ofRat_one := rfl
  ofRat_add _ _ := ext rfl (by show (0 : Rat) = 0 + 0; decide +kernel)
  ofRat_mul p q := ext (by show p * q = p * q + d * 0 * 0; grind)
    (by show (0 : Rat) = p * 0 + 0 * q; grind)

end QSqrtField

end PILean.Picture
