/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact.Algebraic

/-!
# The numbers of a picture

A picture is over a field of numbers `K`: a world point is a pair `K × K`. The class `Scalar`
states what the picture core needs of `K`: the operations of a field, the rationals in it, the
test for zero, the sign, and two capabilities, the square roots (`sqrt?`) and the directions
(`unit?`) that the field holds. A construction that needs a root or a direction that the field
does not hold is not approximated: its location is left to the renderer with the reason, and the
picture lists it as a floating part.

An angle is a `Turn`: a rational fraction of a full turn, counterclockwise. `deg` gives the turn of
a rational number of degrees. An angle that is not a rational fraction of a turn cannot be written
in an exact picture.

Every function of this module is defined by structural recursion on numbers of the kernel, so the
kernel evaluates it (`decide +kernel`). No function calls the mathematics library of the platform:
the floating directions use arithmetic only, so they have the same bits on every machine.

## Main definitions

* `Turn`, `deg`: angles.
* `Scalar`: the numbers of a picture, with instances for `Rat`, `QSqrt d` and `Float`.
* `natSqrt`, `ratSqrt?`: exact square roots.
* `origin`, `vadd`, `vsub`, `vsmul`, `vneg`, `vdot`, `vcross`, `vperp`, `vlerp`, `vnormSq`: vectors.

## Main results

* `ratSqrt?_sq`: a square root that `ratSqrt?` gives is one.
-/

namespace PILean.Picture

open PILean.Exact

/-! ### Angles -/

/-- A fraction of a full turn, counterclockwise: `1 / 4` is a right angle. -/
abbrev Turn := Rat

/-- The turn of `d` degrees: `deg 90 = 1 / 4`, `deg 22.5 = 1 / 16`. -/
def deg (d : Rat) : Turn := d / 360

/-! ### Square roots -/

/-- The digits of the square root of `n` below the bit `i`, added to `r`, the highest first. -/
def natSqrtGo (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r =>
    let c := r + 2 ^ i
    natSqrtGo n i (if c * c ≤ n then c else r)

/-- The integer square root of `n`: the largest `r` with `r * r ≤ n`. -/
def natSqrt (n : Nat) : Nat := natSqrtGo n (n.log2 / 2 + 1) 0

/-- The square root of a rational that is the square of a rational: the root that is not
negative. -/
def ratSqrt? (q : Rat) : Option Rat :=
  if q < 0 then none
  else
    let n := natSqrt q.num.toNat
    let d := natSqrt q.den
    let r : Rat := (n : Rat) / (d : Rat)
    if r * r = q then some r else none

/-- A square root that `ratSqrt?` gives is one. -/
theorem ratSqrt?_sq {q r : Rat} (h : ratSqrt? q = some r) : r * r = q := by
  unfold ratSqrt? at h
  split at h
  · cases h
  · simp only at h
    split at h
    · next e => cases h; exact e
    · cases h

/-! ### The class -/

/-- The numbers of a picture: a field with the rationals in it and a sign. A world point of a
picture over `K` is a pair `K × K`.

An exact field (`Rat`, `QSqrt d`) gives a picture whose marks are exact values. `Float` gives a
picture of which every part is floating (`floating`). `sqrt?` and `unit?` say which square roots
and which directions the field holds: a construction that needs another one is left to the
renderer and listed by `Picture.inexact`. -/
class Scalar (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K where
  /-- The rational `q` as a number of the field. -/
  ofRat : Rat → K
  /-- True if the number is zero. -/
  isZero : K → Bool
  /-- True if the number is greater than zero. -/
  pos : K → Bool
  /-- The square root that is not negative, of a number that has one in the field. -/
  sqrt? : K → Option K := fun _ => none
  /-- The unit vector `(cos, sin)` at a turn that the field holds. -/
  unit? : Turn → Option (K × K) := fun _ => none
  /-- True if the numbers are floating point. -/
  floating : Bool := false

/-- The unit vector at a multiple of a quarter turn, the only turns with rational directions. -/
def quarterUnit? {K : Type} (ofRat : Rat → K) (t : Turn) : Option (K × K) :=
  let q := t * 4
  if q.den != 1 then none
  else match q.num % 4 with
    | 0 => some (ofRat 1, ofRat 0)
    | 1 => some (ofRat 0, ofRat 1)
    | 2 => some (ofRat (-1), ofRat 0)
    | _ => some (ofRat 0, ofRat (-1))

/-- The rationals: the square roots of squares of rationals, and the quarter turns. -/
instance : Scalar Rat where
  ofRat := id
  isZero := (· == 0)
  pos := (0 < ·)
  sqrt? := ratSqrt?
  unit? := quarterUnit? id

namespace QSqrtField

open QSqrt

variable {d : Nat}

/-- The quotient `x / y` in ℚ(√d): `x` times the conjugate of `y`, over the norm of `y`. It is
zero when `y` is zero, as for the rationals. -/
def div (x y : QSqrt d) : QSqrt d :=
  let n := y.norm
  let p := x.mul y.conj
  ⟨p.a / n, p.b / n⟩

/-- The square root of a number of ℚ(√d) that has one in ℚ(√d): the root that is not negative.

For `a + b√d` with `b = 0`, the root is `√a`, or `√(a / d) · √d`. Else a root `x + y√d` has
`x² = (a ± n) / 2` with `n² = a² - d b²`, and `y = b / (2x)`. Each candidate is squared and
compared, so a root that the function gives is one. -/
def sqrt? [NonSquare d] (v : QSqrt d) : Option (QSqrt d) :=
  let check (r : QSqrt d) : Option (QSqrt d) :=
    let r := if nonneg r then r else r.neg
    if r.mul r = v then some r else none
  if v.b = 0 then
    match ratSqrt? v.a with
    | some r => some ⟨r, 0⟩
    | none => (ratSqrt? (v.a / d)).bind fun r => check ⟨0, r⟩
  else
    (ratSqrt? v.norm).bind fun n =>
      let try_ (x2 : Rat) : Option (QSqrt d) :=
        (ratSqrt? x2).bind fun x => if x = 0 then none else check ⟨x, v.b / (2 * x)⟩
      (try_ ((v.a + n) / 2)).orElse fun _ => try_ ((v.a - n) / 2)

/-- The unit vector at a turn that ℚ(√d) holds: the quarter turns in every field, the eighth turns
in ℚ(√2), and the twelfth turns in ℚ(√3). -/
def unit? (d : Nat) (t : Turn) : Option (QSqrt d × QSqrt d) :=
  match quarterUnit? QSqrt.ofRat t with
  | some u => some u
  | none =>
    let h : Rat := 1 / 2
    if d = 2 then
      let q := t * 8
      if q.den != 1 then none
      else match q.num % 8 with
        | 1 => some (⟨0, h⟩, ⟨0, h⟩)
        | 3 => some (⟨0, -h⟩, ⟨0, h⟩)
        | 5 => some (⟨0, -h⟩, ⟨0, -h⟩)
        | _ => some (⟨0, h⟩, ⟨0, -h⟩)
    else if d = 3 then
      let q := t * 12
      if q.den != 1 then none
      else match q.num % 12 with
        | 1 => some (⟨0, h⟩, ⟨h, 0⟩)
        | 2 => some (⟨h, 0⟩, ⟨0, h⟩)
        | 4 => some (⟨-h, 0⟩, ⟨0, h⟩)
        | 5 => some (⟨0, -h⟩, ⟨h, 0⟩)
        | 7 => some (⟨0, -h⟩, ⟨-h, 0⟩)
        | 8 => some (⟨-h, 0⟩, ⟨0, -h⟩)
        | 10 => some (⟨h, 0⟩, ⟨0, -h⟩)
        | _ => some (⟨0, h⟩, ⟨-h, 0⟩)
    else none

end QSqrtField

/-- A natural number as a number of ℚ(√d), so that numerals are numbers of a picture over it. -/
instance {d n : Nat} : OfNat (QSqrt d) n := ⟨⟨n, 0⟩⟩

/-- A decimal numeral as a number of ℚ(√d): the rational that it writes. -/
instance {d : Nat} : OfScientific (QSqrt d) :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

/-- The numbers of ℚ(√d), for a `d` that is not a square: the square roots that the field holds,
the quarter turns, the eighth turns for `d = 2` and the twelfth turns for `d = 3`. -/
instance {d : Nat} [QSqrt.NonSquare d] : Scalar (QSqrt d) where
  div := QSqrtField.div
  ofRat := QSqrt.ofRat
  isZero x := x.a == 0 && x.b == 0
  pos x := QSqrt.nonneg x && !(x.a == 0 && x.b == 0)
  sqrt? := QSqrtField.sqrt?
  unit? := QSqrtField.unit? d

namespace FloatField

/-- The cosine and the sine of `x` for `|x| ≤ π / 4`, by their power series to the term `x¹⁸`:
additions and multiplications only, so the bits are the same on every machine. -/
def cosSin (x : Float) : Float × Float :=
  let x2 := x * x
  let c := 1 - x2 / 2 * (1 - x2 / 12 * (1 - x2 / 30 * (1 - x2 / 56 * (1 - x2 / 90 *
    (1 - x2 / 132 * (1 - x2 / 182 * (1 - x2 / 240 * (1 - x2 / 306))))))))
  let s := x * (1 - x2 / 6 * (1 - x2 / 20 * (1 - x2 / 42 * (1 - x2 / 72 * (1 - x2 / 110 *
    (1 - x2 / 156 * (1 - x2 / 210 * (1 - x2 / 272))))))))
  (c, s)

/-- The floating-point number nearest to `2π`. -/
def twoPi : Float := 6.283185307179586

/-- The unit vector at the turn `t`: exact at the quarter turns; else the turn is reduced exactly
to less than an eighth of a turn from a quarter turn, and the power series gives the rest. -/
def unit (t : Turn) : Float × Float :=
  let f := t - (t.floor : Rat)
  let k := (f * 4 + 1 / 2).floor
  let r := f - (k : Rat) / 4
  let (c, s) := if r = 0 then (1, 0) else cosSin (twoPi * toFloat r)
  match k % 4 with
  | 0 => (c, s)
  | 1 => (-s, c)
  | 2 => (-c, -s)
  | _ => (s, -c)

end FloatField

/-- Floating-point numbers: every part of such a picture is floating. -/
instance : Scalar Float where
  ofRat := toFloat
  isZero := (· == 0)
  pos := (0 < ·)
  sqrt? x := if x ≥ 0 then some x.sqrt else none
  unit? t := some (FloatField.unit t)
  floating := true

/-! ### Rational directions near a turn -/

namespace NearTurn

/-- The rational rounded down to a multiple of `2⁻⁹⁶`, so that the terms of a series stay short. -/
def cut (q : Rat) : Rat := (q * 2 ^ 96).floor / 2 ^ 96

/-- The sum of `n` terms of the power series of the cosine or of the sine, from the term `term` of
the degree `k` on, for the square `x2` of the angle. -/
def series (x2 : Rat) : Nat → Nat → Rat → Rat
  | 0, _, _ => 0
  | n + 1, k, term => term + series x2 n (k + 2) (cut (-(term * x2) / ((k + 1) * (k + 2) : Nat)))

/-- A rational within `10⁻³⁰` of `2π`. -/
def twoPi : Rat := 6283185307179586476925286766559 / 10 ^ 30

/-- A vector with rational coordinates within `10⁻²⁶` of the unit vector at the turn `t`. The turn
is reduced to at most an eighth of a turn from a quarter turn, and the power series give the rest.
The arithmetic is that of the rationals, so the kernel can evaluate it. -/
def unit (t : Turn) : Rat × Rat :=
  let f := t - (t.floor : Rat)
  let k := (f * 4 + 1 / 2).floor
  let x := cut (twoPi * (f - (k : Rat) / 4))
  let x2 := cut (x * x)
  let c := series x2 14 0 1
  let s := series x2 14 1 x
  match k % 4 with
  | 0 => (c, s)
  | 1 => (-s, c)
  | 2 => (-c, -s)
  | _ => (s, -c)

end NearTurn

/-! ### Vectors -/

namespace Vec

variable {K : Type} [Scalar K]

/-- The number zero of the field. -/
def zero : K := Scalar.ofRat 0

/-- The number one of the field. -/
def one : K := Scalar.ofRat 1

/-- The origin. -/
def origin : K × K := (Scalar.ofRat 0, Scalar.ofRat 0)

/-- The sum of two vectors. -/
def vadd (p q : K × K) : K × K := (p.1 + q.1, p.2 + q.2)

/-- The difference of two vectors. -/
def vsub (p q : K × K) : K × K := (p.1 - q.1, p.2 - q.2)

/-- The vector `p` times the number `k`. -/
def vsmul (k : K) (p : K × K) : K × K := (k * p.1, k * p.2)

/-- The opposite vector. -/
def vneg (p : K × K) : K × K := (-p.1, -p.2)

/-- The dot product. -/
def vdot (p q : K × K) : K := p.1 * q.1 + p.2 * q.2

/-- The cross product: positive when `q` is on the left of `p`. -/
def vcross (p q : K × K) : K := p.1 * q.2 - p.2 * q.1

/-- The vector turned a quarter turn counterclockwise. -/
def vperp (p : K × K) : K × K := (-p.2, p.1)

/-- The square of the length. -/
def vnormSq (p : K × K) : K := vdot p p

/-- The point `t` of the way from `p` to `q`. -/
def vlerp (p q : K × K) (t : Rat) : K × K :=
  (p.1 + Scalar.ofRat t * (q.1 - p.1), p.2 + Scalar.ofRat t * (q.2 - p.2))

/-- True if the two numbers are equal: their difference is zero. -/
def keq (a b : K) : Bool := Scalar.isZero (a - b)

/-- True if `a < b`. -/
def klt (a b : K) : Bool := Scalar.pos (b - a)

/-- The absolute value of a number. -/
def kabs (a : K) : K := if Scalar.pos a then a else -a

/-- The sum of the absolute values of the coordinates, which is at least the length. -/
def vsize (p : K × K) : K := kabs p.1 + kabs p.2

/-- True if the two points are equal. -/
def veq (p q : K × K) : Bool := keq p.1 q.1 && keq p.2 q.2

end Vec

open Vec

/-- A point with rational coordinates. -/
abbrev QPoint := Rat × Rat

end PILean.Picture
