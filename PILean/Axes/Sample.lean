/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Axes.Series
import PILean.Exact

/-!
# Sampled functions

`samples f lo hi` are the points of the graph of a function on the rationals at equal steps. They
are exact points of the graph; the lines that `curve` draws between them are lines.

A sine and a logarithm are not rational. This module computes them in rational arithmetic with a
fixed rounding and without `Float`, so the kernel computes them too. Such a series is declared an
illustration, with the rounding as the reason.

* `sinPi`, `cosPi`: the sine and the cosine of `π t`, rounded to 40 binary digits, for an axis in
  units of `π` (`Axis.pi`).
* `decades`: the decimal logarithm, exact at the powers of ten and rounded to 24 binary digits
  elsewhere, for an axis in powers of ten (`Axis.decades`).
* `sampled`: the curve through the samples of a function with rounded values.
* `decadePoints`: a series with its values in decades.
* `sampledFloat`: the curve through the samples of a function on `Float`. The kernel does not
  compute it.

The tests compare the rounded values with the sine, the cosine and the logarithm.
-/

namespace PILean.Picture

/-- The points `(x, f x)` at `n + 1` abscissas from `lo` to `hi`, in equal steps. -/
def samples (f : Rat → Rat) (lo hi : Rat) (n : Nat := 48) : List (Rat × Rat) :=
  Exact.samples f lo hi n

/-- The number `q` rounded to `bits` binary digits after the point; the middle between two such
numbers goes up. -/
def roundBits (bits : Nat) (q : Rat) : Rat :=
  mkRat (q * (2 ^ bits : Nat) + 1 / 2).floor (2 ^ bits)

/-! ### Sine and cosine -/

/-- The first 35 decimal digits of `π` after the point. -/
def Impl.piDigits : Rat := 314159265358979323846264338327950288 / 10 ^ 35

/-- The sine of `x`, for a number from `-2` to `2`: 14 terms of its power series, each step rounded
to 72 binary digits. -/
def Impl.sinSeries (x : Rat) : Rat :=
  let s := roundBits 72 (x * x)
  x * (List.range 14).foldr (fun k acc =>
    roundBits 72 (1 - s * acc / ((2 * k + 2) * (2 * k + 3) : Nat))) 1

/-- The sine of `π t`, rounded to 40 binary digits. It is exact at the multiples of `1 / 2`. -/
def sinPi (t : Rat) : Rat :=
  let t := t - 2 * (t / 2 + 1 / 2).floor
  let t := if 1 / 2 < t then 1 - t else if t < -1 / 2 then -1 - t else t
  if t = 1 / 2 then 1 else if t = -1 / 2 then -1 else if t = 0 then 0
  else roundBits 40 (Impl.sinSeries (Impl.piDigits * t))

/-- The cosine of `π t`, rounded to 40 binary digits. It is exact at the multiples of `1 / 2`. -/
def cosPi (t : Rat) : Rat := sinPi (t + 1 / 2)

/-! ### Decades -/

/-- The positive number `x` times `10 ^ k` as a number from 1 to 10 times a power of ten, in at most
`fuel` steps. -/
def Impl.scientific : Nat → Rat → Int → Rat × Int
  | 0, x, k => (x, k)
  | fuel + 1, x, k =>
    if 10 ≤ x then scientific fuel (x / 10) (k + 1)
    else if x < 1 then scientific fuel (x * 10) (k - 1)
    else (x, k)

/-- `n` binary digits of the decimal logarithm of a number from 1 to 10, the first with the weight
`w`: a digit is 1 when the square of the number is 10 or more. The squares are rounded to 64 binary
digits. -/
def Impl.logDigits : Nat → Rat → Rat → Rat
  | 0, _, _ => 0
  | n + 1, x, w =>
    let y := roundBits 64 (x * x)
    if 10 ≤ y then w + logDigits n (roundBits 64 (y / 10)) (w / 2) else logDigits n y (w / 2)

/-- The number `v` as `x · 10 ^ k` with `x` from 1 to 10, for a positive `v`. -/
def Impl.mantissa (v : Rat) : Rat × Int :=
  scientific (v.num.natAbs.log2 + v.den.log2 + 1) v 0

/-- The decimal logarithm of `v`: exact at the powers of ten, and rounded to 24 binary digits
elsewhere. A number that is not positive has no logarithm, and its value here is 0;
`decadePoints` refuses it. -/
def decades (v : Rat) : Rat :=
  if v ≤ 0 then 0
  else
    let (x, k) := Impl.mantissa v
    if x = 1 then k else k + roundBits 24 (Impl.logDigits 30 x (1 / 2))

/-- True if the number is a power of ten, with an integer exponent. -/
def isDecade (v : Rat) : Bool := 0 < v && (Impl.mantissa v).1 == 1

/-- The text in the problem `misused` of a series in decades with a value that is not positive. -/
def decadeText : String := Leaf.fault "a value of a series in decades is not positive"

/-- The series that `series` makes of the points with their ordinates in decades: `points`, unless
another one is given (`curve`). It is declared an illustration unless each value is a power of ten.
A value that is not positive is the problem `misused`. -/
def decadePoints (name : String) (ps : List (Rat × Rat))
    (series : String → List (Rat × Rat) → Elem Rat := points) : Elem Rat :=
  let e := series name (ps.map fun (x, y) => (x, decades y))
  if ps.any fun p => p.2 ≤ 0 then e.refuse decadeText
  else if ps.all fun p => isDecade p.2 then e
  else e.illustration "logarithms rounded to 24 binary digits"

/-! ### Curves of rounded and of floating-point functions -/

/-- The curve through the samples of a function with rounded values, such as `sinPi`, declared an
illustration for the reason `why`. -/
def sampled (name : String) (f : Rat → Rat) (lo hi : Rat) (n : Nat := 48)
    (why : String := "samples of a function rounded to 40 binary digits") : Elem Rat :=
  curve name (samples f lo hi n) |>.illustration why

/-- The finite floating-point number `x` as a rational number, exactly. -/
def Impl.ratOfFloat (x : Float) : Rat :=
  let (m, e) := x.frExp
  let n : Nat := (m.abs * 9007199254740992).toUInt64.toNat
  (if m < 0 then -(n : Rat) else n) * (2 : Rat) ^ (e - 53)

/-- The text in the problem `misused` of a curve of a `Float` function with a sample that is not a
finite number. -/
def floatText : String := Leaf.fault "a sample of the function is not a finite number"

/-- The curve through the samples of a function on `Float`, declared an illustration. A sample that
is not a finite number is the problem `misused`. The kernel does not compute with `Float`. -/
def sampledFloat (name : String) (f : Float → Float) (lo hi : Rat) (n : Nat := 48) : Elem Rat :=
  let ps := (Exact.grid lo hi n).map fun x => (x, f (Exact.toFloat x))
  let e : Elem Rat := curve name (ps.map fun (x, y) => (x, Impl.ratOfFloat y))
  (if ps.all (·.2.isFinite) then e else e.refuse floatText)
    |>.illustration "samples of a floating-point function"

end PILean.Picture
