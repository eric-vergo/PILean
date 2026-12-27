/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Basic

/-!
# Zeros and poles of a rational function

A `RationalPlot` is a rational function `p / q` with these data:

* the rational coefficients of `p` and `q`, with the constant first
* the zeros of `p` and the zeros of `q` (the poles), as Gaussian rationals `a + b i` (pairs
  `(a, b)`) with their multiplicities
* a window of the plane.

It is drawn as an open circle at each zero (accent 0) and a cross at each pole (accent 1). When
the multiplicity is above 1, it is written beside the point. The marks are over the two axes,
and the name of the function is the title above the window.

The library makes two decidable statements about the data, in exact Gaussian rational
arithmetic (`evalAt`, `derivCoeffs`):

* `RationalPlot.Verified`: each supplied zero `z` of multiplicity `m` is a root of `p` of
  multiplicity exactly `m`. That is, the derivatives of `p` of orders `0, …, m - 1` vanish at `z`,
  and the derivative of order `m` does not. The same is true for each pole and `q`. The zeros are
  distinct, the poles are distinct, and no zero is a pole.
* `RationalPlot.Complete`: the multiplicities of the zeros add up to the degree of `p`, and those
  of the poles add up to the degree of `q`. Thus, by the count of roots, the data has all the
  zeros and all the poles.

`pilean-mathlib` states the two statements for `Polynomial ℚ` over ℂ
(`Polynomial.rootMultiplicity`, `Polynomial.roots`).

## Main definitions

* `Diagram.GaussQ`, `evalAt`, `derivCoeffs`, `iterDeriv`, `degreeOf`, `rootOfMultiplicity`.
* `RationalPlot`, `RationalPlot.Verified`, `RationalPlot.Complete`, `RationalPlot.draw`,
  `RationalPlot.figure`.
-/

namespace PILean.Diagram

/-- A Gaussian rational `a + b i` as the pair `(a, b)`. -/
abbrev GaussQ := Rat × Rat

namespace GaussQ

/-- The sum. -/
def add (z w : GaussQ) : GaussQ := (z.1 + w.1, z.2 + w.2)

/-- The product: `(a + b i)(c + d i) = (ac - bd) + (ad + bc) i`. -/
def mul (z w : GaussQ) : GaussQ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The number as text: `a`, `b i`, `a + b i` or `a − b i`, with `−` for a minus sign. -/
def text (z : GaussQ) : String :=
  let r := fun (q : Rat) => if q < 0 then "−" ++ toString (-q) else toString q
  if z.2 == 0 then r z.1
  else
    let im := if z.2 == 1 then "i" else if z.2 == -1 then "−i" else r z.2 ++ "i"
    if z.1 == 0 then im
    else r z.1 ++ (if z.2 < 0 then " − " ++ (if z.2 == -1 then "i" else toString (-z.2) ++ "i")
      else " + " ++ (if z.2 == 1 then "i" else toString z.2 ++ "i"))

end GaussQ

/-- The value at `z` of the polynomial with rational coefficients `cs` (constant first), by
Horner's rule in the Gaussian rationals. -/
def evalAt (cs : List Rat) (z : GaussQ) : GaussQ :=
  cs.foldr (fun c acc => GaussQ.add (c, 0) (GaussQ.mul z acc)) (0, 0)

/-- The coefficients of the derivative: `c₁, 2 c₂, 3 c₃, …`. -/
def derivCoeffs (cs : List Rat) : List Rat :=
  (cs.zipIdx.drop 1).map fun (c, i) => c * i

/-- The coefficients of the `k`-th derivative. -/
def iterDeriv : Nat → List Rat → List Rat
  | 0, cs => cs
  | k + 1, cs => iterDeriv k (derivCoeffs cs)

/-- The degree of the polynomial: the largest position of a nonzero coefficient (0 for the zero
polynomial). -/
def degreeOf (cs : List Rat) : Nat :=
  (List.range cs.length).foldr (fun i acc => if cs.getD i 0 != 0 then max i acc else acc) 0

/-- True if `z` is a root of multiplicity exactly `m ≥ 1` of the polynomial `cs`. That is, its
derivatives of orders `0, …, m - 1` vanish at `z`, and its derivative of order `m` does not. -/
def rootOfMultiplicity (cs : List Rat) (z : GaussQ) (m : Nat) : Bool :=
  1 ≤ m && (List.range m).all (fun j => evalAt (iterDeriv j cs) z == (0, 0)) &&
    evalAt (iterDeriv m cs) z != (0, 0)

/-- A rational function with its zeros and poles supplied, and a window. -/
structure RationalPlot where
  /-- The function as the title writes it. -/
  name : String
  /-- The numerator's coefficients, constant first. -/
  num : List Rat
  /-- The denominator's coefficients, constant first. -/
  den : List Rat
  /-- The zeros of the numerator, with their multiplicities. -/
  zeros : List (GaussQ × Nat)
  /-- The zeros of the denominator (the poles), with their multiplicities. -/
  poles : List (GaussQ × Nat)
  /-- The lower left corner of the window. -/
  lo : QPoint
  /-- The upper right corner of the window. -/
  hi : QPoint

namespace RationalPlot

/-- The most zeros and poles a figure draws. -/
def maxPoints : Nat := 200

/-- True if all of these conditions hold. Each supplied zero is a root of the numerator with its
multiplicity, and each pole is such a root of the denominator. The zeros are distinct, the poles are
distinct, and no zero is a pole. -/
def Verified (R : RationalPlot) : Bool :=
  R.zeros.all (fun (z, m) => rootOfMultiplicity R.num z m) &&
    R.poles.all (fun (z, m) => rootOfMultiplicity R.den z m) &&
    (R.zeros.map (·.1)).Nodup && (R.poles.map (·.1)).Nodup &&
    R.zeros.all (fun (z, _) => !(R.poles.map (·.1)).contains z)

/-- True if all of these conditions hold. The numerator and the denominator are not zero. The
multiplicities of the zeros add up to the degree of the numerator. The multiplicities of the poles
add up to the degree of the denominator. -/
def Complete (R : RationalPlot) : Bool :=
  ((R.zeros.map (·.2)).sum == degreeOf R.num && R.num.any (· != 0)) &&
    ((R.poles.map (·.2)).sum == degreeOf R.den && R.den.any (· != 0))

/-- The radius of a zero's circle and the half width of a pole's cross: a sixtieth of the window's
width. -/
def markSize (R : RationalPlot) : Rat := (R.hi.1 - R.lo.1) / 60

/-- True if a part is a written multiplicity: `entry 0 k` (of zero `k`) or `entry 1 k`. -/
def isLabel : Part → Bool
  | .entry 0 _ => true
  | .entry 1 _ => true
  | _ => false

/-- The circles of the zeros: zero `k` at `z`, accent 0. -/
def zeroMarks (R : RationalPlot) : List Mark :=
  R.zeros.zipIdx.map fun ((z, _), k) =>
    { part := .datum 0 k, shape := .circle z R.markSize, ink := .accent 0 }

/-- The crosses of the poles: two segments for pole `k` at `z`, accent 1. -/
def poleMarks (R : RationalPlot) : List Mark :=
  let s := R.markSize
  R.poles.zipIdx.flatMap fun ((z, _), k) =>
    [{ part := .datum 1 k, shape := .segment (z.1 - s, z.2 - s) (z.1 + s, z.2 + s),
       ink := .accent 1 },
     { part := .datum 1 k, shape := .segment (z.1 - s, z.2 + s) (z.1 + s, z.2 - s),
       ink := .accent 1 }]

/-- The multiplicities above 1, written above and to the right of their points: `entry 0 k` for
zero `k`, `entry 1 k` for pole `k`. -/
def labelMarks (R : RationalPlot) : List Mark :=
  let s := R.markSize
  let at_ := fun (z : GaussQ) => ((z.1 + s, z.2 + s) : QPoint)
  (R.zeros.zipIdx.filterMap fun ((z, m), k) => if m > 1 then
      some { part := .entry 0 k, shape := .text (toString m) (at_ z) .aboveRight, ink := .accent 0 }
    else none) ++
  (R.poles.zipIdx.filterMap fun ((z, m), k) => if m > 1 then
      some { part := .entry 1 k, shape := .text (toString m) (at_ z) .aboveRight, ink := .accent 1 }
    else none)

/-- The decorations. These are the real axis (`axis 0`) and the imaginary axis (`axis 1`) across
the window, faint. Also, the title (`note 0`, the name of the function), which starts above the
upper left corner of the window. -/
def decorationMarks (R : RationalPlot) : List Mark :=
  [{ part := .axis 0, shape := .segment (R.lo.1, 0) (R.hi.1, 0), ink := .faint },
   { part := .axis 1, shape := .segment (0, R.lo.2) (0, R.hi.2), ink := .faint },
   { part := .note 0, shape := .text R.name (R.lo.1, R.hi.2 + 6 * R.markSize) .right }]

/-- The diagram: the decorations, the zeros, the poles, the multiplicities. -/
def draw (R : RationalPlot) : Diagram where
  marks := R.decorationMarks ++ R.zeroMarks ++ R.poleMarks ++ R.labelMarks
  title := s!"Zeros and poles of {R.name}"

/-- The diagram, or a note when there are more than `maxPoints` zeros and poles or the window is
empty. -/
def figure (R : RationalPlot) : Diagram :=
  Diagram.capped (R.zeros.length + R.poles.length ≤ maxPoints && R.lo.1 < R.hi.1 &&
      R.lo.2 < R.hi.2)
    "too many zeros and poles, or an empty window" fun _ => { R.draw with width := 360 }

end RationalPlot

end PILean.Diagram
