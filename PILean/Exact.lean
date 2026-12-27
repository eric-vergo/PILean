/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Exact rationals and sample grids

The sample grid of a function, over the rational numbers `Rat` of Lean's core library, before any
floating-point number appears.

* `Rat` is a fraction in lowest terms. Thus two rationals are the same number exactly when they
  are equal (`=`).
* `Exact.grid lo hi n` is the list of the `n + 1` points `lo + k (hi - lo) / n`, `k = 0, …, n`
  (the single point `lo` when `n = 0`), and `Exact.samples f lo hi n` pairs each with the value
  of `f`.
* `Exact.toFloat` is where floating point begins: the one place an exact value becomes a `Float`.

The names live in the namespace `PILean.Exact`, not in `Rat`, so that they cannot collide with
the declarations other libraries add to `Rat`.

## Main definitions

* `Exact.toFloat`.
* `Exact.gridStep`, `Exact.gridPoint`, `Exact.grid`, `Exact.samples`.
-/

namespace PILean

namespace Exact

/-- The rational number (in lowest terms) as a `Float`.

When the numerator and the denominator both have at most 53 significant bits, the two are
converted to `Float` exactly, and the result is their quotient as floating-point division rounds
it.

Else the quotient is computed in whole numbers first, so that a numerator and a denominator of
any size give the right number (the two conversions alone would give infinity over infinity for
parts beyond about 10³⁰⁸): the numerator is shifted so that the whole-number quotient has at least
64 significant bits, the quotient is cut to its first 64 bits, that number is converted (one
rounding to the nearest, of a number below 2⁶⁴), and the result is scaled by the power of two.
The cut comes before the rounding, so the result is within one unit in the last place of the
quotient; it is not always the nearest `Float`. A quotient beyond the range of `Float` is an
infinity.

This is where floating point begins. -/
def toFloat (q : Rat) : Float :=
  let n := q.num.natAbs
  let d := q.den
  if n.log2 < 53 && d.log2 < 53 then Float.ofInt q.num / d.toFloat
  else
    let shift := (64 + d.log2) - n.log2
    let quotient := (n <<< shift) / d
    let cut := quotient.log2 - 63
    let x := (quotient >>> cut).toFloat.scaleB ((cut : Int) - (shift : Int))
    if q.num < 0 then -x else x

/-! ### Sample grids -/

/-- The step `(hi - lo) / n` of the grid of `n` equal steps from `lo` to `hi` (for `n = 0`, the
step of one piece, `hi - lo`). -/
def gridStep (lo hi : Rat) (n : Nat) : Rat := (hi - lo) / (max n 1 : Nat)

/-- The `k`-th point of the grid of `n` equal steps from `lo` to `hi`: `k` steps after `lo`. -/
def gridPoint (lo hi : Rat) (n k : Nat) : Rat := lo + k * gridStep lo hi n

/-- The grid of `n + 1` points `lo + k (hi - lo) / n`, `k = 0, …, n`, in order (just `[lo]` when
`n = 0`). -/
def grid (lo hi : Rat) (n : Nat) : List Rat := (List.range (n + 1)).map (gridPoint lo hi n)

/-- The exact samples of `f` on the grid: each grid point with the value of `f` there. -/
def samples (f : Rat → Rat) (lo hi : Rat) (n : Nat) : List (Rat × Rat) :=
  (grid lo hi n).map fun x => (x, f x)

end Exact

end PILean
