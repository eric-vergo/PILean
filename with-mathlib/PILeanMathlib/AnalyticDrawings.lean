/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Axes
import PILean.Diagram.Sequence
import PILean.Exact.RealCyc
import PILean.Plot.Exact

/-!
# Drawings of roots of unity, Pascal's triangle, the Cantor set, distributions and polynomials

The definitions of the drawings, all from exact numbers. This module imports nothing from Mathlib,
so that a program that writes the figures does not need it. The modules
`PILeanMathlib.RootsOfUnity`, `PILeanMathlib.Pascal`, `PILeanMathlib.Cantor`,
`PILeanMathlib.Distribution` and `PILeanMathlib.PolynomialPlots` prove what they show, in terms of
the objects of Mathlib.

## Main definitions

* `drawRootsOfUnity n`: the complex numbers `z` with `z ^ n = 1`, the primitive ones in an accent.
* `pascalMod rows m`: Pascal's triangle modulo `m`.
* `drawCantor stages`: the first stages of the ternary Cantor set.
* `drawBinomial n p`: the binomial distribution as bars.
* `chebyshevSeries n`, `bernsteinSeries n k`: polynomials as lines of a plot.
-/

namespace PILeanMathlib

open PILean PILean.Exact PILean.Picture PILean.Diagram

/-- The binomial coefficient, by `k` multiplications and divisions. It is `Nat.choose`
(`binomialCoeff_eq`). -/
def binomialCoeff (n k : Nat) : Nat :=
  (List.range k).foldl (fun c i => c * (n - i) / (i + 1)) 1

/-! ### Roots of unity -/

/-- The dot of the number `exp (2πik/n)`, in the accent 1 when `k` and `n` are coprime. Its name is
`z` followed by `k`. -/
def rootOfUnity (n k : Nat) : Elem (PolygonField n) :=
  let e := dot (.pt (vertex n k)) |>.named s!"z{k}"
  if k.Coprime n then e.accent 1 |>.paint (.flat (.accent 1) true) else e

/-- The `n`-th roots of unity: the dots of `exp (2πik/n)` for `k = 0, …, n - 1`. The primitive ones
have the accent 1. -/
def drawRootsOfUnity (n : Nat) : Elem (PolygonField n) :=
  .scope {} ((List.range n).map (rootOfUnity n))

/-! ### Pascal's triangle -/

/-- The cell of the coefficient `n.choose k`, filled when `m` does not divide it. Row `n` is at the
height `-n`, and the rows are centered. -/
def pascalCell (rows m n k : Nat) : NumberCell where
  key := n * rows + k
  pos := (2 * (k : Int) - n, -(n : Int))
  marked := binomialCoeff n k % m != 0
  text := ""

/-- The first rows of Pascal's triangle modulo `m`: a cell is filled when `m` does not divide the
coefficient. -/
def pascalMod (rows m : Nat) : CellPlot where
  cells := (List.range rows).flatMap fun n => (List.range (n + 1)).map (pascalCell rows m n)
  solid := true

/-! ### The Cantor set -/

/-- The ends of the intervals of the stage `n` of the Cantor set, from left to right. -/
def cantorIntervals : Nat → List (Rat × Rat)
  | 0 => [(0, 1)]
  | n + 1 => (cantorIntervals n).map (fun p => (p.1 / 3, p.2 / 3)) ++
      (cantorIntervals n).map fun p => ((2 + p.1) / 3, (2 + p.2) / 3)

/-- The stage `n` of the Cantor set at the height `h`: a line for each interval. -/
def cantorLines {K : Type} [Scalar K] (n : Nat) (h : Rat) : List (Seg (Coord K)) :=
  (cantorIntervals n).flatMap fun p =>
    [.move (.pt (Scalar.ofRat p.1, Scalar.ofRat h)), .line (.pt (Scalar.ofRat p.2, Scalar.ofRat h))]

/-- The stages `0, …, stages - 1` of the Cantor set as one path, from the interval from 0 to 1 at
the height 0 downward, with the distance `gap` between two rows. -/
def drawCantor {K : Type} [Scalar K] (stages : Nat) (gap : Rat := 1 / 24) : Elem K :=
  draw (.segs ((List.range stages).flatMap fun n => cantorLines n (-(n * gap))))

/-! ### The binomial distribution -/

/-- The probability of `k` successes in `n` trials of probability `p`. -/
def binomialWeight (n : Nat) (p : Rat) (k : Nat) : Rat :=
  binomialCoeff n k * p ^ k * (1 - p) ^ (n - k)

/-- The tops of the bars: for each `k` from 0 to `n` the point with the abscissa `k` and the
probability of `k` as ordinate. -/
def binomialPoints (n : Nat) (p : Rat) : List (Rat × Rat) :=
  (List.range (n + 1)).map fun k : Nat => ((k : Rat), binomialWeight n p k)

/-- The binomial distribution as bars: one for each `k` from 0 to `n`, centered at `k`, with the
probability of `k` as height. It is drawn over axes, by `Axes.plot`. -/
def drawBinomial (n : Nat) (p : Rat) (width : Rat := 4 / 5) : Elem Rat :=
  bars "pmf" (binomialPoints n p) width

/-! ### Chebyshev and Bernstein polynomials -/

/-- The values of the Chebyshev polynomials `T n` and `T (n + 1)`, by the recursion. -/
def chebyshevPair : Nat → Rat → Rat × Rat
  | 0, x => (1, x)
  | n + 1, x =>
    let p := chebyshevPair n x
    (p.2, 2 * x * p.2 - p.1)

/-- The value of the Chebyshev polynomial `T n`, in `n` steps. -/
def chebyshevValue (n : Nat) (x : Rat) : Rat := (chebyshevPair n x).1

/-- The value of the Bernstein polynomial of degree `n` with the index `k`. -/
def bernsteinValue (n k : Nat) (x : Rat) : Rat := binomialCoeff n k * x ^ k * (1 - x) ^ (n - k)

/-- The line through the exact values of the Chebyshev polynomial `T n` at `steps + 1` points from
-1 to 1. -/
def chebyshevSeries (n : Nat) (steps : Nat := 128) : Plot.Series :=
  .ofExact s!"$T_{n}$" (chebyshevValue n) (-1) 1 steps

/-- The line through the exact values of the Bernstein polynomial of degree `n` with the index `k`
at `steps + 1` points from 0 to 1. -/
def bernsteinSeries (n k : Nat) (steps : Nat := 128) : Plot.Series :=
  .ofExact s!"$k = {k}$" (bernsteinValue n k) 0 1 steps

end PILeanMathlib
