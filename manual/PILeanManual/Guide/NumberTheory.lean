/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta
import PILeanTest.ComplexDiagrams

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Analysis and Number Theory" =>
%%%
tag := "number-theory"
%%%

```lean -show
namespace PILeanManual.NumberTheoryGuide
```

The modules `PILean.Diagram.Sequence` and `PILean.Diagram.Lattice` draw sequences, grids of
numbers and lattices of the plane from the functions and the predicates. They follow the pattern
of {ref "combinatorics"}[Combinatorics and Order]. They have these parts:

* plain data
* a pure layout in exact rational coordinates
* a builder.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Diagram
```

The second import is for `@[figure]`, which records a figure
({ref "trust-build"}[Builds, Fingerprints and Checks]). You do not need it for a picture alone.

The package `pilean-mathlib` connects the figures of the gallery to the functions and the
predicates of Mathlib. {ref "mathlib-objects"}[Drawing Mathlib Objects] has the calls.

# Plots of Sequences
%%%
tag := "number-theory-sequences"
%%%

A {name}`PILean.Diagram.SeqPlot` has a range `lo, …, hi`, sequences `ℕ → ℚ` with their names,
and comparison curves. Point `n` of sequence `k` is a dot at `(sx n, sy (f n))`, for the exact
scales of {name}`PILean.Diagram.SeqPlot.layout`. A curve is the polyline through its values at
the indices of the range. The layout has these properties:

* The index axis starts at a multiple of its tick step (`0` for a range from `1`). Its ticks are
  at round indices.
* The two axes are a tenth of a unit outside the points, so that no point is on an axis.
* The legend shows a dot for a sequence and a line for a curve.
* The radius of the points decreases with their number (`dotRadiusFor`), so that points of
  neighboring indices stay apart.

```lean
/-- Euler's totient: the number of `a < n` with `gcd n a = 1`. -/
def phi (n : Nat) : Nat :=
  ((List.range n).filter fun a => Nat.gcd n a == 1).length

/-- The totient on `1, …, 30`. -/
def phiPlot : SeqPlot :=
  { lo := 1, hi := 30, series := [("φ(n)", fun n => phi n)] }

/-- The plot as a plane figure. -/
@[figure]
def phiFigure : Plane.Figure := phiPlot.figure.toPlane
```

:::figure PILeanManual.NumberTheoryGuide.phiFigure (alt := "A dot plot of Euler's totient for n from 1 to 30. The index axis goes from 0 to 30 with ticks every 5, and the value axis from 0 to 30. For n from 2, the dots of the primes lie on the line φ(n) = n − 1, and the others below it. The dot of n = 1 is at 1.")
:::

# Grids of Numbers
%%%
tag := "number-theory-grids"
%%%

A {name}`PILean.Diagram.CellPlot` is a list of unit cells at integer positions, and headings.
Each cell has a key, a mark and a text. A marked cell is tinted in accent 0. In a plot of `solid`
cells, a marked cell is filled opaque instead. Solid cells have no text and are drawn a small
distance apart. An unmarked cell has an outline in the faint ink.
{name}`PILean.Diagram.ulamCells` puts `1, …, count` on the square spiral of Ulam.

```lean
/-- True if `n` is prime: at least 2 and no divisor among
`2, …, n - 1`. -/
def isPrime (n : Nat) : Bool :=
  2 ≤ n && (List.range' 2 (n - 2)).all fun d => n % d != 0

/-- The numbers `1, …, 30` in three rows of ten, the primes marked. -/
def sieve : CellPlot where
  cells := (List.range 30).map fun i =>
    { key := i + 1, pos := ((i % 10 : Nat), -((i / 10 : Nat) : Int)),
      marked := isPrime (i + 1), text := toString (i + 1) }

/-- The sieve as a plane figure. -/
@[figure]
def sieveFigure : Plane.Figure := sieve.figure.toPlane
```

:::figure PILeanManual.NumberTheoryGuide.sieveFigure (alt := "The numbers 1 to 30 in three rows of ten cells. The cells of 2, 3, 5, 7, 11, 13, 17, 19, 23 and 29 are tinted.")
:::

# Lattices and Gaussian Integers
%%%
tag := "number-theory-lattices"
%%%

A {name}`PILean.Diagram.PlaneLattice` is the lattice `ℤ ω₁ + ℤ ω₂` of two rational periods, with
a window and a marking of its points by their coefficients. The drawing has these parts:

* a dot at each lattice point in the window, in accent 1 where marked, and in `plainInk` if not
* the fundamental parallelogram `0, ω₁, ω₁ + ω₂, ω₂` in accent 0
* the two axes. A point on an axis records that it is on the axis.

The points that the builder examines have the coefficients `|m|, |n| ≤ bound`. The bound is
calculated from the window and the inverse of the matrix of the periods.

```lean
/-- True if `a + b i` is a Gaussian prime. On an axis, this means that `|a +
b|` is a prime `≡ 3 (mod 4)`. Elsewhere, it means that `a² + b²` is prime.
-/
def gaussianPrime (a b : Int) : Bool :=
  if a = 0 || b = 0 then
    let k := (a + b).natAbs
    isPrime k && k % 4 == 3
  else isPrime (a.natAbs ^ 2 + b.natAbs ^ 2)

/-- The Gaussian integers with `|a|, |b| ≤ 3`, the Gaussian primes marked.
-/
def gaussian : PlaneLattice :=
  { w1 := (1, 0), w2 := (0, 1), lo := (-3, -3), hi := (3, 3),
    marked := gaussianPrime, plainInk := .faint }

/-- The lattice as a plane figure. -/
@[figure]
def gaussianFigure : Plane.Figure := gaussian.figure.toPlane
```

:::figure PILeanManual.NumberTheoryGuide.gaussianFigure (alt := "The Gaussian integers a + bi with |a| and |b| at most 3, as dots on a square grid. The grid has the two axes and the unit square. The Gaussian primes, such as 1 + i, 2 + i, 3 and 3i, are in color, and the others are faint.")
:::

# Mathlib's Objects
%%%
tag := "number-theory-mathlib"
%%%

The figures calculate with plain functions on the natural numbers and the integers. The gallery of
the package `pilean-mathlib` has these figures of functions and predicates of Mathlib:

:::table +header
*
  * Figure
  * What it draws
  * Range
*
  * Euler's totient
  * The points `(n, Nat.totient n)`.
  * `1 ≤ n ≤ 100`
*
  * The number of divisors
  * The points `(n, σ 0 n)`.
  * `1 ≤ n ≤ 100`
*
  * The prime-counting function
  * The points `(n, Nat.primeCounting n)`, and the polyline through
    `(n, n / (harmonic n - 1))`.
  * `2 ≤ n ≤ 100`
*
  * The Ulam spiral
  * The cells `1, …, 441`, each next to the one before. The cells of the primes are filled.
  * `1, …, 441`
*
  * Quadratic residues
  * For `p` in `3, 5, 7, 11, 13` and `a < p`, the cell shows `legendreSym p a`. It is marked when
    `a` is a nonzero square in `ZMod p`.
  * 39 cells
*
  * The Gaussian primes
  * The dots `a + b i` with `|a|, |b| ≤ 7`. The Gaussian primes are in color, and the other dots
    are faint.
  * 225 points
*
  * A lattice
  * The points of `Submodule.span ℤ {(1, 0), (1/2, 7/8)}` in the window, and the parallelogram
    `0, ω₁, ω₁ + ω₂, ω₂`.
  * `[-3, 3] × [-2, 2]`
:::

# Plots of Real Functions
%%%
tag := "number-theory-real"
%%%

The core has no real numbers. `pilean-mathlib` plots a real function `f` through an exact
rational approximant.

Such a plot holds the name of the function, the approximant, the interval `[lo, hi]` and the number
of steps. The title of the figure gives the name, the interval and the number of samples. It says
that they are samples of an approximant, but not of which one. The samples are exact values of the
approximant, not of `f`.

The picture does not say how far the polyline is from the graph of `f`, and PILean does not check
it. The distance is at most the sum of two errors. The first is the error of the approximant at the
grid points. The second is `M h² / 8`, the error of segments between samples `h` apart, where
`|f''| ≤ M`.

These are the plots of the gallery:

:::table +header
*
  * Function
  * Interval, steps
  * Approximant
*
  * `exp`
  * `[−2, 2]`, 128
  * Taylor polynomial of degree 15
*
  * `cos`
  * `[−3, 3]`, 96
  * Taylor polynomial of degree 16
*
  * `log`
  * `[1/2, 3/2]`, 64
  * 20 terms of its series at 1
*
  * `arctan`
  * `[−3/4, 3/4]`, 48
  * 20 terms of its series at 0
*
  * `√`
  * `[1/4, 4]`, 120
  * square roots to 30 binary digits
*
  * `sin`
  * `[−3, 3]`, 96
  * Taylor polynomial of degree 15
:::

The figure of `sin` is written out instead, and its title names the polynomial.

# Zeros and Poles
%%%
tag := "zeros-poles"
%%%

A {name}`PILean.Diagram.RationalPlot` draws the zeros (open circles) and the poles (crosses) of
a rational function. The data are the rational coefficients of the numerator and the
denominator, and the zeros and poles as Gaussian rationals with their multiplicities. A
multiplicity above 1 is written next to its point.

Two functions check the data in exact Gaussian rational arithmetic:

* {name}`PILean.Diagram.RationalPlot.Verified`: each given point is a root of exactly its
  multiplicity. That is, the derivatives of lower orders are zero there, and the derivative of
  its order is not zero. The points are distinct.
* {name}`PILean.Diagram.RationalPlot.Complete`: the multiplicities add up to the degrees.

:::figure PILeanTest.ComplexDiagrams.rationalFigure (alt := "The plane with its two axes from -2 to 2 and -3/2 to 3/2. There are open circles at i, -i and 1/2, the last with a 2 beside it. There are crosses at 1 + i, 1 - i and -3/2.")
The zeros and poles of `f(z) = (z² + 1)(z − 1/2)² / ((z² − 2z + 2)(z + 3/2))`.
:::

The link under each picture of this section goes to its page, which shows its declaration.

A {name}`PILean.DomainColouring` paints a complex function by the argument and the modulus of its
values, in floating point. It is an illustration. Its files are a PNG, and a PDF that contains the
PNG.

:::figure PILeanTest.ComplexDiagrams.domainColouring (alt := "The same function painted by color. Every hue meets at the zeros i, -i and 1/2 (twice round at 1/2), and at the poles 1 + i, 1 - i and -3/2. Bands of lightness crowd in at the zeros and out at the poles.") (format := "png")
The same function by domain coloring, an illustration.
:::

# Limits
%%%
tag := "number-theory-limits"
%%%

* Two points of a plot can be near each other, or near a comparison curve. The layout checks of
  plane figures ({ref "plane-checks"}[Checks]) report two points of a plot only when their discs
  overlap.
* The colors of a domain coloring are calculated in floating point. Near a zero or a pole, a pixel
  can have the color of its neighbor.

```lean -show
end PILeanManual.NumberTheoryGuide
```
