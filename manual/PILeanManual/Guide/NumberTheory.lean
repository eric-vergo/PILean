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
* a builder
* a decidable `Faithful` predicate that reads the diagram back. It accounts for each mark by
  class, with the shape, the exact position and the color role. It refuses a mark of all other
  parts.
* a theorem that the builder satisfies the predicate.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Diagram
```

The second import is for `@[figure]` and `figure_links`, which record a figure and the theorem
about it ({ref "trust"}[Trust and Proofs]). You do not need it for a picture alone.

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
* The radius of the points decreases with their number (`dotRadiusFor`), so that near points
  never overlap.

* {name}`PILean.Diagram.SeqPlot.draw_faithful`: the points ({name}`PILean.Diagram.Diagram.data`)
  are exactly `(k, n, point n (f n))`, sequence by sequence. The marks of points, curves and
  decorations are exactly the marks of the builder, with their colors. The decorations are the
  axes, the ticks, the tick labels, the samples and names of the legend, and the name of the
  index axis. Nothing more is drawn.
* {name}`PILean.Diagram.SeqPlot.mem_data`: `(k, n, p)` is drawn exactly when sequence `k` is
  `f`, `lo ≤ n ≤ hi` and `p` is the point of `n` and `f n`.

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

/-- The figure is the plot's diagram, drawn faithfully, and the values are
the totient's, written out.
The statement begins with the figure written out, with the definitions it is
built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem phiFigure_spec :
    phiPlot = ({
      lo := 1, hi := 30, series := [("φ(n)", fun n => phi n)] } :
        SeqPlot) ∧
    (∀ (n : Nat), phi n =
      (((List.range n).filter fun a => Nat.gcd n a == 1).length : Nat)) ∧
    (phiFigure = phiPlot.figure.toPlane ∧
    phiPlot.Faithful phiPlot.layout phiPlot.figure ∧
    phiPlot.series.map (fun s => phiPlot.indices.map s.2) =
      [[1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8,
        12, 10, 22, 8, 20, 12, 18, 12, 28, 8]]) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  exact ⟨rfl, phiPlot.builder_faithful (by decide +kernel),
    by decide +kernel⟩

figure_links phiFigure phiFigure_spec
```

:::figure PILeanManual.NumberTheoryGuide.phiFigure (alt := "A dot plot of Euler's totient for n from 1 to 30. The index axis goes from 0 to 30 with ticks every 5, and the value axis from 0 to 30. The dots of the primes lie on the line φ(n) = n − 1, and the others below it.")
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

* {name}`PILean.Diagram.CellPlot.draw_faithful`: the marks of cells and their texts are exactly
  the cells of the data, cell by cell. They are at their positions, in the color of their mark. The
  headings are the headings of the plot. Nothing more is drawn.
* {name}`PILean.Diagram.CellPlot.mem_marked`: each cell is drawn as its square in the color of
  its mark.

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

/-- The figure is drawn faithfully, and the marked numbers are the primes
below 30.
The statement begins with the figure written out, with the definitions it is
built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem sieveFigure_spec :
    sieve = ({
      cells := (List.range 30).map fun i =>
        { key := i + 1, pos := ((i % 10 : Nat), -((i / 10 : Nat) : Int)),
          marked := isPrime (i + 1),
          text := toString (i + 1) } } : CellPlot) ∧
    (∀ (n : Nat), isPrime n =
      (2 ≤ n && (List.range' 2 (n - 2)).all fun d => n % d != 0 : Bool)) ∧
    (sieveFigure = sieve.figure.toPlane ∧ sieve.Faithful sieve.figure ∧
    (sieve.cells.filter (·.marked)).map (·.key) =
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  exact ⟨rfl, sieve.builder_faithful (by decide +kernel),
    by decide +kernel⟩

figure_links sieveFigure sieveFigure_spec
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

* {name}`PILean.Diagram.PlaneLattice.draw_faithful`: the dots
  ({name}`PILean.Diagram.Diagram.dots`) are exactly the points in the window among the
  candidates, each in the color of its mark. The parallelogram and the axes are the marks of the
  builder. Nothing more is drawn.
* {name}`PILean.Diagram.PlaneLattice.mem_points`: `(m, n)` is drawn exactly when
  `|m|, |n| ≤ bound` and `m ω₁ + n ω₂` is in the window. The proof that `bound` is large enough,
  so that each lattice point of the window is drawn, uses inequalities over ℚ. It is in
  `pilean-mathlib` (`PlaneLattice.natAbs_le_bound`). There, the dots are shown to be exactly the
  points of `Submodule.span ℤ {ω₁, ω₂}` in the window, each one time.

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

/-- The figure is drawn faithfully, and the marked points are these
twenty-four.
The statement begins with the figure written out, with the definitions it is
built from, so that it determines the whole figure
(`PILean.Trust.figurePinProblem?`). -/
theorem gaussianFigure_spec :
    gaussian = (
      { w1 := (1, 0), w2 := (0, 1), lo := (-3, -3), hi := (3, 3),
        marked := gaussianPrime, plainInk := .faint } : PlaneLattice) ∧
    (∀ (a b : Int), gaussianPrime a b = (
      if a = 0 || b = 0 then
        let k := (a + b).natAbs
        isPrime k && k % 4 == 3
      else isPrime (a.natAbs ^ 2 + b.natAbs ^ 2) : Bool)) ∧
    (∀ (n : Nat), isPrime n =
      (2 ≤ n && (List.range' 2 (n - 2)).all fun d => n % d != 0 : Bool)) ∧
    (gaussianFigure = gaussian.figure.toPlane ∧
    gaussian.Faithful gaussian.figure ∧
    gaussian.points.filter (fun (a, b) => gaussian.marked a b) =
      [(-3, -2), (-3, 0), (-3, 2), (-2, -3), (-2, -1), (-2, 1), (-2, 3),
        (-1, -2), (-1, -1), (-1, 1), (-1, 2), (0, -3), (0, 3), (1, -2),
        (1, -1), (1, 1), (1, 2), (2, -3), (2, -1), (2, 1), (2, 3),
        (3, -2), (3, 0), (3, 2)]) := by
  refine ⟨rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  exact ⟨rfl, gaussian.builder_faithful (by decide +kernel),
    by decide +kernel⟩

figure_links gaussianFigure gaussianFigure_spec
```

:::figure PILeanManual.NumberTheoryGuide.gaussianFigure (alt := "The Gaussian integers a + bi with |a| and |b| at most 3, as dots on a square grid. The grid has the two axes and the unit square. The Gaussian primes, such as 1 + i, 2 + i, 3 and 3i, are in color, and the others are faint.")
:::

# Mathlib's Objects
%%%
tag := "number-theory-mathlib"
%%%

The figures calculate with plain functions on the natural numbers and the integers. The package
`pilean-mathlib` proves that those functions are equal to the functions of Mathlib for all
arguments. It states the theorem of each figure with the definitions of Mathlib. Each theorem
pins the names, labels and marks of the figure, through the `Faithful` of the kind. `lake test`
in `with-mathlib/` compiles changed copies of the figures, and each change must break the theorem of
the figure.

:::table +header
*
  * Figure
  * Soundness and completeness (proved)
  * Range
*
  * Euler's totient
  * The points are exactly `(n, Nat.totient n)`.
  * `1 ≤ n ≤ 100`
*
  * The number of divisors
  * The points are exactly `(n, σ 0 n)`.
  * `1 ≤ n ≤ 100`
*
  * The prime-counting function
  * The points are exactly `(n, Nat.primeCounting n)`. The curve is the polyline through
    `(n, n / (harmonic n - 1))`.
  * `2 ≤ n ≤ 100`
*
  * The Ulam spiral
  * The cells are `1, …, 441`, each next to the one before, no two at one place. A cell is filled
    exactly when its number is `Nat.Prime`.
  * `1, …, 441`
*
  * Quadratic residues
  * For `p` in `3, 5, 7, 11, 13` and `a < p`, the cell is marked exactly when `a` is a nonzero
    square in `ZMod p` and shows `legendreSym p a`. There are no other cells.
  * 39 cells
*
  * The Gaussian primes
  * The dots are exactly the `a + b i` with `|a|, |b| ≤ 7`, in color exactly when
    `Prime (⟨a, b⟩ : GaussianInt)`, faint exactly when not.
  * 225 points
*
  * A lattice
  * The dots are exactly the points of `Submodule.span ℤ {(1, 0), (1/2, 7/8)}` in the window, each
    once. The parallelogram is `0, ω₁, ω₁ + ω₂, ω₂`.
  * `[-3, 3] × [-2, 2]`
:::

The Gaussian primes are decided in the two directions:

* A marked point has a prime norm, or it is a unit times a rational prime `≡ 3 (mod 4)`. Thus it
  is prime by the theorems of Mathlib.
* An unmarked point is `0`, a unit, or the product of two Gaussian integers of norm greater than
  one. A search finds the factors, and the kernel checks them.

The figures do not draw Möbius sums. The kernel cannot evaluate `ArithmeticFunction.moebius` of
Mathlib in practice, and this package does not prove its equality with a plain function.

# Certified Plots of Real Functions
%%%
tag := "number-theory-certified"
%%%

The core has no real numbers. `pilean-mathlib` plots a real function `f` through an exact
rational approximant, and it proves how near the drawing is.

A `CertifiedPlot` holds the name of the function, the approximant, the interval `[lo, hi]`, the
number of steps and the bound `delta`. Its figure writes all four in its title.

`CertifiedPlot.Certifies c f` says that the polyline through the exact samples is *vertically
within* `delta` of the graph of `f` over `[lo, hi]`. That is, the polyline is over the interval,
and it has a point above each abscissa of the interval. Also, each point `(x, y)` of the polyline
has `|y - f x| ≤ delta`. The proved bound is the sum of two errors. The first is the error `ε` of the
approximant at the grid points. The second is `M h² / 8`, the error of segments between samples
`h` apart, where `|f''| ≤ M`.

:::table +header
*
  * Function
  * Interval, steps
  * Approximant
  * Bound (pixels at the gallery size)
*
  * `exp`
  * `[−2, 2]`, 128
  * Taylor polynomial of degree 15
  * `1/1000` (0.036)
*
  * `cos`
  * `[−3, 3]`, 96
  * Taylor polynomial of degree 16
  * `1/2000` (0.071)
*
  * `log`
  * `[1/2, 3/2]`, 64
  * 20 terms of its series at 1
  * `1/8000` (0.025)
*
  * `arctan`
  * `[−3/4, 3/4]`, 48
  * 20 terms of its series at 0
  * `1/5000` (0.029)
*
  * `√`
  * `[1/4, 4]`, 120
  * square roots to 30 binary digits
  * `1/4000` (0.048)
*
  * `sin`
  * `[−3, 3]`, 96
  * Taylor polynomial of degree 15
  * `1/2000` (0.071)
:::

The bound is loose where `|f''|` is smaller than its maximum over the interval. The tests of the
package calculate the pixels in floating point. The theorem is about the exact polyline. The
step from the polyline to the pixels is tested, not proved.

# Zeros and Poles
%%%
tag := "zeros-poles"
%%%

A {name}`PILean.Diagram.RationalPlot` draws the zeros (open circles) and the poles (crosses) of
a rational function. The data are the rational coefficients of the numerator and the
denominator, and the zeros and poles as Gaussian rationals with their multiplicities. A
multiplicity above 1 is written next to its point.

Exact Gaussian rational arithmetic decides two statements about the data:

* {name}`PILean.Diagram.RationalPlot.Verified`: each given point is a root of exactly its
  multiplicity. That is, the derivatives of lower orders are zero there, and the derivative of
  its order is not zero. The points are distinct.
* {name}`PILean.Diagram.RationalPlot.Complete`: the multiplicities add up to the degrees.

`pilean-mathlib` changes these statements into `Polynomial.rootMultiplicity` over ℂ, and into
the statement that each complex root is marked.

:::figure PILeanTest.ComplexDiagrams.rationalFigure (alt := "The plane with its two axes from -2 to 2 and -3/2 to 3/2. There are open circles at i, -i and 1/2, the last with a 2 beside it. There are crosses at 1 + i, 1 - i and -3/2.") (links := PILeanTest.ComplexDiagrams.rationalFigure_spec)
The zeros and poles of `f(z) = (z² + 1)(z − 1/2)² / ((z² − 2z + 2)(z + 3/2))`.
:::

A {name}`PILean.DomainColouring` paints a complex function by the argument and the modulus of its
values, in floating point. It is an illustration, marked `@[figure illustration]`, with no
theorem. Its files are a PNG, and a PDF that contains the PNG.

:::figure PILeanTest.ComplexDiagrams.domainColouring (alt := "The same function painted by color. Every hue meets at the zeros i, -i and 1/2 (twice round at 1/2), and at the poles 1 + i, 1 - i and -3/2. Bands of lightness crowd in at the zeros and out at the poles.") (format := "png")
The same function by domain coloring, an illustration.
:::

# What Is Proved and What Is Tested
%%%
tag := "number-theory-proved"
%%%

These facts are proved:

* which marks are drawn, of which part, at which exact rational positions, and with which color
  role
* that the points of a plot are the values of its sequences on its range
* that the cells and the texts of a grid are its data
* that the dots of a lattice are the lattice points in its window
* in `pilean-mathlib`, the same facts for Mathlib's totient, divisor function, prime-counting
  function, harmonic numbers, primality, Legendre symbol, Gaussian primes and spans.

These properties are tested:

* that the pictures are good: the axes away from the points, round ticks, and the points of a
  plot apart
* the layout checks of plane figures in the two themes. Here, two points of a plot can be nearer
  than the markers of a geometric figure if their discs do not overlap. A point can also be near
  a comparison curve.
* the values of the colors, floating point and the pixels.

```lean -show
end PILeanManual.NumberTheoryGuide
```
