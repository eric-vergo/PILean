/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Lattice
import PILean.Diagram.ZeroPole
import PILean.Trust.Attr
import PILeanMathlib.AnalyticDrawings

/-!
# Roots of unity, Pascal's triangle, the Cantor set, distributions, polynomials, periods: the
figures

Each figure defines its object first, where it has one, and then the picture. This module imports
nothing from Mathlib; `PILeanMathlib.Examples.Analytic` proves what the figures show.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Exact PILean.Picture PILean.Diagram PILeanMathlib

/-! ### Roots of unity -/

/-- The text beside the number `exp (2πik/12)`, a little outside the unit circle. -/
def powerLabel (k : Nat) : Elem (PolygonField 12) :=
  node s!"power{k}" (if k = 0 then "$1$" else if k = 1 then "$\\zeta$" else s!"$\\zeta^\{{k}}$")
    |>.pos (.pt (Vec.vsmul (Scalar.ofRat (23 / 20)) (vertex 12 k)))

/-- The twelfth roots of unity. The four primitive ones have the accent. -/
@[figure]
def rootsFigure : Picture (PolygonField 12) where
  title := "The twelfth roots of unity"
  width := 300
  view := some ((Scalar.ofRat (-13 / 10), Scalar.ofRat (-13 / 10)),
    (Scalar.ofRat (13 / 10), Scalar.ofRat (13 / 10)))
  elems := [
    circle (.pt Vec.origin) (.pt (vertex 12 0)) |>.faint,
    drawRootsOfUnity 12,
    .scope {} ((List.range 12).map powerLabel)]

/-! ### Pascal's triangle -/

/-- The first 32 rows of Pascal's triangle modulo 2. -/
def pascalTwo : CellPlot := pascalMod 32 2

/-- The odd binomial coefficients of the first 32 rows. -/
@[figure]
def pascalFigure : Diagram :=
  { pascalTwo.figure with title := "The odd binomial coefficients", width := 560 }

/-! ### The Cantor set -/

/-- The first six stages of the ternary Cantor set. -/
@[figure]
def cantorFigure : Picture Rat where
  title := "The first six stages of the Cantor set"
  width := 560
  elems := [drawCantor 6 |>.accent 0 |>.width 4]

/-! ### The binomial distribution -/

/-- The axes of the distribution. -/
def binomialAxes : Axes Rat where
  x := { lo := -1 / 2, hi := 25 / 2, label := "$k$"
         ticks := (List.range 13).map fun k : Nat => ⟨(k : Rat), s!"${k}$"⟩ }
  y := { Axis.every 0 (1 / 4) (1 / 20) (decimalText 2) with grid := true, label := "probability" }
  size := (6, 3)

/-- The number of successes in twelve trials with the probability `1 / 3`. -/
@[figure]
def binomialFigure : Picture Rat :=
  binomialAxes.plot [drawBinomial 12 (1 / 3)]
    |>.picture (title := "The binomial distribution with n = 12 and p = 1/3")

/-! ### Chebyshev and Bernstein polynomials -/

/-- The Chebyshev polynomials of the degrees 1 to 5. -/
@[figure]
def chebyshevFigure : Plot.Figure where
  title := "Chebyshev polynomials"
  panels := #[{
    x := { label := "$x$" }
    y := { label := "$T_n(x)$" }
    series := #[chebyshevSeries 1, chebyshevSeries 2, chebyshevSeries 3, chebyshevSeries 4,
      chebyshevSeries 5] }]

/-- The Bernstein polynomials of degree 4. -/
@[figure]
def bernsteinFigure : Plot.Figure where
  title := "The Bernstein polynomials of degree 4"
  panels := #[{
    x := { label := "$x$" }
    y := { label := "$B_{4,k}(x)$" }
    series := #[bernsteinSeries 4 0, bernsteinSeries 4 1, bernsteinSeries 4 2, bernsteinSeries 4 3,
      bernsteinSeries 4 4] }]

/-! ### Zeros and poles -/

/-- The function `z³ / (z⁴ - 1)²` with its zeros and its poles. -/
def quotient : RationalPlot where
  name := "$z^3 / (z^4 - 1)^2$"
  num := [0, 0, 0, 1]
  den := [1, 0, 0, 0, -2, 0, 0, 0, 1]
  zeros := [((0, 0), 3)]
  poles := [((1, 0), 2), ((0, 1), 2), ((-1, 0), 2), ((0, -1), 2)]
  lo := (-3 / 2, -3 / 2)
  hi := (3 / 2, 3 / 2)

/-- The zeros and the poles of `z³ / (z⁴ - 1)²` with their orders. -/
@[figure]
def ordersFigure : Diagram := quotient.figure

/-! ### A period lattice -/

/-- The lattice of the periods `ω₁ = 1 + i / 4` and `ω₂ = 1 / 4 + i`. The marked points are those of
the sublattice of the periods `ω₁ + ω₂` and `ω₁ - ω₂`. -/
def periods : PlaneLattice where
  w1 := (1, 1 / 4)
  w2 := (1 / 4, 1)
  lo := (-3, -2)
  hi := (3, 2)
  marked m n := (m + n) % 2 == 0

/-- A period lattice and its sublattice of index 2. -/
@[figure]
def periodFigure : Diagram :=
  { periods.figure with title := "A period lattice with a sublattice of index 2" }

/-- The plots by file stem. -/
def analyticPlots : Array (String × Plot.Figure) :=
  #[("chebyshev", chebyshevFigure), ("bernstein", bernsteinFigure)]

/-- The diagrams by file stem. -/
def analyticDiagrams : Array (String × Diagram) :=
  #[("pascal-mod-2", pascalFigure), ("orders", ordersFigure), ("period-lattice", periodFigure)]

/-- The pictures over the rational numbers by file stem. -/
def analyticPictures : Array (String × Picture Rat) :=
  #[("cantor-set", cantorFigure), ("binomial", binomialFigure)]

end PILeanMathlib.Examples
