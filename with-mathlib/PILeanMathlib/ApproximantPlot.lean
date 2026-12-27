/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean

/-!
# Plots of real functions from exact samples of an approximant

An `ApproximantPlot` plots a real function by an exact rational approximant: the polyline through
the exact samples of `approx` on the grid of `steps` steps from `lo` to `hi`. The figure writes the
function's name, the interval and the number of samples in its title, which says that they are
samples of an approximant. The curve's name is the label of its series; a figure with one series
draws no legend, so the picture does not show which approximant it is.

The samples are exact values of `approx`. Nothing here compares `approx` with the real function that
`name` names, and the figure does not say how far the polyline is from the graph of that function.

This module needs PILean only, so that a figure of the kind is drawn by a program without Mathlib.

## Main definitions

* `ApproximantPlot`, `ApproximantPlot.series`, `ApproximantPlot.title`, `ApproximantPlot.figure`,
  `ApproximantPlot.ratText`.
-/

namespace PILeanMathlib

open PILean PILean.Plot

/-- A real function plotted by an exact approximant. -/
structure ApproximantPlot where
  /-- The function as the figure names it, `exp x` say. -/
  name : String
  /-- What the curve is, the label of its series (a Taylor polynomial, say). -/
  curve : String
  /-- The exact function drawn. -/
  approx : Rat → Rat
  /-- The left end of the interval. -/
  lo : Rat
  /-- The right end of the interval. -/
  hi : Rat
  /-- The number of steps of the grid. -/
  steps : Nat

namespace ApproximantPlot

/-- The curve: the line through the exact samples of the approximant. -/
def series (c : ApproximantPlot) : Series := .ofExact c.curve c.approx c.lo c.hi c.steps

/-- A rational number as a title writes it: `p/q`, with the minus sign `−`. -/
def ratText (q : Rat) : String := if q < 0 then "−" ++ toString (-q) else toString q

/-- The title: the function, the interval and the number of samples of the approximant. -/
def title (c : ApproximantPlot) : String :=
  s!"{c.name} on [{ratText c.lo}, {ratText c.hi}] from {c.steps + 1} exact samples of an \
    approximant"

/-- The figure: one panel with the curve, the axes named `x` and `y`. -/
def figure (c : ApproximantPlot) : Figure where
  title := c.title
  panels := #[{ x := { label := "x" }, y := { label := "y" }, series := #[c.series] }]

end ApproximantPlot

end PILeanMathlib
