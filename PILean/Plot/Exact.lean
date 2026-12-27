/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact
import PILean.Plot.Figure

/-!
# Plots of exact data

Two kinds of series whose plotted points are given as exact numbers:

* **Function plots.** `Series.ofExact label f lo hi n` plots an exact function `f : Rat → Rat` on
  the grid of `n + 1` points `lo + k (hi - lo) / n` (`Exact.grid`). The exact samples are
  `Exact.samples f lo hi n`.
* **Data plots.** `Series.ofSamples` plots a list of exact points, and `Series.ofIntPoints` plots a
  list of integer pairs. The list is plotted point for point.

Floating point begins at `Exact.toFloat`. `Exact.toPoint` converts one exact sample to a data point.
The series holds the converted samples, in order.

`Exact.toFloat` gives the correctly rounded quotient when numerator and denominator have at most 53
significant bits, if the conversions and the division of the platform round as IEEE 754 says.
-/

namespace PILean

open Canvas

namespace Exact

/-- An exact sample as a data point: where floating point begins. -/
def toPoint (p : Rat × Rat) : Point := ⟨toFloat p.1, toFloat p.2⟩

/-- An integer pair as an exact point. -/
def ofIntPair (p : Int × Int) : Rat × Rat := (p.1, p.2)

end Exact

namespace Plot

/-! ### Series built from exact values -/

namespace Series

/-- A line through exact points, in order: the series holds the points converted one by one
(`Exact.toPoint`), without markers. -/
def ofSamples (label : String) (ps : List (Rat × Rat)) (color : Option Rgba := none)
    (dash : Array Float := #[]) : Series :=
  .line label (ps.map Exact.toPoint).toArray color false dash

/-- Exact points as markers, in order. -/
def scatterOfSamples (label : String) (ps : List (Rat × Rat)) (color : Option Rgba := none)
    (radius : Option Float := none) : Series :=
  .scatter label (ps.map Exact.toPoint).toArray color radius

/-- The graph of the exact function `f` on the grid of `n + 1` points `lo + k (hi - lo) / n`, as
a line through the exact samples `Exact.samples f lo hi n`. -/
def ofExact (label : String) (f : Rat → Rat) (lo hi : Rat) (n : Nat)
    (color : Option Rgba := none) (dash : Array Float := #[]) : Series :=
  ofSamples label (Exact.samples f lo hi n) color dash

/-- A line through integer data points, in order, without markers. -/
def ofIntPoints (label : String) (ps : List (Int × Int)) (color : Option Rgba := none)
    (dash : Array Float := #[]) : Series :=
  ofSamples label (ps.map Exact.ofIntPair) color dash

/-- Integer data points as markers, in order. -/
def scatterOfIntPoints (label : String) (ps : List (Int × Int)) (color : Option Rgba := none)
    (radius : Option Float := none) : Series :=
  scatterOfSamples label (ps.map Exact.ofIntPair) color radius

end Series

end Plot

end PILean
