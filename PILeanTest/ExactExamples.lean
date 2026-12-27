/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Pictures of exact data

One picture of each kind that is drawn from an exact Lean object. `PILeanTest.Exact` has the checks.

* `exactFunction`: a function plot. The curve is drawn through the exact samples of the
  functions `cubic` and `parabola` on the grid of 24 steps from `-3/2` to `3/2`.
* `exactData`: a data plot. The line and the markers are drawn through the integer list
  `residues`.
* `exactGraph`: a graph. Its nodes are the numbers 1 to 12. Its edges are the pairs `a < b` with
  `a ∣ b`.
* `exactClock`: an animation. Frame `i` is the drawing at the time `i / 10`.
-/

namespace PILeanTest.ExactExamples

open PILean PILean.Plot

/-! ### A function plot -/

/-- The cubic `x³ - x`, exact. -/
def cubic (x : Rat) : Rat := x * x * x - x

/-- The parabola `x² - 1`, exact. -/
def parabola (x : Rat) : Rat := x * x - 1

/-- The left end of the interval: `-3/2`. -/
def lo : Rat := -3 / 2

/-- The right end of the interval: `3/2`. -/
def hi : Rat := 3 / 2

/-- The number of steps of the grid. -/
def steps : Nat := 24

/-- The cubic's series: a line through its 25 exact samples. -/
def cubicSeries : Series := .ofExact "$x^3 - x$" cubic lo hi steps

/-- The parabola's series. -/
def parabolaSeries : Series := .ofExact "$x^2 - 1$" parabola lo hi steps (dash := #[5, 4])

/-- Two polynomials, plotted from exact samples. -/
@[figure illustration]
def exactFunction : Figure where
  title := "Two polynomials from exact samples"
  panels := #[{
      x := { label := "x" }, y := { label := "y" },
      series := #[cubicSeries, parabolaSeries] }]

/-! ### A data plot -/

/-- The data: `k² mod 17`, centred, for `k = 0, …, 24`, as integer pairs. -/
def residues : List (Int × Int) :=
  (List.range 25).map fun (k : Nat) => (Int.ofNat k, Int.ofNat (k * k % 17) - 8)

/-- Quadratic residues modulo 17, drawn as a line and as markers over it. -/
@[figure illustration]
def exactData : Figure where
  title := "Squares modulo 17"
  panels := #[{
      x := { label := "$k$" }, y := { label := "$(k^2 \\bmod 17) - 8$" },
      series := #[.ofIntPoints "line" residues, .scatterOfIntPoints "points" residues] }]

/-! ### A graph -/

/-- The nodes: the numbers 1 to 12. -/
def numbers : List Nat := (List.range 12).map (· + 1)

/-- True if `a` is joined to `b` by divisibility: `a < b` and `a` divides `b`. -/
def properDivisor (a b : Nat) : Bool := a < b && b % a == 0

/-- The numbers 1 to 12 with the relation "is a proper divisor of". -/
@[figure illustration]
def exactGraph : PILean.Graph :=
  Graph.ofRelation numbers properDivisor toString

/-! ### An animation -/

/-- One frame of the clock: a dot at the angle `2π t` (one turn per second) on a circle. -/
def clockFrame (t : Float) : Canvas.Shape :=
  let a := 2 * 3.141592653589793 * t
  let c : Point := ⟨100 + 70 * a.cos, 100 + 70 * a.sin⟩
  .group #[
    .path (Canvas.circle ⟨100, 100⟩ 70) none (some { ink := ⟨190, 195, 205, 255⟩, width := 2 }),
    .path (Canvas.circle c 12) (some (.solid ⟨41, 98, 255, 255⟩)) none]

/-- A dot going once round a circle: 10 frames per second for one second, played once. -/
@[figure illustration]
def exactClock : Animation :=
  { width := 200, height := 200, fps := 10, duration := 1, loops := 1, frame := clockFrame,
    text := Style.light.text, fontFamily := Style.light.fontFamily }

end PILeanTest.ExactExamples
