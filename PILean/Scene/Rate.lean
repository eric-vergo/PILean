/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Rates of a scene

A rate gives the progress of an act as a function of the fraction of its clip's time that has
passed. It is data: a list of knots, each with a piece that eases the way from the knot before.
The progress at a rational fraction is a rational number, computed with the arithmetic of the
rationals only.

A piece is a polynomial in Bernstein form (`Rate.Piece.poly`), which is exact, or the cubic Bézier
timing function of CSS (`Rate.Piece.spline`), whose value is in general not rational: its value
here is a rational approximation, `Rate.exact` is false for a rate that has one, and a clip under
such a rate is an illustration between its ends.

Rates by sine, exponential, circular and elastic functions are not rational at rational times and
are not supported.

## Main definitions

* `Rate.Piece`, `Rate.Knot`, `Rate`: the data.
* `Rate.eval`, `Rate.final`, `Rate.exact`, `Rate.wellFormed`.
* The rates by name: `Rate.smooth` (the default, smoothstep), `Rate.linear`, `Rate.easeIn`,
  `Rate.easeOut`, `Rate.smoother`, `Rate.smoothest`, `Rate.thereAndBack`,
  `Rate.thereAndBackWithPause`, `Rate.overshoot`, `Rate.wiggle`, `Rate.rushInto`, `Rate.rushFrom`,
  `Rate.doubleSmooth`, `Rate.runningStart`, `Rate.lingering`, the powers `Rate.powIn` and
  `Rate.powOut`, `Rate.backIn`, `Rate.backOut`, `Rate.bounceOut`, and `Rate.css`, `Rate.standard`.
* `Rate.squish`, `Rate.scaled`, `Rate.reversed`: rates made from rates.
-/

namespace PILean.Scene

namespace Rate

/-- One step of the algorithm of de Casteljau: the points between each two neighbors of the
list, at the fraction `s`. -/
def lerpPairs (s : Rat) : List Rat → List Rat
  | a :: b :: rest => (a + (b - a) * s) :: lerpPairs s (b :: rest)
  | _ => []

/-- `n` steps of the algorithm of de Casteljau on `l`, then the first number. -/
def casteljau (s : Rat) : Nat → List Rat → Rat
  | 0, l => l.headD 0
  | n + 1, l => casteljau s n (lerpPairs s l)

/-- The polynomial with the Bernstein coefficients `0`, `ys`, `1`, at `s`: its degree is the
length of `ys` plus one, it is 0 at 0 and 1 at 1. -/
def bernstein (ys : List Rat) (s : Rat) : Rat := casteljau s (ys.length + 1) (0 :: ys ++ [1])

/-- `x` brought into `[0, 1]`. -/
def clamp01 (x : Rat) : Rat := max 0 (min x 1)

/-- The parameter at which `bernstein [x₁, x₂]` is `u`, by `n` halvings of the interval from `lo`
to `hi`; the middle of an interval at which the polynomial is `u` is the result as it is. -/
def bisect (x₁ x₂ u : Rat) : Nat → Rat → Rat → Rat
  | 0, lo, hi => (lo + hi) / 2
  | n + 1, lo, hi =>
    let mid := (lo + hi) / 2
    let x := bernstein [x₁, x₂] mid
    if x = u then mid else if x < u then bisect x₁ x₂ u n mid hi else bisect x₁ x₂ u n lo mid

/-- The number of halvings for a spline piece: the parameter is within `2⁻²⁴` of the true one. -/
def splineHalvings : Nat := 24

/-- One piece of a rate: how progress through a part of a clip is eased, as a curve from
`(0, 0)` to `(1, 1)`. -/
inductive Piece where
  /-- The polynomial with the Bernstein coefficients `0`, `ys`, `1`. Its value at a rational
  progress is a rational number. `poly []` is the straight line, `poly [0, 1]` is smoothstep. -/
  | poly (ys : List Rat)
  /-- The cubic Bézier timing function of CSS with the control points `(x₁, y₁)` and
  `(x₂, y₂)`. Its value at a rational progress is in general not rational: `Piece.eval` gives an
  approximation, and a clip under it is an illustration. -/
  | spline (x₁ y₁ x₂ y₂ : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- The eased progress at the progress `u` of the piece, for `u` in `[0, 1]`. It is exact for a
polynomial piece. -/
def Piece.eval : Piece → Rat → Rat
  | .poly ys, u => bernstein ys u
  | .spline x₁ y₁ x₂ y₂, u =>
    bernstein [y₁, y₂] (bisect (clamp01 x₁) (clamp01 x₂) u splineHalvings 0 1)

/-- True if the piece is a polynomial. -/
def Piece.exact : Piece → Bool
  | .poly _ => true
  | .spline .. => false

/-- The piece run backward: the curve `s ↦ 1 - eval (1 - s)`. -/
def Piece.reversed : Piece → Piece
  | .poly ys => .poly (ys.reverse.map (1 - ·))
  | .spline x₁ y₁ x₂ y₂ => .spline (1 - x₂) (1 - y₂) (1 - x₁) (1 - y₁)

/-- The cubic polynomial with the Bernstein coefficients `0`, `y₁`, `y₂`, `1`. On the web it is
the timing function `cubic-bezier(1/3, y₁, 2/3, y₂)`. -/
def Piece.cubic (y₁ y₂ : Rat) : Piece := .poly [y₁, y₂]

/-- The piece of smoothstep, `3 x² - 2 x³`. -/
def Piece.smooth : Piece := .poly [0, 1]

/-- The linear piece. -/
def Piece.linear : Piece := .poly []

/-- A knot of a rate: at the fraction `time` of the clip's time, the progress is `value`. The
piece eases the way from the knot before it. -/
structure Knot where
  /-- The fraction of the clip's time, in `(0, 1]`. -/
  time : Rat
  /-- The progress there. It can be more than 1 (an overshoot) or less than 0. -/
  value : Rat
  /-- The easing from the knot before. -/
  piece : Piece := .smooth
  deriving DecidableEq, Repr, Inhabited

end Rate

/-- A rate: the progress of an act as a function of the fraction of its clip's time that has
passed. It starts at progress 0 and goes through its knots. The start and the end of a clip never
depend on its rate. The progress at the last knot is where the act ends: 1 for an ordinary rate,
0 for a rate that returns (`Rate.thereAndBack`). -/
structure Rate where
  /-- The knots, at strictly increasing times, the last at time 1. -/
  knots : List Rate.Knot
  deriving DecidableEq, Repr, Inhabited

namespace Rate

/-- The progress at `x`, from the knot at the time `t₀` with the value `v₀` through the knots
`ks`. `Rate.eval` calls it with `t₀ ≤ x`, and each step keeps that, so the knot whose piece is
used is after `t₀`. -/
def evalFrom (t₀ v₀ : Rat) : List Knot → Rat → Rat
  | [], _ => v₀
  | k :: ks, x =>
    if x < k.time then v₀ + (k.value - v₀) * k.piece.eval ((x - t₀) / (k.time - t₀))
    else evalFrom k.time k.value ks x

/-- The progress at the fraction `x` of the clip's time: 0 up to `x = 0`, and the value of the
last knot from its time on. -/
def eval (r : Rate) (x : Rat) : Rat := if x ≤ 0 then 0 else evalFrom 0 0 r.knots x

/-- The progress at the end of the clip. -/
def final (r : Rate) : Rat := r.eval 1

/-- True if every piece is a polynomial: the progress at every rational time is exact. -/
def exact (r : Rate) : Bool := r.knots.all (·.piece.exact)

/-- True if the times of `ks` increase strictly from `t₀` and the last is 1. -/
def wellFormedFrom (t₀ : Rat) : List Knot → Bool
  | [] => t₀ == 1
  | k :: ks => t₀ < k.time && wellFormedFrom k.time ks

/-- True if the rate has a knot, the times of its knots increase strictly from 0, and the last
is 1. -/
def wellFormed (r : Rate) : Bool := !r.knots.isEmpty && wellFormedFrom 0 r.knots

/-- True if the progress stays between `lo` and `hi`, by the coefficients of the pieces: a rate that
stays there by less can fail the test. -/
def within (r : Rate) (lo hi : Rat) : Bool :=
  ((0 :: r.knots.map (·.value)).zip r.knots).all fun (v₀, k) =>
    let ys := match k.piece with
      | .poly ys => ys
      | .spline _ y₁ _ y₂ => [y₁, y₂]
    (0 :: 1 :: ys).all fun y =>
      let v := v₀ + (k.value - v₀) * y
      decide (lo ≤ v) && decide (v ≤ hi)

/-- The rate of one piece from progress 0 to progress 1. -/
def ofPiece (p : Piece) : Rate := ⟨[{ time := 1, value := 1, piece := p }]⟩

/-- Smoothstep, `3 x² - 2 x³`: the default rate. It is exact. Manim: `smoothstep`; it stands for
Manim's `smooth`, which is built on a sigmoid. -/
def smooth : Rate := ofPiece .smooth

/-- Constant speed. Manim: `linear`. -/
def linear : Rate := ofPiece .linear

/-- A slow start: `x²`. -/
def easeIn : Rate := ofPiece (.poly [0])

/-- A slow end: `1 - (1 - x)²`. -/
def easeOut : Rate := ofPiece (.poly [1])

/-- The polynomial `6 x⁵ - 15 x⁴ + 10 x³`. Manim: `smootherstep`. -/
def smoother : Rate := ofPiece (.poly [0, 0, 1, 1])

/-- The polynomial of the degree 7 with three derivatives zero at each end. Manim:
`smoothererstep`. -/
def smoothest : Rate := ofPiece (.poly [0, 0, 0, 1, 1, 1])

/-- A slow start by the power `n + 1`: `xⁿ⁺¹` (quadratic for `n = 1`, cubic for `n = 2`, …). -/
def powIn (n : Nat) : Rate := ofPiece (.poly (List.replicate n 0))

/-- A slow end by the power `n + 1`: `1 - (1 - x)ⁿ⁺¹`. -/
def powOut (n : Nat) : Rate := ofPiece (.poly (List.replicate n 1))

/-- The first half of smoothstep, at twice the speed: a fast end. It stands for Manim's
`rush_into`. -/
def rushInto : Rate := ofPiece (.poly [0, 1 / 2])

/-- The second half of smoothstep: a fast start. It stands for Manim's `rush_from`. -/
def rushFrom : Rate := ofPiece (.poly [1 / 2, 1])

/-- Smoothstep to the middle, and smoothstep again to the end. It stands for Manim's
`double_smooth`. -/
def doubleSmooth : Rate := ⟨[{ time := 1 / 2, value := 1 / 2 }, { time := 1, value := 1 }]⟩

/-- There and back: the act is done at half of the time, and undone at the end. -/
def thereAndBack : Rate := ⟨[{ time := 1 / 2, value := 1 }, { time := 1, value := 0 }]⟩

/-- There, a pause for the fraction `pause` of the time, and back. -/
def thereAndBackWithPause (pause : Rat := 1 / 3) : Rate :=
  ⟨[{ time := (1 - pause) / 2, value := 1 }, { time := (1 + pause) / 2, value := 1 },
    { time := 1, value := 0 }]⟩

/-- Past the end by `by_` at `7 / 10` of the time, then back to the end. -/
def overshoot (by_ : Rat := 1 / 10) : Rate :=
  ⟨[{ time := 7 / 10, value := 1 + by_, piece := .poly [1] }, { time := 1, value := 1 }]⟩

/-- To one side, to the other side, and back to the start. -/
def wiggle : Rate :=
  ⟨[{ time := 1 / 4, value := 1 }, { time := 3 / 4, value := -1 }, { time := 1, value := 0 }]⟩

/-- A start in the wrong direction by `pull`, then to the end. Manim: `running_start`. -/
def runningStart (pull : Rat := -1 / 2) : Rate := ofPiece (.poly [0, pull, pull, 1, 1])

/-- Constant speed to the end at the fraction `upTo` of the time, then rest. Manim:
`lingering`. -/
def lingering (upTo : Rat := 4 / 5) : Rate :=
  ⟨[{ time := upTo, value := 1, piece := .linear }, { time := 1, value := 1 }]⟩

/-- The cubic polynomial that first goes back by the constant `c` of the "back" easings
(`1.70158`), then to the end. -/
def backIn (c : Rat := 170158 / 100000) : Rate := ofPiece (.poly [0, -c / 3])

/-- The cubic polynomial that goes past the end, then back to it. -/
def backOut (c : Rat := 170158 / 100000) : Rate := ofPiece (.poly [1 + c / 3, 1])

/-- Three bounces at the end: seven arcs of parabolas. -/
def bounceOut : Rate :=
  ⟨[{ time := 4 / 11, value := 1, piece := .poly [0] },
    { time := 6 / 11, value := 3 / 4, piece := .poly [1] },
    { time := 8 / 11, value := 1, piece := .poly [0] },
    { time := 9 / 11, value := 15 / 16, piece := .poly [1] },
    { time := 10 / 11, value := 1, piece := .poly [0] },
    { time := 21 / 22, value := 63 / 64, piece := .poly [1] },
    { time := 1, value := 1, piece := .poly [0] }]⟩

/-- The timing function `cubic-bezier(x₁, y₁, x₂, y₂)` of CSS. It is not exact. -/
def css (x₁ y₁ x₂ y₂ : Rat) : Rate := ofPiece (.spline x₁ y₁ x₂ y₂)

/-- The `ease-in-out` of CSS, the easing of `Anim.Easing.standard`. It is not exact. -/
def standard : Rate := css (42 / 100) 0 (58 / 100) 1

/-- The rate `r` run between the fractions `a` and `b` of the time, with a rest before and a rest
after. `a` and `b` are brought into `[0, 1]` first; with `a = b` the rate is not well formed.
Manim: `squish_rate_func`. -/
def squish (r : Rate) (a b : Rat) : Rate :=
  let a := clamp01 a
  let b := clamp01 b
  ⟨(if 0 < a then [{ time := a, value := 0, piece := .linear }] else []) ++
    r.knots.map (fun k => { k with time := a + (b - a) * k.time }) ++
    (if b < 1 then [{ time := 1, value := r.final, piece := .linear }] else [])⟩

/-- The rate with every progress multiplied by `k`: the act is done to the fraction `k`. Manim:
`not_quite_there`. -/
def scaled (r : Rate) (k : Rat) : Rate := ⟨r.knots.map fun n => { n with value := k * n.value }⟩

/-- The knots of the reversed rate: `ks` from the knot at `t₀` with the value `v₀`, for a rate
whose final progress is `fin`, in front of `acc`. -/
def reversedGo (fin : Rat) : Rat → Rat → List Knot → List Knot → List Knot
  | _, _, [], acc => acc
  | t₀, v₀, k :: ks, acc =>
    reversedGo fin k.time k.value ks
      ({ time := 1 - t₀, value := fin - v₀, piece := k.piece.reversed } :: acc)

/-- The rate run backward from its end: the progress `r.final - r.eval (1 - x)` at `x`. An act
and then its inverse under this rate show the act backward in time (`Clip.reverse`). -/
def reversed (r : Rate) : Rate := ⟨reversedGo r.final 0 0 r.knots []⟩

end Rate

end PILean.Scene
