/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Axis ticks

Tick positions chosen by a nice-numbers rule and their labels.

## Main definitions

* `niceStep`: the step `1`, `2` or `5` times a power of ten that puts closest to the target
  number of ticks on an interval.
* `Ticks`, `niceTicks`: the step, the interval widened to whole steps, and the tick values (each
  an integer multiple of the step, so no error accumulates).
* `fmtFixed`, `tickLabel`: a value with a fixed number of decimals, the minus sign as U+2212.

## References

* Paul S. Heckbert, "Nice numbers for graph labels", in *Graphics Gems*, Academic Press, 1990. This
  is the 1-2-5 rule. Here the step is chosen by the number of ticks that it gives.
-/

namespace PILean.Plot

/-- `10 ^ k` for an integer `k`. -/
def pow10 (k : Int) : Float :=
  if k < -308 then (10 : Float) ^ Float.ofInt k
  else if k ≥ 0 then (10 : Float) ^ k.toNat.toFloat else 1 / (10 : Float) ^ (-k).toNat.toFloat

/-- `⌊x⌋` as an integer. It is 0 for a non-finite value, and magnitudes are clamped at 2⁶². -/
def floorInt (x : Float) : Int :=
  if x.isNaN || x.isInf then 0
  else
    let y := if x > 4.6e18 then 4.6e18 else if x < -4.6e18 then -4.6e18 else x
    if y ≥ 0 then y.floor.toUInt64.toNat else -((-y).ceil.toUInt64.toNat : Int)

/-- `⌈x⌉` as an integer. -/
def ceilInt (x : Float) : Int := -floorInt (-x)

/-- The number of multiples of `step` in `[lo, hi]`. -/
def ticksIn (lo hi step : Float) : Nat := (floorInt (hi / step) - ceilInt (lo / step) + 1).toNat

/-- The decimal exponent of a step: the `k` with `step = m · 10^k`, `m ∈ {1, 2, 5}`. -/
def stepExponent (step : Float) : Int := floorInt (step.log10 + 1e-9)

/-- The step among `{1, 2, 5} · 10^k` whose multiples in `[lo, hi]` number closest to `target` (the
larger step on a tie). It is `1` for an empty or non-finite interval. -/
def niceStep (lo hi : Float) (target : Nat := 5) : Float := Id.run do
  let span := hi - lo
  if !(span > 0) || span.isInf then return 1
  let k := floorInt (span / (max target 1).toFloat).log10
  let mut best : Float := 1
  let mut bestErr : Nat := 1000000
  for e in [k - 1, k, k + 1] do
    for m in [1, 2, 5] do
      let s := m * pow10 e
      let n := ticksIn lo hi s
      let err := if n ≥ target then n - target else target - n
      if err < bestErr || (err == bestErr && s > best) then best := s; bestErr := err
  return best

/-- The integers from `a` to `b`, ascending (none when `b < a`): the multipliers of the step at
the ticks of an axis. `PILean.Plot.Proofs` proves they ascend strictly and lie in `[a, b]`. -/
def tickMultipliers (a b : Int) : List Int :=
  (List.range (b - a + 1).toNat).map fun (i : Nat) => a + (i : Int)

/-- The position `v` of `[lo, hi]` mapped onto `[a, b]` (the middle for an empty interval). -/
def mapLinear (lo hi a b v : Float) : Float :=
  if hi == lo then (a + b) / 2 else a + (v - lo) / (hi - lo) * (b - a)

/-- Ticks on an axis. -/
structure Ticks where
  /-- The step between ticks. -/
  step : Float
  /-- The interval shown: the data interval, widened to whole steps when asked. -/
  lo : Float
  /-- The upper end of the interval shown. -/
  hi : Float
  /-- The tick values, ascending. -/
  values : Array Float
  /-- The decimals the labels need. -/
  decimals : Nat
  deriving Inhabited, Repr

/-- The largest magnitude of the ends of an axis's interval. `niceTicks` clamps the ends to
`[-maxAxisMagnitude, maxAxisMagnitude]`, so that the interval's length and its ticks are finite.
Data beyond these values lies outside the interval shown. -/
def maxAxisMagnitude : Float := 1e300

/-- The most ticks that `niceTicks` gives. An interval that would have more gets none. -/
def maxTickCount : Nat := 10000

/-- The ticks of `[lo, hi]` by `niceStep`. With `snap`, the interval is widened to the multiples of
the step around it. The ends are clamped to `[-maxAxisMagnitude, maxAxisMagnitude]`. A degenerate
interval is widened by one unit (or half its magnitude) each way. A non-finite one becomes
`[0, 1]`. There are at most `maxTickCount` ticks. -/
def niceTicks (lo0 hi0 : Float) (target : Nat := 5) (snap : Bool := true) : Ticks :=
  let bad := lo0.isNaN || hi0.isNaN || lo0.isInf || hi0.isInf
  let clamp := fun (v : Float) => max (-maxAxisMagnitude) (min maxAxisMagnitude v)
  let (lo1, hi1) := if bad then (0, 1) else (clamp (min lo0 hi0), clamp (max lo0 hi0))
  let (lo, hi) :=
    if lo1 < hi1 then (lo1, hi1)
    else let d := if lo1 == 0 then 1 else lo1.abs / 2
      (lo1 - d, hi1 + d)
  let step0 := niceStep lo hi target
  let step := if step0 > 0 && step0.isFinite then step0 else 1
  -- A relative slack of 1e-9 keeps a bound that is a multiple up to rounding a multiple.
  let (a, b) := if snap then (floorInt (lo / step + 1e-9), ceilInt (hi / step - 1e-9))
    else (ceilInt (lo / step - 1e-9), floorInt (hi / step + 1e-9))
  let values := if b - a ≥ maxTickCount then #[] else
    ((tickMultipliers a b).map fun k => Float.ofInt k * step).toArray
  let (slo, shi) := if snap then (Float.ofInt a * step, Float.ofInt b * step) else (lo, hi)
  { step, lo := slo, hi := shi, values, decimals := (-(stepExponent step)).toNat }

/-- `x` with exactly `decimals` decimals, rounded half away from zero. The minus sign is U+2212, and
no `−0` is written. -/
def fmtFixed (x : Float) (decimals : Nat) : String :=
  if x.isNaN then "NaN" else if x.isInf then (if x > 0 then "∞" else "−∞")
  else
    let p := 10 ^ decimals
    let n : Nat := (x.abs * p.toFloat).round.toUInt64.toNat
    let whole := toString (n / p)
    let fd := Nat.toDigits 10 (n % p)
    let frac := String.ofList (List.replicate (decimals - fd.length) '0' ++ fd)
    let body := if decimals == 0 then whole else whole ++ "." ++ frac
    if x < 0 && n != 0 then "−" ++ body else body

/-- The label of a tick value. -/
def tickLabel (t : Ticks) (v : Float) : String := fmtFixed v t.decimals

end PILean.Plot
