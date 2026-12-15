/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Plot.Ticks

/-!
# Scales

How data values become positions on an axis, and the ticks each kind of axis shows.

* **Linear** axes take `niceTicks` (multiples of 1, 2 or 5 times a power of ten) and minor ticks
  between them. There are five minor ticks per step for steps 1 and 5, and four for step 2.
* **Logarithmic** axes (base 10) take the powers of ten in the domain as major ticks, and 2–9 times
  them as minor ticks. Inside one decade they use linear steps on the log map.
  When there are many decades, the major ticks are every `k`th power. Values at
  or below zero are not shown on a logarithmic axis. They are dropped from the data, and a domain
  that reaches them is moved to the positive values.
* **Labels**: decimals from the step. Close ticks can use full decimal values even at 10⁶ and above.
  Scientific labels show the power on each tick. The minus sign is U+2212.

## Main definitions

* `ScaleKind`, `Scale`, `Scale.map`, `Scale.ofDomain`.
* `minorValues`, `logTicks`.
* `formatTick`.
-/

namespace PILean.Plot

/-- The kind of an axis's scale. -/
inductive ScaleKind where
  /-- Values map linearly to positions. -/
  | linear
  /-- Base-10 logarithms of values map linearly to positions. -/
  | log
  deriving BEq, Inhabited, Repr

/-- A scale: its kind, its domain (data values at the two ends) and its ticks. -/
structure Scale where
  /-- The kind. -/
  kind : ScaleKind := .linear
  /-- The data value at the start of the axis. -/
  lo : Float := 0
  /-- The data value at its end. -/
  hi : Float := 1
  /-- Major tick values, ascending. -/
  major : Array Float := #[]
  /-- Minor tick values, ascending, not at major ticks. -/
  minor : Array Float := #[]
  /-- The decimals labels of a linear scale need. -/
  decimals : Nat := 0
  deriving Inhabited, Repr

/-- The base-10 logarithm, or `none` for a value that is not positive and finite. -/
def log10? (v : Float) : Option Float :=
  if v > 0 && !v.isInf then some v.log10 else none

/-- The position of `v` on a scale whose ends are at `a` and `b`. It is `none` when the value has no
position: not finite, or not positive on a logarithmic scale. -/
def Scale.map (s : Scale) (a b v : Float) : Option Float :=
  if v.isNaN || v.isInf then none
  else match s.kind with
    | .linear => some (mapLinear s.lo s.hi a b v)
    | .log => do
      let l ← log10? s.lo
      let h ← log10? s.hi
      let x ← log10? v
      -- Subtract before taking logs near a common large offset. The first two terms of
      -- log(1 + z) give relative error below float precision here.
      if (h - l).abs < 1e-9 then
        let relative := fun (u : Float) =>
          let z := (u - s.lo) / s.lo
          if z.abs < 1e-8 then z * (1 - z / 2) else (u.log10 - l) * Float.log 10
        some (mapLinear 0 (relative s.hi) a b (relative v))
      else some (mapLinear l h a b x)

/-- The scale widened so that `[lo, hi]` maps to `[low, span - high]` of an axis `span` pixels long,
instead of to all of it. On a logarithmic scale, this applies to the logarithms. The ticks stay, and
the data gets `low` and `high` pixels of room at the ends. Unchanged if the room does not leave a
positive length. -/
def Scale.padded (s : Scale) (low high span : Float) : Scale :=
  let inner := span - low - high
  if inner ≤ 0 || !(low ≥ 0) || !(high ≥ 0) then s else
  match s.kind with
  | .linear =>
    let k := (s.hi - s.lo) / inner
    { s with lo := s.lo - k * low, hi := s.hi + k * high }
  | .log =>
    match log10? s.lo, log10? s.hi with
    | some l, some h =>
      if (h - l).abs < 1e-9 then s else
      let k := (h - l) / inner
      { s with lo := pow10f (l - k * low), hi := pow10f (h + k * high) }
    | _, _ => s
where
  /-- `10 ^ x` for a real `x`. -/
  pow10f (x : Float) : Float := Float.exp (x * Float.log 10)

/-- Minor ticks between the major ticks of a linear axis (and beyond them up to the domain's ends).
There are five intervals per step for a step of mantissa 1 or 5, and four for 2. -/
def minorValues (t : Ticks) : Array Float := Id.run do
  let m := t.step / pow10 (stepExponent t.step)
  let n : Nat := if (m - 2).abs < 0.01 then 4 else 5
  let sub := t.step / n.toFloat
  if !(sub > 0) then return #[]
  let a := ceilInt (t.lo / sub - 1e-9)
  let b := floorInt (t.hi / sub + 1e-9)
  if b - a > 2000 then return #[]
  let mut out := #[]
  for k in tickMultipliers a b do
    if k % (n : Int) != 0 then out := out.push (Float.ofInt k * sub)
  return out

/-- Near the resolution limit of the data type, neighboring multiples can round to the
same float. Keep the two distinct endpoints and omit the intervening ticks. -/
private def atResolutionLimit (lo hi : Float) (target : Nat) : Bool :=
  hi > lo && (hi - lo) / (max 2 target).toFloat ≤ max (max lo.abs hi.abs * 1e-15) 1e-322

/-- Logarithmic ticks for `[lo, hi]` (both positive). The decades are major ticks, every `k`th so
that there are at most `target + 2` of them. Minor ticks are 2–9 times each decade when the decades
are not thinned. With fewer than two decades, take linear steps in data values and keep the
logarithmic map. -/
def logTicks (lo hi : Float) (target : Nat) : Array Float × Array Float := Id.run do
  let some l := log10? lo | return (#[], #[])
  let some h := log10? hi | return (#[], #[])
  let a := ceilInt (l - 1e-9)
  let b := floorInt (h + 1e-9)
  if hi ≤ lo then return (#[], #[])
  if b ≤ a then
    let t := niceTicks lo hi (max 3 target) false
    if hi > maxAxisMagnitude || t.values.size < 2 || atResolutionLimit lo hi target then
      return (#[lo, hi], #[])
    return (t.values, minorValues t)
  let decades := (b - a + 1).toNat
  let k := max 1 ((decades + target + 1) / (target + 2))
  let major := (tickMultipliers a b).filter (fun e => (e - a) % (k : Int) == 0) |>.toArray
    |>.map pow10
  let mut minor := #[]
  if k == 1 then
    for e in tickMultipliers (floorInt (l - 1e-9)) (ceilInt (h + 1e-9)) do
      for m in [2:10] do
        let v := m.toFloat * pow10 e
        if v ≥ lo * (1 - 1e-9) && v ≤ hi * (1 + 1e-9) then minor := minor.push v
  return (major, minor)

/-- A scale for a data extent `[lo, hi]` (or a fixed domain). A linear scale has ticks by
`niceTicks`, widened to whole steps unless the domain is fixed. A logarithmic scale has ticks by
`logTicks`, with the domain widened to whole decades unless fixed. -/
def Scale.ofDomain (kind : ScaleKind) (lo hi : Float) (target : Nat) (fixed : Bool) : Scale :=
  match kind with
  | .linear =>
    if atResolutionLimit lo hi target && max lo.abs hi.abs ≤ maxAxisMagnitude then
      { kind, lo, hi, major := #[lo, hi], decimals := 16 }
    else
      let t := niceTicks lo hi target (snap := !fixed)
      { kind, lo := t.lo, hi := t.hi, major := t.values, minor := minorValues t,
        decimals := t.decimals }
  | .log =>
    let lo := if lo > 0 && !lo.isInf then lo else if hi > 0 && !hi.isInf then hi / 10 else 1
    let hi := if hi > lo && !hi.isInf then hi else lo * 10
    let (lo, hi) := if fixed then (lo, hi)
      else
        let l := pow10 (floorInt (lo.log10 + 1e-9))
        let h := pow10 (ceilInt (hi.log10 - 1e-9))
        -- The tolerance must never discard data just across a power of ten.
        let left := if l > lo then l / 10 else l
        let right := if h < hi then h * 10 else h
        (if left > 0 then left else lo, if right.isFinite then right else hi)
    let hi := if hi ≤ lo then lo * 10 else hi
    let (major, minor) := logTicks lo hi target
    { kind, lo, hi, major, minor }

/-- The digits of an integer as superscript characters (`⁻` for the sign), for exponents. -/
def superscript (e : Int) : String :=
  let digit : Char → Char := fun c => match c with
    | '0' => '⁰' | '1' => '¹' | '2' => '²' | '3' => '³' | '4' => '⁴' | '5' => '⁵'
    | '6' => '⁶' | '7' => '⁷' | '8' => '⁸' | _ => '⁹'
  (if e < 0 then "⁻" else "") ++ (toString e.natAbs).map digit

/-- A mantissa with at most `d` decimals and no trailing zeros. -/
def trimmed (m : Float) (d : Nat) : String :=
  let ms := fmtFixed m d
  if ms.contains '.' then
    let t := (ms.toList.reverse.dropWhile (· == '0')).reverse
    String.ofList (if t.getLast? == some '.' then t.dropLast else t)
  else ms

/-- Round the magnitude in units of `10^e`, without an intermediate float division. -/
private def magnitudeUnits (v : Float) (e : Int) : Nat :=
  let (f, k) := v.abs.frExp
  let shift := k - 53
  let num := (f.scaleB 53).toUInt64.toNat * 2 ^ shift.toNat * 10 ^ (-e).toNat
  let den := 2 ^ (-shift).toNat * 10 ^ e.toNat
  (num + den / 2) / den

/-- Write the signed mantissa of `v × 10⁻ᵉ` to at most `d` places. For closely spaced
ticks use the binary significand directly to avoid a second rounding from division. -/
private def powerLabel (v : Float) (e : Int) (d : Nat) : String := Id.run do
  if v == 0 then return "0"
  if e < -324 || e > 308 then return fmtFixed v d
  let sign := if v < 0 then "−" else ""
  let ms := if d ≤ 12 && e ≥ -308 then trimmed (v.abs / pow10 e) d else
    let n := magnitudeUnits v (e - d)
    let p := 10 ^ d
    let digits := Nat.toDigits 10 (n % p)
    let frac := List.replicate (d - digits.length) '0' ++ digits
    let tail := (frac.reverse.dropWhile (· == '0')).reverse
    toString (n / p) ++ if tail.isEmpty then "" else "." ++ String.ofList tail
  if ms == "0" then return "0"
  return sign ++ (if ms == "1" then "" else ms ++ "×") ++ "10" ++ superscript e

/-- The text of `v` as a multiple of `10^e`, with at most two decimals in the mantissa. -/
def timesPow10 (v : Float) (e : Int) : String := powerLabel v e 2

/-- The text of a value `v` as `m×10ᵉ` with `e` its own exponent (see `timesPow10`). -/
def eNotation (v : Float) : String :=
  if v == 0 then "0" else timesPow10 v (floorInt (v.abs.log10 + 1e-9))

/-- True if a linear scale's labels need powers of ten: a major tick of magnitude 10⁶ or more,
or a non-zero one below 10⁻⁴. -/
def Scale.needsPowers (s : Scale) : Bool :=
  s.major.any fun v => v != 0 && (v.abs ≥ 1e6 || v.abs < 1e-4)

/-- The step exponent of a set of evenly spaced data values. At the precision limit of
a float, use enough digits to distinguish adjacent representable values. -/
private def labelStep (s : Scale) (e : Int) : Int :=
  match s.major[0]?, s.major[1]? with
  | some a, some b =>
    let k := stepExponent (b - a)
    if e - k ≥ 14 then e - 16 else k
  | _, _ => -(s.decimals : Int)

/-- The decimal place at which the labels are rounded. -/
private def lastPlace (s : Scale) (big : Float) (e : Int) : Int :=
  if big > maxAxisMagnitude then e - 16 else labelStep s e

/-- A tick relative to the first tick on a narrow, one-sign axis with steps in data values.
Subtract the rounded magnitudes in integer units so the offset and label add to the displayed
full value even when the ticks are adjacent floats. -/
def formatDifference (s : Scale) (v : Float) : String :=
  let a := s.major[0]?.getD v
  let big := max a.abs (s.major.back?.getD a).abs
  let k := lastPlace s big (stepExponent big)
  let u := magnitudeUnits a k
  let w := magnitudeUnits v k
  let n := max u w - min u w
  if n == 0 then "0"
  else if k ≥ -3 && k < 6 then fmtFixed (n.toFloat * pow10 k) (-k).toNat
  else (if n == 1 then "" else toString n ++ "×") ++ "10" ++ superscript k

/-- Format one tick. Decades use superscripts outside the plain range. Equally spaced values
use enough places for the step. Prefer full values for close ticks at moderate magnitudes.
Otherwise write each mantissa with its power, so that every label carries its scale. -/
def formatTick (s : Scale) (v : Float) : String := Id.run do
  if s.kind == .log && s.major.all (fun x => pow10 (stepExponent x) == x) then
    let e := stepExponent v
    if s.major.all (fun x => x ≥ 1e-3 && x ≤ 1e4) then return fmtFixed v (-e).toNat
    return "10" ++ superscript e
  if s.kind == .linear && !s.needsPowers && s.decimals ≤ 9 then
    return fmtFixed v s.decimals
  let big := s.major.foldl (fun m x => max m x.abs) 0
  let e := if big > 0 then stepExponent big else 0
  let k := lastPlace s big e
  let d := (e - k).toNat
  if e ≥ -4 && e ≤ 11 && (e < 6 || d > 2) && d ≤ 12 then return fmtFixed v (-k).toNat
  return powerLabel v e (max 2 d)

end PILean.Plot
