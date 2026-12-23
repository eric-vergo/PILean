/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Smil
import PILean.Scene.Semantics

/-!
# Tracks: quantities of a scene as key frames

A quantity that changes with the time of a scene (an angle, a translation, the coordinates of an
outline, an opacity) is written to an animated SVG file as key frames, between which the browser
interpolates. This module finds the key frames.

**The fit.** Between two neighbors of the grid of a quantity (the starts, the ends and the knots of
the rates of the clips that can change it) the quantity is smooth. `fit` compares it there, at
interior times, with the interpolation between its two ends: held, linear, eased by the part of each
rate that runs, and with the cubic easing that fits best. The first form that is within the
tolerance at every tested time is taken;
if there is none, the span is cut in two and each half is fitted. So a slide, a turn, a fade, or a
linear map under a rate of cubic pieces takes one pair of key frames, exactly as the browser
interpolates it, and a quantity that no such form gives (a place on a curve, a function of
time) is sampled as finely as the tolerance asks.

**The easing of a rate.** The part of a polynomial piece between two fractions of its time is
written as the cubic Bézier timing function that has the values and the slopes of the piece at the
two ends (`partEasing?`). For a piece of the degree 3 or less it is the piece itself. A part whose
control values are outside `[0, 1]`, which SMIL does not allow, has none, and the span is cut.

**The writing.** `keyFrames` makes key frames of the spans of a quantity, which tile the cycle of
the file: two key frames at one time are a jump, a span at which the quantity does not matter holds
a neighbor's value, and key frames that say the same as their neighbors are left out.
`KeyFrames.animate` is the animation element.

## Main definitions

* `Vec`, `Vec.near`, `Vec.lerp`: lists of numbers.
* `Span`, `partEasing?`, `rateEasings`, `fitForm?`,
  `fittedEasing?`, `innerTimes`, `lookTimes`, `fit`,
  `fitFrames`.
* `joinEnds`, `settle`, `KeyFrames`, `keyFrames`, `KeyFrames.animate`, `jumpLead`.
-/

namespace PILean.Scene

open Anim Svg

/-! ### Lists of numbers -/

/-- The numbers of a quantity at a time. -/
abbrev Vec := Array Float

/-- True if the lists have one length and their entries differ by at most `tol`. -/
def Vec.near (tol : Float) (a b : Vec) : Bool :=
  a.size == b.size && (List.range a.size).all fun i => ((a.getD i 0) - (b.getD i 0)).abs ≤ tol

/-- The numbers at the fraction `f` of the way from `a` to `b`. -/
def Vec.lerp (a b : Vec) (f : Float) : Vec := (a.zip b).map fun (x, y) => x + (y - x) * f

/-- A span of time in which a quantity goes from `x0` to `x1`, eased. -/
structure Span where
  /-- The start, in seconds. -/
  t0 : Rat
  /-- The end. -/
  t1 : Rat
  /-- The value at the start; `none` when the quantity does not matter in the span. -/
  x0 : Option Vec
  /-- The value at the end. -/
  x1 : Option Vec
  /-- The easing. -/
  ease : Easing := .linear
  /-- True if the easing is made for the quantity (`fittedEasing?`) and is not that of a rate. -/
  fitted : Bool := false
  deriving Inhabited

/-! ### The easings of a rate -/

/-- The value and the slope of a polynomial piece (`Rate.bernstein`) at `s`, in floating point. -/
def polyAt (ys : List Rat) (s : Float) : Float × Float :=
  let step := fun (l : List Float) => (l.zip l.tail).map fun (a, b) => a + (b - a) * s
  let cs : List Float := 0 :: ys.map Exact.toFloat ++ [1]
  let n := cs.length - 1
  -- de Casteljau's algorithm down to two points: their difference gives the slope
  match (List.range (n - 1)).foldl (fun l _ => step l) cs with
  | [a, b] => (a + (b - a) * s, n.toFloat * (b - a))
  | _ => (s, 1)

/-- The easing of the part of the piece between the fractions `a` and `b` of its time: the timing
function whose progress through the part is the progress of the piece. It is exact for a polynomial
of the degree 3 or less and for the whole of a spline piece; for a polynomial of a higher degree
it has the values and the slopes of the piece at both ends. `none` when the piece does not
progress over the part, or when SMIL cannot write the easing (a control value outside `[0, 1]`). -/
def partEasing? (p : Rate.Piece) (a b : Float) : Option Easing :=
  let inside := fun (x : Float) => -1e-9 ≤ x && x ≤ 1 + 1e-9
  match p with
  | .poly ys =>
    let (y0, d0) := polyAt ys a
    let (y1, d1) := polyAt ys b
    let rise := y1 - y0
    if !(rise.abs > 1e-9) then none
    else
      let c1 := d0 * (b - a) / (3 * rise)
      let c2 := 1 - d1 * (b - a) / (3 * rise)
      if inside c1 && inside c2 then
        some (.spline (1 / 3) (Easing.clamp01 c1) (2 / 3) (Easing.clamp01 c2))
      else none
  | .spline x₁ y₁ x₂ y₂ =>
    if !(0 ≤ y₁ && y₁ ≤ 1 && 0 ≤ y₂ && y₂ ≤ 1) then none
    else
      let e := Easing.spline (Exact.toFloat x₁) (Exact.toFloat y₁) (Exact.toFloat x₂)
        (Exact.toFloat y₂)
      if a ≤ 0 && b ≥ 1 then some e else e.part a b

/-- The easing with the six decimals that a file has (`Smil.splineText`): what a fit compares is
what a browser plays. -/
def asWritten : Easing → Easing
  | .linear => .linear
  | .spline x₁ y₁ x₂ y₂ =>
    let r := fun (x : Float) => (x * 1000000).round / 1000000
    .spline (r x₁) (r y₁) (r x₂) (r y₂)

/-- The easing of the part of the rate between the fractions `a` and `b` of the time of its clip,
when both are in one piece of the rate. -/
def rateEasing? (r : Rate) (a b : Rat) : Option Easing :=
  (go 0 r.knots).map asWritten
where
  /-- The easing from the knots after the time `t₀`. -/
  go (t₀ : Rat) : List Rate.Knot → Option Easing
    | [] => none
    | k :: ks =>
      if t₀ ≤ a && b ≤ k.time && t₀ < k.time then
        partEasing? k.piece (Exact.toFloat ((a - t₀) / (k.time - t₀)))
          (Exact.toFloat ((b - t₀) / (k.time - t₀)))
      else go k.time ks

/-- A clip as its rate runs: its start, its duration and its rate. -/
structure Run where
  /-- The start, in seconds. -/
  start : Rat
  /-- The duration. -/
  dur : Rat
  /-- The rate. -/
  rate : Rate

/-- The rate with which a cue changes what it changes; `none` for a cue that has no rate. -/
def Cue.run? {K : Type} (c : Cue K) : Option Run :=
  match c.clip with
  | .act _ _ d r | .set _ _ d r | .camera _ _ d r => some ⟨c.start, max d 0, r⟩
  | _ => none

/-- The easings of the rates that run during the whole of the span from `u` to `v`, each once. -/
def rateEasings (runs : List Run) (u v : Rat) : List Easing :=
  runs.foldl (init := []) fun (acc : List Easing) (r : Run) =>
    if r.dur ≤ (0 : Rat) || u < r.start || r.start + r.dur < v then acc
    else match rateEasing? r.rate ((u - r.start) / r.dur) ((v - r.start) / r.dur) with
      | some e =>
        if acc.any fun x => Smil.splineText x == Smil.splineText e then acc else acc ++ [e]
      | none => acc

/-! ### The fit -/

/-- The easing with which the interpolation from `x0` to `x1` is within `tol` of the quantity at
each tested fraction of a span; `none` when there is none among the linear one and `es`. -/
def fitForm? (tol : Float) (es : List Easing) (x0 x1 : Vec) (tests : List (Float × Vec)) :
    Option Easing :=
  (Easing.linear :: es).find? fun e =>
    tests.all fun (f, x) => Vec.near tol (Vec.lerp x0 x1 (e.eval f)) x

/-- The cubic easing with which the interpolation from `x0` to `x1` is nearest to the quantity at
the tested fractions of a span, by least squares in the coordinate that changes most; `none` when
nothing changes or SMIL cannot write the easing. Whether it is near enough is for `fitSpan?` to
say. -/
def fittedEasing? (x0 x1 : Vec) (tests : List (Float × Vec)) : Option Easing := do
  let d := (x0.zip x1).map fun (a, b) => b - a
  let i := (List.range d.size).foldl (init := 0) fun i j =>
    if (d.getD i 0).abs < (d.getD j 0).abs then j else i
  let rise := d.getD i 0
  if rise.abs < 1e-9 || tests.length < 3 then none
  -- the progress is `c₁ * p + c₂ * q + f ^ 3`, linear in the two control values
  let zero : Float × Float × Float × Float × Float := (0, 0, 0, 0, 0)
  let sums := tests.foldl (init := zero)
    fun (pp, pq, qq, py, qy) (f, x) =>
      let p := 3 * f * (1 - f) * (1 - f)
      let q := 3 * f * f * (1 - f)
      let y := (x.getD i 0 - x0.getD i 0) / rise - f * f * f
      (pp + p * p, pq + p * q, qq + q * q, py + p * y, qy + q * y)
  let (pp, pq, qq, py, qy) := sums
  let det := pp * qq - pq * pq
  if !(det.abs > 1e-12) then none
  let c₁ := (py * qq - qy * pq) / det
  let c₂ := (qy * pp - py * pq) / det
  let inside := fun (c : Float) => -1e-6 ≤ c && c ≤ 1 + 1e-6
  if inside c₁ && inside c₂ then
    some (asWritten (.spline (1 / 3) (Easing.clamp01 c₁) (2 / 3) (Easing.clamp01 c₂)))
  else none

/-- The span from `u` to `v` with the first form that is within `tol` of the quantity at each tested
fraction: linear, one of the easings `es` of the rates, or the cubic easing that fits best. -/
def fitSpan? (tol : Float) (es : List Easing) (u v : Rat) (a b : Vec)
    (tests : List (Float × Vec)) : Option Span :=
  match fitForm? tol es a b tests with
  | some e => some ⟨u, v, some a, some b, e, false⟩
  | none => do
    let e ← fittedEasing? a b tests
    -- the straight line is not tried again
    let near := tests.all fun (f, x) => Vec.near tol (Vec.lerp a b (e.eval f)) x
    if near then some ⟨u, v, some a, some b, e, true⟩ else none

/-- The shortest span that `fit` cuts, in seconds. A quantity that jumps at a time that no clip
gives is off for at most this time. -/
def minSpan : Rat := 1 / 8192

/-- Seven times that divide the span from `u` to `v` equally. -/
def innerTimes (u v : Rat) : Array Rat :=
  (Array.range 7).map fun (i : Nat) => u + (v - u) * (((i : Rat) + 1) / 8)

/-- The times between `u` and `v` at which the writer looks at a quantity, in increasing order: at
least three, and no two neighbors farther apart than `gap`; nor is the first one from `u`, or the
last one from `v`. The steps between them have no common measure that a steady change could share: a
quantity with a period does not look as if it were at rest, whatever the period is. -/
def lookTimes (gap u v : Rat) : Array Rat :=
  let n : Nat := max 4 ((v - u) * 3 / (2 * gap)).ceil.toNat
  -- each time is off its place in the row of equal steps by up to a quarter of a step
  (Array.range (n - 1)).map fun i =>
    let off : Rat := ((((i + 1) * 633 % 1024 : Nat) : Rat) - 512) / 2048
    u + (v - u) * (((i : Rat) + 1 + off) / (n : Rat))

section Fit

variable {m : Type → Type} [Monad m]

/-- The spans of the quantity `get` from `u` to `v`: one when a form is within the tolerance
(`fitForm?`), else those of the two halves, at most `depth` cuts deep. The forms are compared with
the quantity at the times `looks` of the span and, when they are few, at `innerTimes`. `get` gives
`none` where the quantity does not matter. `left` and `right` are the times that stand
for the two ends: a moment inside the span, so that a jump at an end belongs to the neighbor. -/
def fit (get : Rat → m (Option Vec)) (tol : Float) (runs : List Run) :
    (depth : Nat) → (u v left right : Rat) → (looks : Array Rat) → m (Array Span)
  | depth, u, v, left, right, looks => do
    let x0 ← get left
    let x1 ← get right
    let mut tests : List (Float × Vec) := []
    let mut missing := false
    for t in if looks.size < 7 then innerTimes u v ++ looks else looks do
      match ← get t with
      | some x => tests := (Exact.toFloat ((t - u) / (v - u)), x) :: tests
      | none => missing := true
    if x0.isNone && x1.isNone && tests.isEmpty then return #[⟨u, v, none, none, .linear, false⟩]
    -- an end at which the quantity does not matter takes the value that fits best: the other end
    let a := (x0.or x1).getD ((tests.head?.map (·.2)).getD #[])
    let b := (x1.or x0).getD a
    let form : Option Span :=
      if (tests.all fun (_, x) => Vec.near (tol / 2) a x) && Vec.near (tol / 2) a b then
        some ⟨u, v, some a, some a, .linear, false⟩
      else if x0.isSome && x1.isSome && !missing then
        fitSpan? tol (rateEasings runs u v) u v a b tests
      else none
    -- in the shortest spans: at a corner of the quantity the straight line, at a jump the first
    -- value
    let off := fun (form : Float → Vec) => tests.foldl (init := (0 : Float)) fun m (f, x) =>
      ((form f).zip x).foldl (fun m (p, q) => max m (p - q).abs) m
    let least : Span :=
      if off (Vec.lerp a b) < 3 / 4 * off fun _ => a then ⟨u, v, some a, some b, .linear, false⟩
      else ⟨u, v, some a, some a, .linear, false⟩
    match form, depth with
    | some s, _ => return #[s]
    | none, 0 => return #[least]
    | none, depth + 1 =>
      if v - u ≤ minSpan then return #[least]
      let mid := (u + v) / 2
      return (← fit get tol runs depth u mid left mid (looks.filter (· < mid))) ++
        (← fit get tol runs depth mid v mid right (looks.filter (mid < ·)))

/-- The spans of a quantity between the frames from `lo` to `hi` of `frames`, each a time and the
value there: the drawing is taken at these times alone, and a span is cut only at one of them. One
span when a form is within the tolerance at every frame between (`fitForm?`), else those of the two
halves. Between two neighbors the straight line when `get` is on it halfway, else the first value,
held. The last value may be missing: the quantity then matters only up to that frame. -/
def fitFrames (get : Rat → m (Option Vec)) (tol : Float) (runs : List Run)
    (frames : Array (Rat × Option Vec)) : (depth : Nat) → (lo hi : Nat) → m (Array Span)
  | 0, _, _ => return #[]
  | depth + 1, lo, hi => do
    let (u, x0) := frames.getD lo default
    let (v, x1) := frames.getD hi default
    let inner := (frames.extract (lo + 1) hi).toList
    let a := x0.or x1
    let near := fun (x : Option Vec) => match a, x with
      | some a, some x => Vec.near (tol / 2) a x
      | _, none => true
      | none, _ => false
    if near x1 && inner.all (near ·.2) then return #[⟨u, v, a, a, .linear, false⟩]
    if hi ≤ lo + 1 then
      if let (some a, some b) := (x0, x1) then
        if let some x ← get ((u + v) / 2) then
          if !Vec.near tol a x && Vec.near tol (Vec.lerp a b 0.5) x then
            return #[⟨u, v, some a, some b, .linear, false⟩]
      return #[⟨u, v, a, a, .linear, false⟩]
    if let (some a, some b) := (x0, x1) then
      let tests := inner.filterMap fun (t, x) =>
        x.map fun x => (Exact.toFloat ((t - u) / (v - u)), x)
      if tests.length == inner.length then
        if let some s := fitSpan? tol (rateEasings runs u v) u v a b tests then return #[s]
    let mid := (lo + hi) / 2
    return (← fitFrames get tol runs frames depth lo mid) ++
      (← fitFrames get tol runs frames depth mid hi)

end Fit

/-! ### Key frames -/

/-- The spans with each start that is `near` to the end before it made equal to it: what goes on is
not written as a jump. -/
def joinEnds (near : Vec → Vec → Bool) (spans : Array Span) : Array Span := Id.run do
  let mut last : Option Vec := none
  let mut out : Array Span := #[]
  for s in spans do
    let s := match last, s.x0 with
      -- a span that holds its value holds the joined one
      | some y, some x => if near y x then
          { s with x0 := some y, x1 := if s.x1 == s.x0 then some y else s.x1 } else s
      | _, _ => s
    out := out.push s
    last := s.x1.or last
  return out

/-- The spans with each start that is within `tol` of the end before it made equal to it, and the
small changes inside a span left out, so that rounding does not write a change where there is none;
and one value for the whole when no value is farther than that from the first. A span at which the
quantity does not matter stays as it is. -/
def settle (tol : Float) (spans : Array Span) : Array Span := Id.run do
  let some first := spans.findSome? (·.x0) | return spans
  let near := fun (x : Option Vec) => match x with
    | some x => Vec.near tol first x
    | none => true
  if spans.all fun s => near s.x0 && near s.x1 then
    return spans.map fun s =>
      { s with x0 := s.x0.map fun _ => first, x1 := s.x1.map fun _ => first, ease := .linear }
  return (joinEnds (Vec.near tol) spans).map fun s => match s.x0, s.x1 with
    | some a, some b => if Vec.near (tol / 4) a b then { s with x1 := some a } else s
    | _, _ => s

/-- The key frames of a quantity, as text: each time in seconds, its value, and the easing from the
key frame before. -/
structure KeyFrames where
  /-- The key frames. -/
  keys : Array (Rat × String × Easing) := #[]
  deriving Inhabited

/-- The value of a quantity that does not change; `none` when it changes. -/
def KeyFrames.const? (k : KeyFrames) : Option String :=
  k.keys[0]?.bind fun (_, v, _) => if k.keys.all (·.2.1 == v) then some v else none

/-- The first value. -/
def KeyFrames.first (k : KeyFrames) : String := (k.keys[0]?.map (·.2.1)).getD ""

/-- How long before its time a jump is written, in seconds, in a cycle of `cycle` seconds. The clock
of a browser can stand a little beside the time to which it is set: Firefox rounds a time to whole
milliseconds, Chromium cuts it to whole microseconds and keeps a key time with 24 bits. So a jump at
a pause point is over when the clock is set to that point. -/
def jumpLead (cycle : Rat) : Rat := 6 / 10000 + cycle / 8000000

/-- The part of the span up to the time `t` in it. -/
def Span.before (s : Span) (t : Rat) : Span :=
  let f := Exact.toFloat ((t - s.t0) / (s.t1 - s.t0))
  match s.x0, s.x1 with
  | some a, some b =>
    if a == b then { s with t1 := t }
    else match s.ease.part 0 f with
      | some e => { s with t1 := t, x1 := some (Vec.lerp a b (s.ease.eval f)), ease := asWritten e }
      | none => { s with t1 := t }
  | _, _ => { s with t1 := t }

/-- The key frames of the spans `spans`, which tile the cycle, with the values written by `write`.
A span at which the quantity does not matter holds the value before it (at the start, the value
after it). Two key frames at one time are a jump. A jump is `lead` seconds before its time
(`jumpLead`), and what goes on before and after it is at its own time: the span before is cut there,
and the new value is held until the next span starts. -/
def keyFrames (lead : Rat) (write : Vec → String) (spans : Array Span) : KeyFrames := Id.run do
  let mut ks : Array (Rat × String × Easing) := #[]
  let mut last := spans.findSome? (·.x0)
  -- one more key frame, joined with the ones before it when they all hold one value
  let push := fun (ks : Array (Rat × String × Easing)) (k : Rat × String × Easing) =>
    match ks.back? with
    | none => ks.push k
    | some b =>
      if b.2.1 != k.2.1 then ks.push k
      else if b.1 == k.1 then ks
      else match (if ks.size < 2 then none else ks[ks.size - 2]?) with
        | some a => if a.2.1 == k.2.1 then ks.pop.push k else ks.push k
        | none => ks.push k
  let text := fun (x : Option Vec) => (x.map write).getD ""
  -- the spans with a value at both ends, and one for those that hold one value one after the other
  let mut full : Array Span := #[]
  for s in spans do
    let a := s.x0.or last
    let b := s.x1.or a
    last := b
    if a == b then
      if let some p := full.back? then
        if p.x0 == a && p.x1 == a && p.t0 < p.t1 && s.t0 < s.t1 then
          full := full.pop.push { p with t1 := s.t1 }
          continue
    full := full.push { s with x0 := a, x1 := b }
  -- the time from which the spans are not written yet
  let mut from_ : Rat := 0
  for h : i in [0:full.size] do
    let mut s := full[i]
    -- the span before was cut there: the value after the jump is held
    if from_ < s.t0 then ks := push ks (from_, text s.x0, .linear)
    from_ := s.t1
    if let some n := full[i + 1]? then
      if text n.x0 != text s.x1 && 0 < lead then
        let cut := max (max s.t0 (s.t1 - lead)) 0
        if s.t0 < cut then s := s.before cut
        else s := { s with t1 := cut, x1 := s.x0 }
        from_ := cut
    ks := push ks (s.t0, text s.x0, .linear)
    ks := push ks (s.t1, text s.x1, s.ease)
  return ⟨ks⟩

/-- The animation element `tag` with the attributes `head` and the key frames `k` in a cycle of
`cycle` seconds: in steps when every change is a jump, linear when no span is eased, else with one
spline for each span. With `once` the animation
plays one time and stays at its end, else it repeats. Every animation of a file has the same
duration, begin and repetition. -/
def KeyFrames.animate (k : KeyFrames) (cycle : Rat) (once : Bool) (tag : String)
    (head : Array (String × String)) : Node := Id.run do
  let clock := #[("dur", Smil.durText cycle), ("begin", "0s")] ++
    if once then #[("repeatCount", "1"), ("fill", "freeze")]
    else #[("repeatCount", "indefinite")]
  let pairs := k.keys.zip (k.keys.extract 1 k.keys.size)
  let steps := pairs.all fun ((s, a, _), (t, b, _)) => s == t || a == b
  let list := fun (xs : Array String) => ";".intercalate xs.toList
  -- a ten-millionth of a second or finer, rounded down, so that a jump is over at its time
  let digits := 7 + (Nat.toDigits 10 cycle.floor.toNat).length
  let time := fun (t : Rat) =>
    fmtNum (Exact.toFloat ((t / cycle * 10 ^ digits).floor / 10 ^ digits)) digits
  if steps then
    -- the values with the times from which they hold
    let mut out : Array (Rat × String) := #[]
    for (t, v, _) in k.keys do
      match out.back? with
      | some (t', v') =>
        -- the value at the end is seen only when the animation stays there
        if v' == v || (t == cycle && !once) then continue
        else if t' == t then out := out.pop.push (t, v)
        else out := out.push (t, v)
      | none => out := out.push (t, v)
    -- WebKit does not apply a list of one value
    if let #[(_, v)] := out then out := out.push (cycle / 2, v)
    return el tag (head ++ #[("values", list (out.map (·.2))),
      ("keyTimes", list (out.map fun (t, _) => time t)), ("calcMode", "discrete")] ++ clock)
  let mut keys := k.keys
  -- the last key frame is at the end of the cycle
  if let some (t, v, _) := keys.back? then
    if t < cycle then keys := keys.push (cycle, v, .linear)
  let pairs := keys.zip (keys.extract 1 keys.size)
  let values := ("values", list (keys.map (·.2.1)))
  let times := ("keyTimes", list (keys.map fun (t, _, _) => time t))
  -- a span that holds its value has no easing of its own
  let eases := pairs.map fun ((_, a, _), (_, b, e)) => if a == b then Easing.linear else e
  if eases.all (Smil.splineText · == Smil.splineText .linear) then
    return el tag (head ++ #[values, times, ("calcMode", "linear")] ++ clock)
  return el tag (head ++ #[values, times,
    ("keySplines", list (eases.map Smil.splineText)), ("calcMode", "spline")] ++ clock)

end PILean.Scene
