/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact

/-!
# Timelines of key-frame motions

The timing of a looping motion through key frames, with no drawing. A timeline tells when each
key frame is held and when each step between two key frames runs. It also tells how the
progress of a step is eased, and how the loop closes.

A timeline of `n + 1` key frames, from `n` steps, is this sequence of segments:

* a rest on key `0` (`Pacing.firstHold`)
* for each step `i < n`, a move from key `i` to key `i + 1` (the duration of the step). Then a
  rest on key `i + 1` (`Pacing.hold`, or `Pacing.lastHold` after the last step).
* the seam (`Seam`), which closes the sequence.

A key with a rest of its own (`Pacing.holds`) rests that long instead (`Pacing.restOf`). This
applies to the first and the last key too.

The seam has two forms:

* Under `Seam.cut`, nothing is added. The picture jumps from the last key back to key `0` when
  the cycle repeats.
* Under `Seam.crossfade d`, the cycle starts with a fade in (`SegKind.seamIn`, `d / 2`) and ends
  with a fade out (`SegKind.seamOut`, `d / 2`). Thus the jump from the last key back to key `0`
  occurs where the cycle repeats, while nothing is visible.

Durations are exact rational numbers of seconds (`Rat`). Thus these values are exact: the start
of each segment, the length of the cycle, and the segment boundaries as fractions of the cycle
(`Timeline.keyTimes`). The statements about them (`PILean/Anim/TimelineProofs.lean`) are
theorems about rationals.
A segment can be divided into parts (`Timeline.divide`), which tile the cycle as the segments
did. A part of an eased segment is eased by the part of its curve (`Easing.part`). Thus the parts
follow the eased progress of the segment exactly.
A negative duration counts as zero. Floating point starts with the eased progress through a
segment (`Easing.eval`, `Timeline.locate`).

## Main definitions

* `Easing`, `Easing.eval`, `Easing.part`: the cubic Bézier timing functions of the `keySplines`
  of SMIL and of CSS, and their parts.
* `Pacing`, `Pacing.restOf`, `Step`, `Seam`: the durations of a motion and how its loop closes.
* `Segment`, `Timeline`, `Timeline.build`: the segments of a cycle, their kinds
  (`Timeline.kinds`), and their durations and easings (`Timeline.spec`).
* `Timeline.segmentAt`, `Timeline.locate`: the segment at a time and the eased progress through
  it.
* `Timeline.restTime`, `Timeline.stillPart?`, `Timeline.keyTimes`.
* `Segment.partsFrom`, `Segment.divide`, `Timeline.divide`: the division of segments into parts.

## References

* Synchronized Multimedia Integration Language (SMIL 3.0), W3C Recommendation 1 December 2008,
  section 5.4 ("Animation function calculation", `calcMode="spline"`, `keySplines`).
* CSS Easing Functions Level 1, section 3.3 ("Cubic Bézier easing functions").
-/

namespace PILean.Anim

/-! ### Easing -/

/-- How progress through a segment is eased. It is the identity, or a cubic Bézier curve from
`(0, 0)` to `(1, 1)` with the control points `(x₁, y₁)` and `(x₂, y₂)`. This is as in the
`keySplines` of SMIL and the `cubic-bezier` of CSS. Control values outside `[0, 1]` are clamped
into it, as the SMIL specification says. Thus the eased progress never overshoots. -/
inductive Easing where
  /-- The identity: progress is not eased. -/
  | linear
  /-- The cubic Bézier curve with control points `(x₁, y₁)` and `(x₂, y₂)`. -/
  | spline (x₁ y₁ x₂ y₂ : Float)
  deriving Inhabited, Repr, BEq

namespace Easing

/-- The ease in and out of CSS's `ease-in-out`, `cubic-bezier(0.42, 0, 0.58, 1)`. -/
def standard : Easing := .spline 0.42 0 0.58 1

/-- `x` clamped into `[0, 1]` (`0` for a value that is not a number). -/
def clamp01 (x : Float) : Float := if x.isNaN || x ≤ 0 then 0 else if x ≥ 1 then 1 else x

/-- The control values `x₁ y₁ x₂ y₂`, clamped into `[0, 1]`. The identity is the curve
`0 0 1 1`. -/
def controls : Easing → Float × Float × Float × Float
  | .linear => (0, 0, 1, 1)
  | .spline x₁ y₁ x₂ y₂ => (clamp01 x₁, clamp01 y₁, clamp01 x₂, clamp01 y₂)

/-- One coordinate of the cubic Bézier curve from `0` to `1` with the control values `a` and `b`,
at the parameter `s`: `3 (1 - s)² s a + 3 (1 - s) s² b + s³`. -/
def bezier (a b s : Float) : Float :=
  let r := 1 - s
  3 * r * r * s * a + 3 * r * s * s * b + s * s * s

/-- The parameter `s ∈ [0, 1]` at which the first coordinate of the curve is `x`. It is found by
64 halvings of `[0, 1]`. The first coordinate does not decrease with `s`, because its two control
values are in `[0, 1]`. -/
def solve (e : Easing) (x : Float) : Float := Id.run do
  let (x₁, _, x₂, _) := e.controls
  let mut lo : Float := 0
  let mut hi : Float := 1
  for _ in [0:64] do
    let mid := (lo + hi) / 2
    if bezier x₁ x₂ mid < x then lo := mid else hi := mid
  return (lo + hi) / 2

/-- The eased progress at the progress `x`. It is `0` up to `x = 0`, and `1` from `x = 1`.
Between these, it is the second coordinate of the curve where its first coordinate is `x`. The
parameter is found with an error of at most `2⁻⁶⁴`. Thus the first coordinate there is at most
`1e-15` from `x`. Where the curve is steep, the second coordinate is only as precise as that. -/
def eval (e : Easing) (x : Float) : Float :=
  if x.isNaN || x ≤ 0 then 0
  else if x ≥ 1 then 1
  else match e with
    | .linear => x
    | .spline .. =>
      let (_, y₁, _, y₂) := e.controls
      bezier y₁ y₂ (e.solve x)

/-- The blossom at `(u, v, w)` of one coordinate of the cubic Bézier curve with the control
values `c₀ c₁ c₂ c₃`. It is de Casteljau's construction with the parameter `u`, then `v`, then
`w`. At `(u, u, v)` and `(u, v, v)`, it gives the inner control values of the part of the curve
from `u` to `v`. -/
def blossom (c₀ c₁ c₂ c₃ u v w : Float) : Float :=
  let lerp := fun (a b t : Float) => a + (b - a) * t
  let a₀ := lerp c₀ c₁ u
  let a₁ := lerp c₁ c₂ u
  let a₂ := lerp c₂ c₃ u
  lerp (lerp a₀ a₁ v) (lerp a₁ a₂ v) w

/-- The easing of the part of a segment from the fraction `a` to the fraction `b` of its time,
as an easing of its own. Here `0 ≤ a < b ≤ 1`. Progress through the part, eased with it, is the
eased progress through the whole segment between its values at `a` and at `b`.

For a cubic Bézier curve, it is the part of the curve between the parameters where its first
coordinate is `a` and `b` (`solve`). De Casteljau's construction (`blossom`) finds its control
points, which are then scaled into the unit square. The result is `none` in two cases:

* A scaled control value is outside `[0, 1]` by more than `1e-9`. SMIL clamps such a value, and
  this gives another curve.
* The curve does not progress over the part.

The parts of the identity are the identity. -/
def part (e : Easing) (a b : Float) : Option Easing :=
  match e with
  | .linear => some .linear
  | .spline .. =>
    let (x₁, y₁, x₂, y₂) := e.controls
    let u := if a ≤ 0 then 0 else e.solve a
    let v := if b ≥ 1 then 1 else e.solve b
    let ctl := fun (c₁ c₂ : Float) =>
      (blossom 0 c₁ c₂ 1 u u u, blossom 0 c₁ c₂ 1 u u v, blossom 0 c₁ c₂ 1 u v v,
        blossom 0 c₁ c₂ 1 v v v)
    let (X₀, X₁, X₂, X₃) := ctl x₁ x₂
    let (Y₀, Y₁, Y₂, Y₃) := ctl y₁ y₂
    let dx := X₃ - X₀
    let dy := Y₃ - Y₀
    if !(dx > 0) || !(dy > 0) then none
    else
      let cs := #[(X₁ - X₀) / dx, (Y₁ - Y₀) / dy, (X₂ - X₀) / dx, (Y₂ - Y₀) / dy]
      if cs.all fun c => -1e-9 ≤ c && c ≤ 1 + 1e-9 then
        some (.spline (clamp01 (cs.getD 0 0)) (clamp01 (cs.getD 1 0)) (clamp01 (cs.getD 2 1))
          (clamp01 (cs.getD 3 1)))
      else none

end Easing

/-! ### Pacing and steps -/

/-- How the loop of a motion closes. -/
inductive Seam where
  /-- The picture fades out at the end of the cycle and in at its start, `d` seconds in all (half
  each). The jump back to the first key occurs while nothing is visible. -/
  | crossfade (d : Rat)
  /-- The picture jumps from the last key back to the first when the cycle repeats. -/
  | cut
  deriving Inhabited, Repr, DecidableEq

/-- What a step between two key frames does. This is for the caller: the timing depends only on
the duration and the easing of the step. -/
inductive StepKind where
  /-- Something moves. -/
  | move
  /-- Nothing moves (an operation that leaves the picture as it is): the step takes its time. -/
  | idle
  deriving Inhabited, Repr, DecidableEq

/-- The durations of a motion, in seconds, its easing and its seam. -/
structure Pacing where
  /-- A turn about a center. -/
  turn : Rat := 1.0
  /-- A slide along a vector. -/
  slide : Rat := 0.8
  /-- An appearance or a disappearance. -/
  fade : Rat := 0.35
  /-- The rest on a key frame between two steps. -/
  hold : Rat := 0.6
  /-- A step in which nothing moves. -/
  idle : Rat := 0.9
  /-- The rest on the first key frame. -/
  firstHold : Rat := 1.2
  /-- The rest on the last key frame. -/
  lastHold : Rat := 1.8
  /-- The rest on key `k` where it is not the one above. Entry `k`, when it is `some d`, is the
  rest on key `k`, also for the first and the last key (`restOf`). It is empty by default. -/
  holds : Array (Option Rat) := #[]
  /-- The easing the steps made from this pacing (`turnStep`, `slideStep`, `fadeStep`) get. -/
  easing : Easing := .standard
  /-- How the loop closes. -/
  seam : Seam := .crossfade 0.4
  deriving Inhabited, Repr

/-- A step between two consecutive key frames: what it does, how long it takes, in seconds, and how
its progress is eased. -/
structure Step where
  /-- What the step does. -/
  kind : StepKind := .move
  /-- How long it takes, in seconds. -/
  dur : Rat
  /-- How its progress is eased. -/
  easing : Easing := .standard
  deriving Inhabited, Repr

namespace Pacing

variable (p : Pacing)

/-- A turn, `turn` seconds long, eased with `easing`. -/
def turnStep : Step := { dur := p.turn, easing := p.easing }

/-- A slide, `slide` seconds long, eased with `easing`. -/
def slideStep : Step := { dur := p.slide, easing := p.easing }

/-- An appearance or a disappearance, `fade` seconds long, eased with `easing`. -/
def fadeStep : Step := { dur := p.fade, easing := p.easing }

/-- A step in which nothing moves, `idle` seconds long, not eased. -/
def idleStep : Step := { kind := .idle, dur := p.idle, easing := .linear }

/-- Half the length of the seam: the length of the fade in and of the fade out (`0` for a cut). -/
def seamHalf : Rat :=
  match p.seam with
  | .crossfade d => d / 2
  | .cut => 0

/-- The rest on key `k` of a timeline whose last key is `last`. It is the own rest of the key
(`holds`) when it has one. If not, it is `firstHold` on key `0`, `lastHold` on the last key, and
`hold` on all other keys. -/
def restOf (k last : Nat) : Rat :=
  match p.holds[k]? with
  | some (some d) => d
  | _ => if k = 0 then p.firstHold else if k = last then p.lastHold else p.hold

end Pacing

/-! ### Segments and timelines -/

/-- What occurs during a segment of a timeline. -/
inductive SegKind where
  /-- Key frame `key` is shown, still. -/
  | rest (key : Nat)
  /-- Step `step` runs, from key `step` to key `step + 1`. -/
  | move (step : Nat)
  /-- The fade out at the end of the cycle (under `Seam.crossfade`), on the last key. -/
  | seamOut
  /-- The fade in at the start of the cycle (under `Seam.crossfade`), on key `0`. -/
  | seamIn
  deriving Inhabited, Repr, DecidableEq

/-- A segment of a timeline: what occurs, when it starts, how long it lasts (in seconds,
exactly), and how its progress is eased. -/
structure Segment where
  /-- What occurs. -/
  kind : SegKind
  /-- The start, in seconds from the start of the cycle. -/
  start : Rat
  /-- The duration, in seconds. -/
  dur : Rat
  /-- The easing of the progress through the segment. -/
  easing : Easing
  deriving Inhabited, Repr

/-- The end of a segment, in seconds from the start of the cycle. -/
def Segment.stop (s : Segment) : Rat := s.start + s.dur

/-- The timing of a looping motion through key frames: its segments in order and the length of its
cycle, in seconds. -/
structure Timeline where
  /-- The number of key frames. -/
  keys : Nat
  /-- The segments, in order. -/
  segments : Array Segment
  /-- The length of the cycle, in seconds. -/
  cycle : Rat
  deriving Inhabited, Repr

namespace Timeline

/-- A segment before its start is known: what occurs, its duration and its easing. -/
abbrev Piece := SegKind × Rat × Easing

/-- The kinds of the segments of the timeline of `steps`, in order. First is the rest on key `0`.
Then, for each step `j`, there is its move and the rest on key `j + 1`. Under a crossfade, the
fade in is first and the fade out is last. -/
def kinds (steps : Array Step) (p : Pacing) : List SegKind :=
  let body := .rest 0 :: (List.range steps.size).flatMap fun j => [.move j, .rest (j + 1)]
  match p.seam with
  | .cut => body
  | .crossfade _ => .seamIn :: body ++ [.seamOut]

/-- The duration and the easing of the segment of kind `k`. A negative duration counts as zero
after the layout. The durations are these:

* The rest on key `k` lasts as `Pacing.restOf` says. This is the own rest of the key, if it has
  one. If not, it is `firstHold` on key `0`, `lastHold` on the last key, and `hold` elsewhere.
* The move of step `j` lasts as long as the step, with its easing.
* A fade lasts half the seam.

Rests and fades are not eased. -/
def spec (steps : Array Step) (p : Pacing) : SegKind → Rat × Easing
  | .rest k => (p.restOf k steps.size, .linear)
  | .move j =>
    match steps[j]? with
    | some s => (s.dur, s.easing)
    | none => (0, .linear)
  | .seamIn | .seamOut => (p.seamHalf, .linear)

/-- The pieces of the timeline of `steps`: each kind with its duration and easing. -/
def pieces (steps : Array Step) (p : Pacing) : List Piece :=
  (kinds steps p).map fun k => (k, spec steps p k)

/-- The segments of the pieces laid end to end from `start`. Each segment lasts its duration (a
negative one counts as zero). -/
def layout : Rat → List Piece → List Segment
  | _, [] => []
  | start, (k, d, e) :: rest => ⟨k, start, max d 0, e⟩ :: layout (start + max d 0) rest

/-- The total duration of the pieces (a negative one counts as zero). -/
def total : List Piece → Rat
  | [] => 0
  | (_, d, _) :: rest => max d 0 + total rest

/-- The timeline of a motion through `steps.size + 1` key frames. It is a rest on key `0`, then
each step and the rest on the key that it reaches, and then the seam. The module docstring gives
the details. -/
def build (steps : Array Step) (p : Pacing) : Timeline where
  keys := steps.size + 1
  segments := (layout 0 (pieces steps p)).toArray
  cycle := total (pieces steps p)

variable (tl : Timeline)

/-- The segment boundaries in seconds: the start of every segment, then the end of the cycle. -/
def boundaries : Array Rat := (tl.segments.map (·.start)).push tl.cycle

/-- The segment boundaries as fractions of the cycle: `0`, then the start of each other segment,
then `1`. This is when the cycle is longer than zero. When the cycle is zero, each fraction is
`0`. -/
def keyTimes : Array Rat := tl.boundaries.map (· / tl.cycle)

/-- The time `t` (in seconds, any rational) brought into the cycle: `t` minus a whole number of
cycles, in `[0, cycle)`. A cycle of length zero brings every time to `0`. -/
def wrap (t : Rat) : Rat := if tl.cycle ≤ 0 then 0 else t - tl.cycle * (t / tl.cycle).floor

/-- The index of the first segment of the list that ends after `u`, or the list's length if
there is none. -/
def findSeg (u : Rat) : List Segment → Nat
  | [] => 0
  | s :: rest => if u < s.stop then 0 else findSeg u rest + 1

/-- The index of the segment that runs at the time `t` (brought into the cycle with `wrap`). It
is the first segment that ends after `t`, which is the segment that contains `t`
(`segmentAt_mem`). -/
def segmentAt (t : Rat) : Nat := findSeg (tl.wrap t) tl.segments.toList

/-- The exact progress through the segment that runs at the time `t`. It is the fraction of its
duration that has passed, in `[0, 1)` (`0` for a segment of length zero). -/
def progress (t : Rat) : Rat :=
  match tl.segments[tl.segmentAt t]? with
  | some s => if s.dur = 0 then 0 else (tl.wrap t - s.start) / s.dur
  | none => 0

/-- The segment that runs at the time `t` (in seconds, exact), and the eased progress through
it. The progress is the easing of the segment applied to `progress t` converted to `Float`.
Floating point starts at this conversion. -/
def locate (t : Rat) : SegKind × Float :=
  match tl.segments[tl.segmentAt t]? with
  | some s => (s.kind, s.easing.eval (Exact.toFloat (tl.progress t)))
  | none => (.rest 0, 0)

/-- The last segment of the rest on key `k`: the rest itself, or its last part when it is divided
(`divide`). -/
def stillPart? (k : Nat) : Option Segment := tl.segments.findRev? (·.kind = .rest k)

/-- The middle of the rest on key `k`, in seconds from the start of the cycle. This is the time
of a still of that key. When the rest is divided, it is the middle of its last part
(`stillPart?`: the part after the fades that run in the rest). The result is `0` if the timeline
has no rest on key `k`. -/
def restTime (k : Nat) : Rat :=
  match tl.stillPart? k with
  | some s => s.start + s.dur / 2
  | none => 0

end Timeline

/-! ### Division of segments -/

/-- The parts of the segment `s` from the fraction `a` of its time. Each `(b, e)` of the list
gives one part, in order. The part goes from the end of the part before it (`a` for the first)
to the fraction `b`. It has the kind of the segment and is eased with `e`. -/
def Segment.partsFrom (s : Segment) : Rat → List (Rat × Easing) → List Segment
  | _, [] => []
  | a, (b, e) :: rest => ⟨s.kind, s.start + s.dur * a, s.dur * (b - a), e⟩ :: s.partsFrom b rest

/-- The ends of parts, made to never decrease and to be in `[0, 1]`, from `a`. Each end is
raised to the end before it (to `a` for the first) and lowered to `1`, and the last end becomes
`1`. On ends that already do so and end at `1`, it changes nothing. -/
def Segment.monoFrom : Rat → List (Rat × Easing) → List (Rat × Easing)
  | _, [] => []
  | _, [(_, e)] => [(1, e)]
  | a, (b, e) :: p :: rest =>
    let b' := min 1 (max a b)
    (b', e) :: monoFrom b' (p :: rest)

/-- The parts of a segment made sound (`monoFrom 0`). Their ends never decrease from `0`, are in
`[0, 1]`, and the last end is `1` (`PILean/Anim/TimelineProofs.lean`, `Timeline.monoFrom_last`,
`Timeline.monoFrom_mono`). On parts that are already sound (`Segment.sound`), it changes nothing
(`Timeline.normalize_of_sound`). -/
def Segment.normalize (ps : List (Rat × Easing)) : List (Rat × Easing) := Segment.monoFrom 0 ps

/-- True if the ends of parts, from `a`, never decrease, lie in `[a, 1]` and end at `1`. -/
def Segment.soundFrom : Rat → List (Rat × Easing) → Bool
  | _, [] => true
  | a, [(b, _)] => decide (a ≤ b) && decide (b = 1)
  | a, (b, _) :: p :: rest => decide (a ≤ b) && decide (b ≤ 1) && Segment.soundFrom b (p :: rest)

/-- True if the parts of a segment are sound as given (`soundFrom 0`). The writer of a motion
gives only such parts, and reports all other parts as an error (`PILean.Plane.divideSegments`). -/
def Segment.sound (ps : List (Rat × Easing)) : Bool := Segment.soundFrom 0 ps

/-- The segment `s` divided into parts. Each part is given by its easing and by the fraction of
the time of the segment at which it ends. The parts are made sound with `normalize`. This changes
nothing on ends that never decrease in `[0, 1]` and end at `1`. When the list is empty, the
result is the segment itself. -/
def Segment.divide (s : Segment) (ps : List (Rat × Easing)) : List Segment :=
  if ps.isEmpty then [s] else s.partsFrom 0 (Segment.normalize ps)

/-- The timeline with each segment `s` divided into the parts `parts s` (`Segment.divide`): the
same keys and cycle. The parts tile the cycle as the segments did, and none lasts less than zero,
for any `parts` (`PILean/Anim/TimelineProofs.lean`, `Timeline.divide_tiles`,
`Timeline.divide_dur_nonneg`). -/
def Timeline.divide (tl : Timeline) (parts : Segment → List (Rat × Easing)) : Timeline :=
  { tl with segments := (tl.segments.toList.flatMap fun s => s.divide (parts s)).toArray }

end PILean.Anim
