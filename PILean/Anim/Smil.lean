/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Animation
import PILean.Anim.Timeline

/-!
# SMIL animations on a timeline

Builders of SMIL animation elements (`Svg.Node`s) that follow a `Timeline`. Each key frame has a
value. The value is held during the rests, eased during the moves, and carried round the loop by
the seam.

All elements that the builders make have the same timing attributes (`smilTiming`). These are
one duration, the same key times and `begin="0s"`, repeated indefinitely. Thus all the
animations of a document run on one clock. `clockProblem?` checks a document for this.

Under a crossfade, the motion layer fades in at the start of the cycle and out at its end
(`seamOpacity`). SMIL starts the next repetition at the jump from the last key back to the
first. Thus this jump occurs while nothing is visible. Under a cut, the picture jumps there.

An element is first a `Track`. A track has its values at the segment boundaries, its key times
(`times`) and one easing for each segment. A move has the easing of its step. A rest or a fade
has the identity `0 0 1 1`. Thus a rest repeats a value
and nothing moves. `Track.toNode` writes the track. `PILean/Anim/SmilProofs.lean` proves what the
arrays hold. A builder gives `none` for a timeline whose cycle is not longer than zero, because
SMIL cannot express it.

**The invariant.** These builders write no static `transform` attribute. A transform occurs only
as the animated value of an `animateTransform`. `group` puts that element as the only animation
inside a `g` with no attributes. Only `transform`, `opacity` and `d` are animated. The `d`
attribute is animated only for a morph between paths, inside the `path`. The builders never
animate a color, `fill-opacity`, or any other attribute that the theme rules of a page can
restyle. `invariantProblem?` checks a tree against this invariant.

**Turns that follow each other.** An actor turned in more than one step is in one group for each
turn, with the earliest turn innermost. Thus each center is a point of the page, and the later
turns carry the result of the earlier turns (`nest`). A label that stays upright turns back
about its anchor by the whole angle up to that time (`uprightAngles`). It does this inside the
innermost group.

**Boundaries that coincide.** A segment of length zero gives two equal key times in a row.
`Options.gap` keeps consecutive key times apart. When the gap is above zero (the default), a
time too near the time before it is moved later. Then a time too near the time after it is moved
earlier. Thus the key times increase strictly from `0` to `1`. When the gap is zero, the key
times are written as they are.

`valueAt` evaluates an animation element at a time, as SMIL defines it. It refuses what a
browser refuses. This is for tests that compare what a document shows with what was intended,
without a browser.

## Main definitions

* `Smil.Options`, `Smil.times`, `Smil.smilTiming`, `Smil.Track`.
* `Smil.animateRotate`, `Smil.animateTranslate`, `Smil.animateOpacity`, `Smil.animateD`,
  `Smil.seamOpacity`, `Smil.group`, `Smil.nest`, `Smil.turnAngles`, `Smil.uprightAngles`.
* `Smil.invariantProblem?`, `Smil.invariantProblemOf?`, `Smil.clockProblem?`,
  `Smil.cycleProblem?`, `Smil.valueAt`.

## References

* SMIL 3.0, section 5.4 ("Animation function calculation").
* SVG 1.1 (Second Edition), section 19 ("Animation").
-/

namespace PILean.Anim

namespace Smil

open Svg Timeline

/-! ### Key times -/

/-- How the timing of the animations is written. -/
structure Options where
  /-- The least distance between two consecutive key times, as a fraction of the cycle. It is
  raised to `minGap` when it is above zero, and lowered to `1 / (2 m)` for `m` intervals. `0`
  writes equal key times for a segment of length zero. -/
  gap : Rat := 1 / 10000
  deriving Inhabited, Repr

/-- The least gap above zero: `10⁻⁷` of the cycle. This is ten units of the eighth decimal, to
which key times are written. Thus two consecutive key times never print the same. -/
def minGap : Rat := 1 / 10000000

/-- The gap used for `m` intervals. It is `0` for a gap of at most zero. If not, it is the gap
raised to `minGap` and lowered to `1 / (2 m)`, so that `m` gaps take at most half of the cycle.
-/
def effectiveGap (gap : Rat) (m : Nat) : Rat :=
  if gap ≤ 0 then 0 else min (max gap minGap) (1 / (2 * m))

/-- The times after `prev`, each at least `g` after the one before it, except the last, which is
kept. -/
def pushUp (g : Rat) : Rat → List Rat → List Rat
  | _, [] => []
  | _, [x] => [x]
  | prev, x :: y :: r => max x (prev + g) :: pushUp g (max x (prev + g)) (y :: r)

/-- The times, each at most the time after it minus `g`. The last time is kept. -/
def pullDown (g : Rat) : List Rat → List Rat
  | [] => []
  | x :: rest =>
    match pullDown g rest with
    | [] => [x]
    | y :: r => min x (y - g) :: y :: r

/-- The times, with consecutive times at least `g` apart. First, the times too near the time
before them are moved later (all but the first and the last). Then the times too near the time
after them are moved earlier (all but the last). Let the input be non-decreasing times from `0`
to `1`, with `m g ≤ 1` for `m` intervals. Then the result is times from `0` to `1`, each at
least `g` after the time before it (`PILean/Anim/SmilProofs.lean`). A time moves only when a
neighbor is nearer than `g`. -/
def spreadList (g : Rat) : List Rat → List Rat
  | [] => []
  | t :: ts => pullDown g (t :: pushUp g t ts)

/-- The key times the animations of a timeline write, as fractions of the cycle: the timeline's
key times, spread with the effective gap. -/
def times (tl : Timeline) (o : Options := {}) : Array Rat :=
  (spreadList (effectiveGap o.gap (tl.keyTimes.size - 1)) tl.keyTimes.toList).toArray

/-- A fraction of the cycle as text, to eight decimals. -/
def timeText (r : Rat) : String := fmtNum (Exact.toFloat r) 8

/-- A cycle as a clock value, in seconds to six decimals (`fmtNum`). It is a function of the
exact cycle. Thus each element of one timeline, and of all timelines with the same cycle, writes
the same text. A cycle that is not a whole number of microseconds is written with an error of at
most half a microsecond. This changes the speed of the whole picture by that fraction and
nothing else, because each element uses the same text. -/
def durText (cycle : Rat) : String := fmtNum (Exact.toFloat cycle) 6 ++ "s"

/-- An easing as the text of one `keySplines` entry, `x₁ y₁ x₂ y₂`, each to six decimals. The
part of an easing in a divided step (`Easing.part`) must have six decimals. This was measured
over thirteen curves, on each part between two hundredths of a step. At six decimals, a turn
stays at most `2.85e-6` from its change from its eased angle. At four decimals, the error is up
to about `7.5e-5`. `docs/DESIGN.md`, "Timelines and SMIL motions", gives the details. -/
def splineText (e : Easing) : String :=
  let (x₁, y₁, x₂, y₂) := e.controls
  s!"{fmtNum x₁ 6} {fmtNum y₁ 6} {fmtNum x₂ 6} {fmtNum y₂ 6}"

/-- The timing attributes of an element: the cycle as `dur`, the key times, one spline per
interval, `calcMode="spline"`, indefinite repetition and `begin="0s"`. -/
def timing (times : Array Rat) (splines : Array Easing) (cycle : Rat) : Array (String × String) :=
  #[("dur", durText cycle), ("keyTimes", ";".intercalate (times.map timeText).toList),
    ("keySplines", ";".intercalate (splines.map splineText).toList),
    ("calcMode", "spline"), ("repeatCount", "indefinite"), ("begin", "0s")]

/-- The timing attributes every animation on the timeline carries. -/
def smilTiming (tl : Timeline) (o : Options := {}) : Array (String × String) :=
  timing (times tl o) (tl.segments.map (·.easing)) tl.cycle

/-! ### Tracks -/

/-- An animation element before it is written. It has its name, its own attributes, its values
at the boundaries, its key times, the easing of each interval, and the cycle. -/
structure Track where
  /-- The element's name. -/
  tag : String
  /-- Its own attributes (`attributeName`, `type`). -/
  head : Array (String × String)
  /-- The values at the boundaries. -/
  values : Array String
  /-- The key times. -/
  times : Array Rat
  /-- The easing of each interval. -/
  splines : Array Easing
  /-- The cycle, in seconds. -/
  cycle : Rat
  deriving Inhabited, Repr

/-- The track as an element. -/
def Track.toNode (t : Track) : Node :=
  el t.tag (t.head ++ #[("values", ";".intercalate t.values.toList)] ++
    timing t.times t.splines t.cycle)

/-- The track of the element `tag` with its attributes `head` and the values `values` on the
timeline. -/
def track (tag : String) (head : Array (String × String)) (tl : Timeline) (values : Array String)
    (o : Options) : Track :=
  { tag, head, values, times := times tl o, splines := tl.segments.map (·.easing),
    cycle := tl.cycle }

/-- The track as an element. The result is `none` in these cases: the cycle is not longer than
zero, there are no values, or a value contains `;`. A `;` splits a value in two. -/
def emit (t : Track) : Option Node :=
  if t.cycle ≤ 0 || t.values.isEmpty || t.values.any (·.contains ';') then none
  else some t.toNode

/-- The keys shown at the start and at the end of a segment of a timeline whose last key is
`last`. -/
def endKeys (last : Nat) : SegKind → Nat × Nat
  | .rest k => (k, k)
  | .move s => (s, s + 1)
  | .seamIn => (0, 0)
  | .seamOut => (last, last)

/-- The key shown at each boundary of the timeline: at the start of the first segment, then at
the end of each segment. There is one more key than segments. -/
def boundaryKeys (tl : Timeline) : Array Nat :=
  match tl.segments[0]? with
  | none => #[]
  | some s₀ =>
    let last := tl.keys - 1
    #[(endKeys last s₀.kind).1] ++ tl.segments.map fun s => (endKeys last s.kind).2

/-- The values `valueOf k` at the keys of the boundaries. -/
def keyValues (tl : Timeline) (valueOf : Nat → String) : Array String :=
  (boundaryKeys tl).map valueOf

/-- The opacity of the motion layer at each boundary. It is `0` at the start of a fade in and at
the end of a fade out, and `1` elsewhere. -/
def seamLevels (tl : Timeline) : Array Float :=
  match tl.segments[0]? with
  | none => #[]
  | some s₀ =>
    #[if s₀.kind = .seamIn then 0 else 1] ++
      tl.segments.map fun s => if s.kind = .seamOut then (0 : Float) else 1

/-! ### Builders -/

/-- The track of a turn: the rotation by `angleAt k` degrees about `(cx, cy)` in key `k`. -/
def rotateTrack (tl : Timeline) (angleAt : Nat → Float) (cx cy : Float) (o : Options := {}) :
    Track :=
  track "animateTransform" #[("attributeName", "transform"), ("type", "rotate")] tl
    (keyValues tl fun k => s!"{fmtNum (angleAt k) 4} {fmtNum cx 3} {fmtNum cy 3}") o

/-- A turn: the rotation by `angleAt k` degrees about `(cx, cy)` in key `k`. It is written as the
values `θ cx cy` of an `animateTransform` of type `rotate`. Put it in its own group (`group`).
For turns about more than one center, see `nest`. -/
def animateRotate (tl : Timeline) (angleAt : Nat → Float) (cx cy : Float) (o : Options := {}) :
    Option Node :=
  emit (rotateTrack tl angleAt cx cy o)

/-- The track of a slide: the translation by `offsetAt k` in key `k`. -/
def translateTrack (tl : Timeline) (offsetAt : Nat → Float × Float) (o : Options := {}) : Track :=
  track "animateTransform" #[("attributeName", "transform"), ("type", "translate")] tl
    (keyValues tl fun k => s!"{fmtNum (offsetAt k).1 3} {fmtNum (offsetAt k).2 3}") o

/-- A slide: the translation by `offsetAt k` in key `k`, written as the values `dx dy` of an
`animateTransform` of type `translate`. -/
def animateTranslate (tl : Timeline) (offsetAt : Nat → Float × Float) (o : Options := {}) :
    Option Node :=
  emit (translateTrack tl offsetAt o)

/-- The track of an opacity: `opacityAt k` in key `k`. -/
def opacityTrack (tl : Timeline) (opacityAt : Nat → Float) (o : Options := {}) : Track :=
  track "animate" #[("attributeName", "opacity")] tl (keyValues tl fun k => fmtNum (opacityAt k) 4)
    o

/-- An appearance or a disappearance: the opacity `opacityAt k` in key `k`. -/
def animateOpacity (tl : Timeline) (opacityAt : Nat → Float) (o : Options := {}) : Option Node :=
  emit (opacityTrack tl opacityAt o)

/-- The track of a morph: the path data `pathAt k` in key `k`. -/
def morphTrack (tl : Timeline) (pathAt : Nat → String) (o : Options := {}) : Track :=
  track "animate" #[("attributeName", "d")] tl (keyValues tl pathAt) o

/-- A morph: the path data `pathAt k` in key `k`. The result is `none` when the paths cannot be
interpolated (`interpolable`). That is, they differ in their commands or in the number of their
coordinates. -/
def animateD (tl : Timeline) (pathAt : Nat → String) (o : Options := {}) : Option Node :=
  if interpolable (keyValues tl pathAt) then emit (morphTrack tl pathAt o) else none

/-- The track of the motion layer's opacity (`seamLevels`). -/
def seamTrack (tl : Timeline) (o : Options := {}) : Track :=
  track "animate" #[("attributeName", "opacity")] tl ((seamLevels tl).map (fmtNum · 4)) o

/-- The opacity of the motion layer under a crossfade. It is `0` at the start of the fade in and
at the end of the fade out, and `1` at each other boundary. The result is `none` when the
timeline has no fades (a cut). -/
def seamOpacity (tl : Timeline) (o : Options := {}) : Option Node :=
  if tl.segments.any (fun s => s.kind = .seamIn || s.kind = .seamOut) then emit (seamTrack tl o)
  else none

/-- The animation `anim` inside a `g` with no attributes, before the children that it moves. An
`animateTransform` turns the content of its own group. For an actor turned in more than one
step, the earliest turn is the innermost group (`nest`). -/
def group (anim : Node) (children : Array Node) : Node := el "g" #[] (#[anim] ++ children)

/-- The angle in degrees after each key of an actor that turns by `turns[j]` of a full turn in
step `j`. The turn is `0` in the steps where the actor does not turn, and missing steps count as
`0`. The angle is the exact sum of the turns before key `k`, times 360, converted to `Float`. -/
def turnAngles (turns : Array Rat) (k : Nat) : Float :=
  Exact.toFloat (360 * (turns.toList.take k).foldr (· + ·) 0)

/-- The angle of a counter-rotation that keeps a label upright: minus `turnAngles turns k`, the
whole angle the label's groups have turned by key `k`. Turn the label about its anchor by it,
inside the innermost group. -/
def uprightAngles (turns : Array Rat) (k : Nat) : Float :=
  Exact.toFloat (-(360 * (turns.toList.take k).foldr (· + ·) 0))

/-- The angles of a single turn by `q` of a full turn in step `j`: `0` up to key `j`, `360 q`
after it. -/
def stepAngles (j : Nat) (q : Rat) (k : Nat) : Float :=
  if k ≤ j then 0 else Exact.toFloat (360 * q)

/-- The children turned by `turns` in order of time. Each turn is a center and its angles at the
keys. There is one group for each turn, with the earliest turn innermost. Thus each center is a
point of the page, and each turn moves the result of the turns before it. The result is `none`
when a turn cannot be written (`animateRotate`). -/
def nest (tl : Timeline) (turns : List (Float × Float × (Nat → Float))) (children : Array Node)
    (o : Options := {}) : Option Node :=
  turns.foldlM (init := el "g" #[] children) fun inner (cx, cy, angleAt) =>
    (animateRotate tl angleAt cx cy o).map fun a => group a #[inner]

/-! ### The invariant and the clock -/

/-- The attributes these builders animate. -/
def animatedAttributes : List String := ["transform", "opacity", "d"]

/-- The attributes that the web output of a scene animates besides those: the dash with which a line
is drawn in part, the width and the dashes of a line, the geometry of a gradient and the places of
its stops. -/
def drawnAttributes : List String :=
  ["stroke-dashoffset", "stroke-dasharray", "stroke-width", "x1", "y1", "x2", "y2", "cx", "cy", "r",
    "offset"]

/-- The value of the attribute `key` among `attrs`. -/
def attr? (attrs : Array (String × String)) (key : String) : Option String :=
  (attrs.find? (·.1 == key)).map (·.2)

/-- True if an element is an animation element. -/
def isAnimation (name : String) : Bool :=
  name == "animateTransform" || name == "animate" || name == "set" || name == "animateMotion" ||
    name == "animateColor"

/-- The first way in which the tree breaks the invariant (see the module docstring), at most
`fuel` deep. These are the ways:

* a static `transform`, `gradientTransform` or `patternTransform` attribute, or a `style`
  attribute that mentions `transform`
* an `additive` or `accumulate` attribute
* an animation element other than `animate` and `animateTransform`
* an animated attribute that is not one of `allowed`
* an `animateTransform` of an attribute other than `transform`, or one that is not the only one
  inside a `g` with no attributes
* an `animate` of `transform`, or of `d` outside a `path`.
-/
def invariantProblemOf? (allowed : List String) : Nat → Node → Option String
  | 0, _ => some "the tree is too deep"
  | _, .text _ => none
  | fuel + 1, .element name attrs children => Id.run do
    for (k, v) in attrs do
      if k == "transform" || k == "gradientTransform" || k == "patternTransform" then
        return some s!"a static {k} on <{name}>"
      if k == "style" && (v.toLower.splitOn "transform").length > 1 then
        return some s!"a style with a transform on <{name}>"
      if k == "additive" || k == "accumulate" then return some s!"{k} on <{name}>"
    let animations := children.filter fun
      | .element n _ _ => isAnimation n
      | .text _ => false
    for c in animations do
      let .element n as _ := c | continue
      let some target := attr? as "attributeName"
        | return some s!"an <{n}> without attributeName"
      if !allowed.contains target then
        return some s!"an animation of {target}"
      if n == "animateTransform" then
        if target != "transform" then return some s!"an animateTransform of {target}"
        if name != "g" || !attrs.isEmpty then
          return some s!"an animateTransform inside <{name}> with attributes"
        if (animations.filter fun | .element m _ _ => m == "animateTransform" | _ => false).size > 1
        then return some "two animateTransform elements inside one g"
      else if n == "animate" then
        if target == "transform" then return some "an animate of transform"
        if target == "d" && name != "path" then return some s!"an animate of d inside <{name}>"
      else return some s!"the animation element <{n}>"
    for c in children do
      if let some p := invariantProblemOf? allowed fuel c then return some p
    return none

/-- The first way in which the tree breaks the invariant of the builders of this module
(`invariantProblemOf?`), which animate `transform`, `opacity` and `d` alone. -/
def invariantProblem? (fuel : Nat) (root : Node) : Option String :=
  invariantProblemOf? animatedAttributes fuel root

/-- The attributes that put an animation on its clock. -/
def clockAttributes : List String := ["dur", "begin", "keyTimes", "calcMode", "repeatCount"]

/-- The clock attributes of every animation element of the tree, in document order, at most `fuel`
deep. -/
def clocks : Nat → Node → Array (List (Option String))
  | 0, _ => #[]
  | _, .text _ => #[]
  | fuel + 1, .element name attrs children =>
    let own := if isAnimation name then #[clockAttributes.map (attr? attrs ·)] else #[]
    children.foldl (fun acc c => acc ++ clocks fuel c) own

/-- The first reason why the animations of the tree (at most 256 deep) do not all run on one
clock. Either an animation element has no `dur`, `begin`, `keyTimes`, `calcMode` or
`repeatCount`, or two animation elements differ in one of them. -/
def clockProblem? (root : Node) : Option String :=
  let cs := clocks 256 root
  if cs.any (·.any (·.isNone)) then
    some "an animation without dur, begin, keyTimes, calcMode or repeatCount"
  else match cs.toList with
    | [] => none
    | c :: rest =>
      if rest.all (· == c) then none
      else some "two animations on different clocks (dur, begin, keyTimes, calcMode or repeatCount)"

/-- The first reason why the animations of the tree (at most 256 deep) do not all run on one cycle:
an animation element has no `dur`, `begin` or `repeatCount`, or two of them differ in one. Unlike
`clockProblem?`, it lets each animation have its own key times: a scene gives each property the key
frames that it needs. -/
def cycleProblem? (root : Node) : Option String :=
  let cs := (clocks 256 root).map fun c => [c[0]?.join, c[1]?.join, c[4]?.join]
  if cs.any (·.any (·.isNone)) then some "an animation without dur, begin or repeatCount"
  else if cs.all (some · == cs[0]?) then none
  else some "two animations on different cycles (dur, begin or repeatCount)"

/-! ### Evaluation of an animation -/

/-- The numbers of a value, in order (path data, a list of coordinates, a single number). -/
def numbers (v : String) : Array Float :=
  (valuePieces v).filterMap fun (isNum, s) => if isNum then Raster.parseNumber? s else none

/-- A plain decimal number (digits with at most one `.`, at least one digit), or `none`. -/
def decimal? (s : String) : Option Float :=
  let cs := s.toList
  if cs.any (fun c => !(c.isDigit || c == '.')) || cs.count '.' > 1 || !cs.any Char.isDigit then
    none
  else Raster.parseNumber? s

/-- A SMIL clock value in seconds: a plain decimal number followed by `h`, `min`, `s`, `ms` or
nothing (seconds), or `none`. -/
def clock? (s : String) : Option Float :=
  let s := s.trimAscii.toString
  match [("ms", 0.001), ("min", 60), ("h", 3600), ("s", 1)].find? (s.endsWith ·.1) with
  | some (u, f) => (decimal? (s.dropEnd u.length).toString).map (· * f)
  | none => decimal? s

/-- The entries of a list separated by `;`, trimmed, without empty ones. -/
def entries (s : String) : Array String :=
  ((s.splitOn ";").map (·.trimAscii.toString) |>.filter (!·.isEmpty)).toArray

/-- True if the numbers do not decrease. -/
def sorted (xs : Array Float) : Bool := (xs.toList.zip xs.toList.tail).all fun (a, b) => a ≤ b

/-- The fraction of its duration `dur` at which an animation with the attributes `attrs` is at the
time `t`. An animation that plays once (`repeatCount="1"`) stays at its end with `fill="freeze"`;
without, it has no value from there on. -/
def fractionAt (attrs : Array (String × String)) (dur t : Float) : Option Float :=
  if attr? attrs "repeatCount" == some "1" && dur ≤ t then
    if attr? attrs "fill" == some "freeze" then some 1 else none
  else some (t / dur - (t / dur).floor)

/-- The value of the animation element `n` at the time `t`, as its numbers. The time is in
seconds from its begin, with `0 ≤ t`. SMIL computes the value with the element repeated
indefinitely, in these steps:

* Take the time in the repetition as a fraction of `dur`.
* For `calcMode` `discrete`, the value is the value of the last key time at or before it.
* For `linear` and `spline`, find the interval of key times that contains it. Find the fraction
  of that interval that has passed, through the `keySplines` entry of the interval for `spline`.
  Interpolate the values at the ends of the interval, number by number.

Without `keyTimes`, the values are evenly spaced.

The result is `none` for what SMIL makes an error. Thus a value here means that a browser
animates the element. These are the errors:

* `dur` is not a clock value longer than zero.
* The key times do not start at `0`, or they decrease.
* For `linear` and `spline`, the key times do not end at `1`.
* The count of key times is not the count of the values.
* For `spline`, the count of `keySplines` is not one less than the count of values.
* For `spline`, an entry of `keySplines` is not four numbers in `[0, 1]`.
* The values have different numbers of numbers.
* The time is negative.
* The `calcMode` is not one of these three.
-/
def valueAt (n : Node) (t : Float) : Option (Array Float) := do
  let .element _ attrs _ := n | none
  let values := (entries ((attr? attrs "values").getD "")).map numbers
  let m := values.size
  let first ← values[0]?
  if t < 0 || values.any (·.size != first.size) then none
  let dur ← clock? ((attr? attrs "dur").getD "")
  if !(dur > 0) then none
  let mode := (attr? attrs "calcMode").getD "linear"
  if mode != "discrete" && mode != "linear" && mode != "spline" then none
  let kts ← match attr? attrs "keyTimes" with
    | some s => (entries s).mapM decimal?
    | none =>
      if mode == "discrete" then some ((Array.range m).map fun i => i.toFloat / m.toFloat)
      else some ((Array.range m).map fun i => i.toFloat / (max 1 (m - 1)).toFloat)
  if kts.size != m || kts[0]? != some 0 || !sorted kts then none
  if mode != "discrete" && kts.back? != some 1 then none
  let splines := (entries ((attr? attrs "keySplines").getD "")).map numbers
  if mode == "spline" && (splines.size + 1 != m ||
      splines.any fun c => c.size != 4 || c.any fun v => v < 0 || v > 1) then none
  let u ← fractionAt attrs dur t
  let last := ((List.range m).filter fun i => kts.getD i 2 ≤ u).getLast?.getD 0
  if mode == "discrete" then return values.getD last first
  if m == 1 then return first
  let i := min last (m - 2)
  let lo := kts.getD i 0
  let span := kts.getD (i + 1) 1 - lo
  let x := if span > 0 then (u - lo) / span else 1
  let f ← if mode == "linear" then some x
    else match splines[i]? with
      | some #[x₁, y₁, x₂, y₂] => some ((Easing.spline x₁ y₁ x₂ y₂).eval x)
      | _ => none
  let a := values.getD i first
  let b := values.getD (i + 1) first
  return (a.zip b).map fun (p, q) => p + (q - p) * f

end Smil

end PILean.Anim
