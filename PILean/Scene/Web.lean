/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Animation
import PILean.Scene.Drawn
import PILean.Scene.Track

/-!
# A scene as one animated SVG file

`Scene.web` writes a scene as one SVG file that plays by itself: SMIL animations on one clock that
starts at 0 s, no script, nothing fetched. The file shows `Scene.at t` at every time `t` of the
scene, to within a small part of a pixel, in the light and in the dark theme.

**How it is made.** The scene is drawn at many times (`Stage.at`). The items of the drawings are
matched by their keys, so that each shape of the file stands for one shape of the scene through
time. For each property of a shape, the writer looks for the form that the browser can interpolate
from few key frames and that is the drawing at all tested times (`fit`):

* a **move** is a translation, a **turn** a rotation about a center, each an `animateTransform` in
  a group of its own; shapes that move alike share the groups. A text that stays upright while its
  object turns turns back about its own center;
* a **scaling**, a **linear map** or any other change of an outline is an animation of its path
  data. It is linear in the progress of a scaling or of a linear map, and the widths of lines and
  the texts do not scale, as `Scene.at` has it;
* a **line that is drawn in part** is the whole line with a dash that moves (`pathLength`,
  `stroke-dashoffset`); a dashed line in part is its path data;
* a **fade** is an opacity, of the shape or, for a scope, of its group as a whole;
* a **paint** is the shape in the new color over the shape in the old one, the upper one fading in;
  a group around the two has their opacity. The stops of a gradient change their colors in the same
  way, and their places are animated. So the file has no color animation, and one file has
  both themes;
* a change of **layer**, and every other change of the list of shapes, is two shapes at two places
  of the file of which one is shown at a time;
* the **camera** is a scaling about the center of the page and a translation inside it, around
  everything but the insets and what is fixed to the page;
* an **inset** is a group with a clip to its box, over the page: a second copy of the shapes that
  come into the box, at the unit of the inset. The copy has coordinates of its own. When the marks
  are magnified with the region, the camera of the inset is a scaling and a translation of the
  copy. When they keep their lengths, it is a translation, and a change of its zoom is a change of
  the outlines, in which the widths of lines, the dots and the texts do not grow;
* what is **fixed to the page** is drawn after the insets, outside of what the camera moves;
* a **trail** is the line that it is at its end, of which a dash shows the part that is traced.
  When its point is followed piece by piece, the last piece is a short line of its own (two such
  lines in turn). A trail that
  fades has such a line for each of its parts. A part that ends at a corner of the line stops before
  the joint there (`Breaks`);
* a **number** that changes is its glyphs, one shape for each glyph that a place of the text has
  over time, shown in turn.

What no such form gives (a place on a curve, a function of time, an element that depends on others)
is **sampled**: key frames close enough that the straight line between two of them is within the
tolerance (`WebOptions.tolerance`). `WebData.sampled` lists the objects.

**Colors.** A shape has its light color as an attribute and a class that says the role of the
color, or the two colors; the style sheet of the file has the dark color of each class. It applies
under `prefers-color-scheme: dark` and under `data-theme="dark"` on the root of the page, and
`data-theme="light"` keeps the light colors. The names of classes are made of their colors, so
that two files in one page agree.

**What is seen of a function.** A tracked value drives functions, and a custom clip is one; the
writer can call them but not look inside. While such a clip runs, the writer looks at the scene at
times at most `eventTime` (1/32 s) apart; what a function shows for less time than that may be
missing in the file. `WebData.functions` lists such objects, each with the longest time between
two looks. In every other clip the picture follows the rate, and the times are at most `lookGap`
(1/16 s) apart. A turn is followed by its speed at each of these times and not only by the
angles there, which cannot tell a turn from the same turn and a whole one (`Course.headings`).
A scene that the writer cannot follow (a turn too fast, more than `maxIntervals` changes, an error
of the picture at any time that was looked at) has no file, and the reason is given.

**What changes faster than a screen.** A number that runs has other shapes for each of its values. A
change of the list of shapes is found to `switchPrecision`; where the changes come faster than sixty
a second (`fasterThanFrames`), the writer takes the drawing at sixty times a second (`frameTime`)
instead, and holds each until the next. What goes on beside it steadily keeps its few key frames.

**The cycle.** The scene plays from 0 to its duration. A scene that loops with a cut starts again
there; with a crossfade, its picture fades out and the first one fades in during the seam. A scene
that does not loop plays once and stays on its last picture (`fill="freeze"`); a page with a player
offers to play it again. Under `prefers-reduced-motion: reduce` the file shows its poster, a still:
the picture at `Scene.poster`, by default the last one that is not empty.

**Insets do not share shapes.** An inset has its own copy of each shape that comes into its box,
since a file has no element that draws another one again: `use` is not among the elements that
`PILean.Svg.Inert` accepts. A shape that is never inside the box is left out.

**Morphs and writing.** A morph, a replacement, a change of a formula and the writing of one are
drawn as every other output draws them (`Picture.Impl.changedShapes`), and are sampled. The camera is
read from the view of the picture at each time, so a camera that follows an object needs nothing here
beyond the view that `Scene.at` gives.

## Main definitions

* `Scene.web`: the file and what a page needs with it (`WebData`), or why there is none.
* `WebData.svg`, `WebData.live`: the file, and the file without its poster, for a page that has a
  player.
* `WebData.pauses`, `WebData.poster`: the pause points with their captions and stills, the poster.
* `WebOptions`: the themes, the text engine, the prefix of ids, the tolerance.
-/

namespace PILean.Scene

open Picture Picture.Impl Canvas Svg Anim

/-! ### The state of the writer -/

/-- What the writer has gathered. -/
structure Writer where
  /-- The drawings and the texts. -/
  memory : Memory
  /-- The clip paths and the gradients. -/
  defs : Array Node := #[]
  /-- The number of the next of them. -/
  next : Nat := 0
  /-- The classes of colors: the property that each sets, and the color. -/
  hues : Std.HashMap String (String × Hue) := {}
  /-- The names of the classes, in the order found. -/
  names : Array String := #[]
  /-- The objects of which some property is sampled. -/
  sampled : Array String := #[]
  /-- The objects that change without a clip of their own (`Course.moved`). -/
  followers : Array String := #[]
  /-- The errors of the pictures drawn, each with the first time at which it was found. -/
  errors : Array (String × Rat) := #[]
  /-- The reason that the scene cannot be followed. -/
  problem : Option String := none
  /-- The bytes of the outlines of the trails that fade and are sampled
  (`WebOptions.trailBytes`). -/
  traced : Nat := 0

/-- The writer as a computation. -/
abbrev Write := StateM Writer

section Read

variable {K : Type} [Scalar K] [Approx K]

/-- The scene drawn at the time `t`. -/
def drawnAt (st : Stage K) (t : Rat) : Write Drawn := do
  let d ← modifyGet fun w =>
    let memory := w.memory
    let w := { w with memory := { engine := memory.engine } }
    let (d, memory) := (st.at t).run memory
    (d, { w with memory })
  for e in d.errors do
    modify fun w => match w.errors.findIdx? (·.1 == e) with
      | some i => { w with errors := w.errors.modify i fun (e, t') => (e, min t t') }
      | none => { w with errors := w.errors.push (e, t) }
  return d

/-- The inset number `i` at the time `t`. -/
def paneAt (st : Stage K) (i : Nat) (t : Rat) : Write (Option Pane) := do
  return ((← drawnAt st t).panes[i]?).join

/-- The scene cannot be followed, for the reason `why`. The first reason is kept. -/
def giveUp (why : String) : Write Unit :=
  modify fun w => { w with problem := w.problem.or (some why) }

/-- The shape with the path `path` at the time `t`. -/
def leafAt (st : Stage K) (path : String) (t : Rat) : Write (Option Leaf) := do
  match (← drawnAt st t).index[path]? with
  | some (.leaf _ l) => return some l
  | _ => return none

/-- The group with the path `path` at the time `t`. -/
def knotAt (st : Stage K) (path : String) (t : Rat) : Write (Option Knot) := do
  match (← drawnAt st t).index[path]? with
  | some (.knot _ k _) => return some k
  | _ => return none

end Read

/-! ### The intervals of the cycle -/

/-- An interval of the cycle in which the list of shapes does not change and no clip starts, ends
or has a knot of its rate. -/
structure Interval where
  /-- The start, in seconds. -/
  u : Rat
  /-- The end. -/
  v : Rat
  /-- The time that stands for the start: a moment after it, so that a jump at the start is over. -/
  left : Rat
  /-- The time that stands for the end. -/
  right : Rat
  /-- True if the file rests on the picture at `left`. -/
  still : Bool := false
  /-- The times between `left` and `right` at which the scene is looked at, in increasing order. -/
  looks : Array Rat := #[]
  /-- True if the file takes the drawings at `left` and at `looks` alone, a frame each
  (`frameTime`); `right` is then the next frame, which can have another list of shapes. -/
  frames : Bool := false
  deriving Inhabited, Repr

/-- The times at which the scene can change its course: its boundaries, and the knots of the rates
of its clips. -/
def courseTimes {K : Type} (s : Scene K) : List Rat :=
  boundariesOf s.dur (s.cues.flatMap fun q =>
    [q.start, q.stop] ++ match q.run? with
      | some r => r.rate.knots.map fun k => r.start + r.dur * k.time
      | none => match q.clip with
        | .motion _ m => m.keys.map (q.start + ·)
        | _ => [])

/-- The times at which the rate of a clip passes one of the values `at_`, found in each of its
pieces by halving. -/
def passTimes (r : Run) (at_ : List Rat) : List Rat :=
  let ks := (0, 0) :: r.rate.knots.map fun k => (k.time, k.value)
  (ks.zip ks.tail).flatMap fun ((a, x), (b, y)) => at_.filterMap fun v =>
    if (x - v) * (y - v) < 0 then
      some (r.start + r.dur * halve r.rate v (decide (x < v)) 32 a b)
    else none
where
  /-- The fraction of the time between `a` and `b` at which the rate passes `v`. -/
  halve (r : Rate) (v : Rat) (up : Bool) : Nat → Rat → Rat → Rat
    | 0, a, b => (a + b) / 2
    | n + 1, a, b =>
      let m := (a + b) / 2
      let x := r.eval m
      if x == v then m else if decide (x < v) == up then halve r v up n m b else halve r v up n a m

/-- The values of its progress at which an act goes on in another way: a line that is done and is
undone from there, an outline that is done before its fill comes. -/
def Act.turns {K : Type} : Act K → List Rat
  | .borderThenFill | .fillThenBorder | .effect (.circumscribe ..) => [1 / 2]
  | .effect (.passingFlash _ w) => [w / (1 + w), 1 / (1 + w)]
  | _ => []

/-- The times at which a scene can change its course (`courseTimes`), with those at which an act
goes on in another way and those of its trails. -/
def Stage.times {K : Type} (st : Stage K) : List Rat :=
  let turns := st.scene.cues.flatMap fun q => match q.clip, q.run? with
    | .act _ a _ _, some r => if a.turns.isEmpty || r.dur ≤ 0 then [] else passTimes r a.turns
    | _, _ => []
  match turns ++ st.trails.toList.flatMap (·.cuts) with
  | [] => courseTimes st.scene
  | more => boundariesOf st.prep.dur (courseTimes st.scene ++ more)

/-- The seconds between the start of an interval and the time that stands for it. -/
def moment : Rat := 1 / 268435456

/-- The times at which the list of shapes changes and nothing else changes its course: a text shows
another number, a trail starts a new segment. The latter are half a moment late, so that no look is
at the time itself: a round time can be the end of a whole turn, whose angle is 0 again there. -/
def Stage.switches {K : Type} (st : Stage K) : Array Rat :=
  let turns := (st.trails.toList.flatMap (·.turns)).map (· + moment / 2)
  if turns.isEmpty then st.numbers else
    (((st.numbers ++ turns).qsort (· < ·)).foldl (init := #[]) fun out t =>
      if out.back? == some t then out else out.push t)

/-- The clips of the scene that have a rate, and those that the parts of its fading trails follow,
as much later. -/
def Stage.runs {K : Type} (st : Stage K) : List Run :=
  let runs := st.scene.cues.filterMap Cue.run?
  runs ++ st.trails.toList.flatMap fun p => (p.delays.filter (0 < ·)).flatMap fun d =>
    runs.map fun r => { r with start := r.start + d }

/-- The precision, in seconds, with which a change of the list of shapes inside a clip is found. -/
def switchPrecision : Rat := 1 / 16384

/-- The longest time between two looks at a clip whose picture follows its rate. -/
def lookGap : Rat := 1 / 16

/-- The longest time between two looks at a clip that shows a function (`Cue.opaque`). What a
function shows for at least this time, in one stretch, is in the file. -/
def eventTime : Rat := 1 / 32

/-- True if the picture during the cue is a function that only its values tell: a custom clip, a
key-frame motion, a tracked value that dependent elements read, a place on a path. -/
def Cue.opaque {K : Type} (s : Scene K) (q : Cue K) : Bool :=
  match q.clip with
  | .motion .. | .custom .. => true
  | .set .. => !s.derived.isEmpty
  | .act _ (.along ..) _ _ => true
  | _ => false

/-- The time between two frames of a clip whose list of shapes changes too fast to find each change:
no screen of 60 pictures a second shows more. -/
def frameTime : Rat := 1 / 60

/-- True if the changes of the list of shapes, at the times `ts`, come faster than the frames: the
last nine within the time of eight frames. -/
def fasterThanFrames (ts : Array Rat) : Bool :=
  match ts.back?, (if ts.size < 9 then none else ts[ts.size - 9]?) with
  | some b, some a => b - a < 8 * frameTime
  | _, _ => false

/-- The objects that are drawn by a function while a clip of the scene runs, each with the start and
the end of the clip: a custom clip, a key-frame motion, a place on a path, and every dependent
element while a tracked value runs (which of the values it reads cannot be told). -/
def drawnByFunctions {K : Type} [Scalar K] (s : Scene K) : List (String × Rat × Rat) :=
  let dependent := (s.derived.zipIdx s.stage.length).filterMap fun (f, i) =>
    (targetsOf {} i (f (s.trackers.lookup · |>.getD 0))).head?.map (·.1)
  s.cues.flatMap fun q =>
    if q.stop ≤ q.start then [] else
    match q.clip with
    | .motion n _ | .custom n .. | .act n (.along ..) .. => [(n, q.start, q.stop)]
    | .set .. => dependent.map (·, q.start, q.stop)
    | _ => []

/-- The ids of the named elements in the element with the number `i`, each with the id that the
element would have without its name: what a morph draws in its place has that id. -/
partial def idsWithoutName {K : Type} (w : Where) (i : Nat) (e : Elem K) : List (String × String) :=
  (if e.name.isEmpty then [] else [(w.idOf e.name i, w.idOf "" i)]) ++
    match e with
    | .leaf _ => []
    | .scope s body => body.zipIdx.flatMap fun (e, j) => idsWithoutName (w.enter s.name i) j e

/-- The longest time between two looks at the scene from `a` to `b`. -/
def longestGap (ivs : Array Interval) (a b : Rat) : Rat :=
  ivs.foldl (init := 0) fun m iv =>
    if iv.still || iv.v ≤ a || b ≤ iv.u then m else
      let ts := #[iv.u] ++ iv.looks ++ #[iv.v]
      (ts.zip (ts.extract 1 ts.size)).foldl (fun m (s, t) => max m (t - s)) m

/-- The most intervals of a file. A scene that has more has no file. -/
def maxIntervals : Nat := 8192

/-- The time at which the last picture gives way to the first one, and the length of the cycle. A
scene that does not loop ends its only cycle with its last picture. A scene of no duration has a
still file and no cycle. -/
def webClock {K : Type} (s : Scene K) : Rat × Rat :=
  let d := s.dur
  if d ≤ 0 then (0, 0) else
  match s.loop with
  | some (.crossfade c) => (d + max c 0 / 2, d + max c 0)
  | some .cut | none => (d, d)

/-- The name under which a sampled part is listed: the object `owner` or, when it is in none, the id
of the mark whose key is the last of the path. -/
def sampledName (path owner : String) : String :=
  if !owner.isEmpty then owner
  else
    let key := ((path.splitOn "\n").getLast?).getD ""
    elementId ((key.splitOn "|").getD 1 key)

section Intervals

variable {K : Type} [Scalar K] [Approx K]

/-- The time in `[lo, hi]` at which the list of shapes stops being the one at `lo`, between two
times that are close to each other. -/
def switchTime (st : Stage K) (h : UInt64) : Nat → Rat → Rat → Write (Rat × Rat)
  | 0, lo, hi => return (lo, hi)
  | n + 1, lo, hi => do
    if hi - lo ≤ switchPrecision then return (lo, hi)
    let mid := (lo + hi) / 2
    if (← drawnAt st mid).shape == h then switchTime st h n mid hi
    else switchTime st h n lo mid

/-- How long the file shows the picture at the start of a clip when the picture a moment later looks
different (the tip of an arrow that starts to be drawn, a color that jumps), in a cycle of `cycle`
seconds: a player that stands at that time then shows the picture there. The jump that ends the rest
is before its time by `jumpLead`, and as long after the start of the clip. -/
def startRest (cycle : Rat) : Rat := 2 * jumpLead cycle

/-- True if a shape or a group of the first drawing appears or goes away at once: its opacity in the
second one differs by more than a half. -/
def Drawn.blinks (a b : Drawn) : Bool :=
  let opacity : Item → Float := fun
    | .leaf _ l => l.alpha
    | .knot _ g _ => g.opacity
  a.index.toList.any fun (path, i) =>
    (b.index[path]?).any fun j => (opacity i - opacity j).abs > 1 / 2

/-- The rest at the start of the span from `u` to `v` when it starts with a jump (`startRest`), and
the start and the left time of what follows. `ε` is the moment after the start. A shape that appears
or goes away within the rest counts as a jump at the start: its jump, which is written before its
time by `jumpLead`, would come before `u`. So it is with the joint of a trail whose point starts
slowly from a corner. -/
def restAt (st : Stage K) (u v ε : Rat) : Write (Array Interval × Rat × Rat) := do
  let rest := startRest (webClock st.scene).2
  if rest < v - u then
    let first ← drawnAt st u
    if !first.looksLike (← drawnAt st (u + ε)) || first.blinks (← drawnAt st (u + rest)) then
      return (#[{ u, v := u + rest, left := u, right := u, still := true }], u + rest, u + rest)
  return (#[], u, u + ε)

/-- The intervals of the span from `u` to `v` of the scene, in which a clip runs and none starts or
ends, found by the drawings at the start, at the times `looks` and at the end; `none` when the list
of shapes changes faster than the frames of a screen (`fasterThanFrames`). -/
def intervalsBy (st : Stage K) (u v : Rat) (looks : Array Rat) :
    Write (Option (Array Interval)) := do
  let ε := min moment ((v - u) / 16)
  let (out₀, start₀, left₀) ← restAt st u v ε
  let mut out := out₀
  let mut start := start₀
  let mut left := left₀
  let mut prev := u + ε
  let mut h := (← drawnAt st prev).shape
  let mut changes : Array Rat := #[]
  let interval := fun (start v left right : Rat) =>
    ({ u := start, v, left, right, looks := looks.filter fun t => left < t && t < right } :
      Interval)
  for t in looks ++ #[v - ε] do
    let h' := (← drawnAt st t).shape
    -- every change between the two times, one after the other
    while h' != h do
      let (a, b) ← switchTime st h 64 prev t
      changes := changes.push b
      if fasterThanFrames changes then return none
      if start < a then out := out.push (interval start a left a)
      start := max start a
      left := b
      prev := b
      h := (← drawnAt st b).shape
    prev := t
  return some (out.push (interval start v left (v - ε)))

/-- The intervals of the span from `u` to `v` of the scene, in which a clip runs and none starts or
ends, with the drawing taken at each frame (`frameTime`) alone. -/
def intervalsOfFrames (st : Stage K) (u v : Rat) : Write (Array Interval) := do
  let ε := min moment ((v - u) / 16)
  let n := max 1 ((v - u) / frameTime).ceil.toNat
  let (out₀, start₀, left₀) ← restAt st u v ε
  let mut out := out₀
  let mut now : Interval := { u := start₀, v, left := left₀, right := v - ε, frames := true }
  let mut h := (← drawnAt st left₀).shape
  for i in [1:n] do
    let t := u + (v - u) * (i : Rat) / (n : Rat)
    if t ≤ now.left then continue
    let h' := (← drawnAt st t).shape
    if h' == h then now := { now with looks := now.looks.push t }
    else
      out := out.push { now with v := t, right := t }
      now := { u := t, v, left := t, right := v - ε, frames := true }
      h := h'
  return out.push now

/-- The intervals of the span from `u` to `v` of the scene, in which no clip starts or ends; one, at
rest, when none runs and no trail fades. Where the list of shapes changes, it is followed more
closely, and where it changes faster than the frames of a screen, it is taken at each frame. -/
def intervalsOf (st : Stage K) (u v : Rat) : Write (Array Interval) := do
  let running := st.scene.cues.filter fun q => q.start ≤ u && v ≤ q.stop
  -- a trail that fades goes on after the clip that made it
  let fading := st.trails.any fun p => p.delays.any fun d =>
    0 < d && st.scene.cues.any fun q => q.start < v && u < q.stop + d
  if running.isEmpty && !fading then return #[{ u, v, left := u, right := u, still := true }]
  let gap := if running.any (Cue.opaque st.scene) then eventTime else lookGap
  -- a switch of shapes is looked at just before and just after
  let cuts := st.switches.filter fun b => u + 4 * moment < b && b + 4 * moment < v
  let withCuts := fun (looks : Array Rat) => if cuts.isEmpty then looks else
    (looks ++ cuts.flatMap fun b => #[b - moment, b]).qsort (· < ·)
  let some coarse ← intervalsBy st u v (withCuts (lookTimes gap u v)) | intervalsOfFrames st u v
  if (coarse.filter (!·.still)).size ≤ 1 + cuts.size then return coarse
  let fine ← intervalsBy st u v
    (withCuts (lookTimes (min gap (max (1 / 256) ((v - u) / 1024))) u v))
  match fine with
  | some ivs => return ivs
  | none => intervalsOfFrames st u v

/-- The objects of which one of the two drawings has a shape that the other has not. -/
def changedObjects (a b : Drawn) : List String :=
  let missing := fun (a b : Drawn) => a.index.toList.filterMap fun (p, i) =>
    match i with
    | .leaf .. => if b.index.contains p then none else some (ownerOf b p)
    | .knot .. => none
  (missing a b ++ missing b a).eraseDups
where
  /-- The object of the shape with the path `p`: the innermost group around it that is one. -/
  ownerOf (d : Drawn) (p : String) : String :=
    let keys := p.splitOn "\n"
    let around := (List.range keys.length).filterMap fun n =>
      match d.index[String.intercalate "\n" (keys.take (n + 1))]? with
      | some (.knot _ g _) => if g.object.isEmpty then none else some g.object
      | _ => none
    sampledName p (around.getLast?.getD "")

/-- The intervals of the cycle of the file. -/
def intervals (st : Stage K) : Write (Array Interval) := do
  let s := st.scene
  let d := st.prep.dur
  let (turn, cycle) := webClock s
  let mut out : Array Interval := #[]
  for (u, v) in spansOf st.times do
    if u < v then out := out ++ (← intervalsOf st u v)
    if out.size > maxIntervals then
      let last := out.extract (out.size - 2) out.size
      let names := changedObjects (← drawnAt st (last.getD 0 default).left)
        (← drawnAt st (last.getD 1 default).left)
      giveUp s!"{", ".intercalate names}: the shapes change too often, more than {maxIntervals} \
        times by {fmtNum (Exact.toFloat v) 4} s; let them change less often (a number with fewer \
        digits), or make two scenes"
    if (← get).problem.isSome then return out
  -- the last picture: until it gives way to the first one or, when the scene does not loop, from
  -- the end on, where a clip of no duration may still change it
  if d < turn || s.loop.isNone then
    out := out.push { u := d, v := turn, left := d, right := d, still := true }
  if turn < cycle then
    out := out.push { u := turn, v := cycle, left := 0, right := 0, still := true }
  return out

end Intervals

/-! ### Tracks over the cycle -/

/-- What all tracks of a file read. -/
structure Course (K : Type) where
  /-- The scene. -/
  stage : Stage K
  /-- The intervals of the cycle. -/
  ivs : Array Interval
  /-- The clips that have a rate. -/
  runs : List Run
  /-- For each interval, the ends of the pieces of rates that run on after it: the number of the
  interval after the end, the farthest end first, and the easings from the start of the interval to
  that end. One span of a track can go that far. -/
  ahead : Array (Array (Nat × List Easing)) := #[]
  /-- The times at which a clip or a piece of its rate starts or ends (`courseTimes`), those of the
  seam, and the ends of the rests before a jump at the start of a clip (`startRest`). The
  ends of the other intervals are times at which some object changes: they say nothing about the
  rest. -/
  times : Std.HashSet Rat := {}
  /-- The objects that a clip or a function changes. -/
  moved : List String := []
  /-- The times at which nothing but the list of shapes changes (`Stage.switches`). -/
  switches : Std.HashSet Rat := {}
  /-- The length of the cycle. -/
  cycle : Rat
  /-- Whether the file plays one cycle and stays at its end. -/
  once : Bool
  /-- The tolerance of a track of positions, in the pixels of the file. -/
  tol : Float
  /-- The decimals of a coordinate. -/
  decimals : Nat
  /-- For what an inset shows: its number and its box, from the center of the box. A shape outside
  the box is not written. -/
  window : Option (Nat × Box) := none
  /-- For what an inset with a moving camera shows: the name under which all that is sampled in it
  is listed. -/
  listed : Option String := none

/-- The intervals in which an item is shown, by their places. -/
abbrev Shown := Array Bool

section Tracks

variable {K : Type}

/-- The ends of the pieces of the rates `runs` for each of the intervals `ivs` (`Course.ahead`). -/
def aheadOf (ivs : Array Interval) (runs : List Run) :
    Array (Array (Nat × List Easing)) := Id.run do
  let mut starts : Std.HashMap Rat Nat := {}
  let mut ends : Std.HashMap Rat Nat := {}
  for i in [0:ivs.size] do
    let iv := ivs.getD i default
    if iv.u < iv.v then
      starts := starts.insertIfNew iv.u i
      ends := ends.insertIfNew iv.v (i + 1)
  let mut out : Array (Array (Nat × List Easing)) := ivs.map fun _ => #[]
  for r in runs do
    if r.dur ≤ 0 then continue
    let mut before : Rat := 0
    for k in r.rate.knots do
      let from_ := starts[r.start + r.dur * before]?
      let to := ends[r.start + r.dur * k.time]?
      before := k.time
      let (some i₀, some j) := (from_, to) | continue
      for i in [i₀:j - 1] do
        let at_ := ((ivs.getD i default).u - r.start) / r.dur
        let es := (rateEasing? r.rate at_ k.time).toList
        out := out.modify i fun xs => match xs.findIdx? (·.1 == j) with
          | some n => xs.modify n fun (j, fs) => (j, fs ++ es.filter fun e =>
              !fs.any fun f => Smil.splineText f == Smil.splineText e)
          | none => xs.push (j, es)
  return out.map fun xs => xs.qsort fun a b => a.1 > b.1

/-- True if `shown` has all intervals from `i` to before `j`. -/
def allShown (shown : Shown) (i j : Nat) : Bool :=
  (List.range (j - i)).all fun k => shown.getD (i + k) false

/-- The one span of the quantity `get` over the intervals from `i` to before `j`: held, linear or
with one of the easings `es`, whichever is the quantity at every look; `none` when none is. -/
def Course.whole? (c : Course K) (tol : Float) (get : Rat → Write (Option Vec)) (i j : Nat)
    (es : List Easing) : Write (Option Span) := do
  let first := c.ivs.getD i default
  let last := c.ivs.getD (j - 1) default
  let some a ← get first.left | return none
  let some b ← get last.right | return none
  let len := last.v - first.u
  let holds := fun (tol : Float) (form : Float → Vec) => do
    for k in [i:j] do
      let iv := c.ivs.getD k default
      for t in (if iv.still then #[iv.left] else #[iv.left] ++ iv.looks ++ #[iv.right]) do
        let some x ← get t | return false
        if !Vec.near tol (form (Exact.toFloat ((t - first.u) / len))) x then return false
    return true
  if Vec.near (tol / 2) a b then
    if ← holds (tol / 2) fun _ => a then
      return some ⟨first.u, last.v, some a, some a, .linear, false⟩
  for e in Easing.linear :: es do
    if ← holds tol fun f => Vec.lerp a b (e.eval f) then
      return some ⟨first.u, last.v, some a, some b, e, false⟩
  return none

/-- The end of the run of intervals from `i` on, at most to before `hi`, in which an item that `shown`
has goes on where nothing but the list of shapes changes: `joins` tells whether the quantity in
question is one before and after the start of an interval. -/
def Course.runEnd (c : Course K) (shown : Shown) (i hi : Nat) (joins : Rat → Rat → Write Bool) :
    Write Nat := do
  let mut j := i + 1
  for k in [i + 1:hi] do
    let (before, iv) := (c.ivs.getD (k - 1) default, c.ivs.getD k default)
    if iv.still || !c.switches.contains iv.left || !shown.getD k false then break
    if !(← joins before.right iv.left) then break
    j := k + 1
  return j

/-- The looks of the intervals from `i` to before `j`, with the ends of all but the last. -/
def Course.looksOver (c : Course K) (i j : Nat) : Array Rat :=
  (Array.range (j - i)).flatMap fun k =>
    let iv := c.ivs.getD (i + k) default
    if i + k + 1 < j then iv.looks.push iv.right else iv.looks

/-- The spans of a quantity over the intervals from `lo` to before `hi`: in the intervals that
`shown` has, one span as far as one form goes, else the fit of `get` in the interval; no value in
the others. -/
def Course.trackOn (c : Course K) (shown : Shown) (tol : Float) (get : Rat → Write (Option Vec))
    (lo hi : Nat) : Write (Array Span) := do
  let mut out : Array Span := #[]
  let mut next := lo
  for i in [lo:hi] do
    if i < next then continue
    next := i + 1
    let iv := c.ivs.getD i default
    if !shown.getD i false then
      out := out.push ⟨iv.u, iv.v, none, none, .linear, false⟩
      continue
    if iv.still then
      let x ← get iv.left
      out := out.push ⟨iv.u, iv.v, x, x, .linear, false⟩
      continue
    let mut found : Option Span := none
    if iv.frames then
      -- the frames as far as they go on
      while next < hi && (c.ivs.getD next default).frames && shown.getD next false &&
          (c.ivs.getD (next - 1) default).v == (c.ivs.getD next default).u do
        next := next + 1
    let framesEnd := next
    for (j, es) in c.ahead.getD i #[] do
      if found.isNone && j ≤ hi && allShown shown i j then
        if let some s ← c.whole? tol get i j es then
          found := some s
          next := j
    match found with
    | some s => out := out.push s
    | none =>
      if iv.frames then
        let run := c.ivs.extract i framesEnd
        let last := run.back?.getD iv
        let times := (run.flatMap fun iv => #[(iv.u, iv.left)] ++ iv.looks.map fun t => (t, t)).push
          (last.v, last.right)
        let frames ← times.mapM fun (t, at_) => return (t, ← get at_)
        out := out ++ (← fitFrames get tol c.runs frames 64 0 (frames.size - 1))
      else
        let j ← c.runEnd shown i hi fun s t => do
          return match ← get s, ← get t with
            | some x, some y => Vec.near (tol / 2) x y
            | _, _ => false
        next := j
        let last := c.ivs.getD (j - 1) default
        out := out ++ (← fit get tol c.runs 24 iv.u last.v iv.left last.right (c.looksOver i j))
  return settle (tol / 2) out

/-- The spans of a quantity over the cycle. -/
def Course.track (c : Course K) (shown : Shown) (tol : Float) (get : Rat → Write (Option Vec)) :
    Write (Array Span) := c.trackOn shown tol get 0 c.ivs.size

/-- True if the two spans are straight pieces of one line. -/
def Span.goesOn (s s' : Span) : Bool :=
  match s.x0, s.x1, s'.x0, s'.x1 with
  | some a, some b, some b', some d =>
    s.t0 < s.t1 && s'.t0 < s'.t1 && Smil.splineText s.ease == Smil.splineText s'.ease &&
      Vec.near 1e-9 b b' &&
        Vec.near 1e-6 b (Vec.lerp a d (Exact.toFloat ((s.t1 - s.t0) / (s'.t1 - s.t0))))
  | _, _, _, _ => false

/-- True if the spans follow a quantity that no form gives: an easing made for it, or a key frame at
a time that no clip gives, with a straight piece that changes and does not go on, or a jump at
it. -/
def Course.follows (c : Course K) (spans : Array Span) : Bool :=
  let far := fun (x y : Option Vec) => match x, y with
    | some a, some b => !Vec.near 1e-9 a b
    | _, _ => false
  let inside := fun (t : Rat) => !c.times.contains t
  spans.any (fun s => s.fitted && far s.x0 s.x1) ||
    (spans.zip (spans.extract 1 spans.size)).any fun (s, s') => inside s.t1 && !s.goesOn s' &&
    (far s.x1 s'.x0 || [s, s'].any fun s => far s.x0 s.x1 && match s.ease with
      | .linear => true
      | _ => false)

/-- The attribute `name` of the element `tag` with the values of `spans`: its attribute, and its
animation when it changes. -/
def Course.attribute (c : Course K) (name : String) (spans : Array Span) (write : Vec → String) :
    (String × String) × Array Node :=
  let k := keyFrames (jumpLead c.cycle) write spans
  match k.const? with
  | some v => ((name, v), #[])
  | none => ((name, k.first), #[k.animate c.cycle c.once "animate" #[("attributeName", name)]])

/-- The nodes in a group with the transformation `kind` whose values are `spans`; the nodes as they
are when the values are all `rest`. -/
def Course.carry (c : Course K) (kind : String) (rest : String → Bool) (spans : Array Span)
    (write : Vec → String) (nodes : Array Node) : Array Node :=
  let k := keyFrames (jumpLead c.cycle) write spans
  if k.keys.isEmpty || (k.const?.map rest).getD false then nodes
  else
    #[el "g" #[] (#[k.animate c.cycle c.once "animateTransform"
      #[("attributeName", "transform"), ("type", kind)]] ++ nodes)]

end Tracks

/-! ### Colors -/

/-- The name of the color among the roles of the themes, or `mix`. -/
def Hue.role (o : WebOptions) (c : Hue) : String :=
  let is := fun (r : Role) => o.light.color r == c.light && o.dark.color r == c.dark
  let n := max o.light.accents.size o.light.series.size
  let roles := [("page", Role.page), ("ink", .ink), ("faint", .faint)] ++
    (List.range n).map (fun k => (s!"accent{k}", Role.accent k)) ++
    (List.range n).map (fun k => (s!"series{k}", Role.series k)) ++
    o.light.named.map fun (m, _) => (safeToken m, Role.named m)
  ((roles.find? fun (_, r) => is r).map (·.1)).getD "mix"

/-- The attributes that paint the property `prop` (`fill`, `stroke`, `stop-color`) in the color. -/
def paintHue (o : WebOptions) (prop : String) (c : Hue) : Write (Array (String × String)) := do
  let hex := fun (x : Rgba) => (x.rgbHex.drop 1).toString ++
    (if x.a == 255 then "" else s!"-{x.a}")
  let name := s!"pilean-{prop}-{c.role o}-{hex c.light}-{hex c.dark}"
  modify fun w =>
    if w.hues.contains name then w
    else { w with hues := w.hues.insert name (prop, c), names := w.names.push name }
  return #[("class", name)] ++ hueAttrs prop c.light
where
  /-- The attributes of one color. -/
  hueAttrs (prop : String) (x : Rgba) : Array (String × String) :=
    #[(prop, x.rgbHex)] ++ if x.a == 255 then #[] else
      #[(if prop == "stop-color" then "stop-opacity" else prop ++ "-opacity",
        fmtNum (x.a.toNat.toFloat / 255) 3)]

/-- The declarations that paint the property `prop` in the color `x`. -/
def declare (prop : String) (x : Rgba) : String :=
  ";".intercalate ((paintHue.hueAttrs prop x).toList.map fun (k, v) => k ++ ":" ++ v)

/-! ### Shapes -/

/-- The outline with the commands of `o` and the points `ps`. -/
def withPoints (o : Outline) (ps : Array Point) : Outline := Id.run do
  let mut i := 0
  let mut out : Array OutlineCmd := #[]
  let p := fun (k : Nat) => ps.getD k ⟨0, 0⟩
  for c in o.cmds do
    match c with
    | .move _ => out := out.push (.move (p i)); i := i + 1
    | .line _ => out := out.push (.line (p i)); i := i + 1
    | .quad .. => out := out.push (.quad (p i) (p (i + 1))); i := i + 2
    | .cubic .. => out := out.push (.cubic (p i) (p (i + 1)) (p (i + 2))); i := i + 3
    | .close => out := out.push .close
  return ⟨out⟩

/-- The points as numbers. -/
def vecOf (ps : Array Point) : Vec := ps.flatMap fun p => #[p.x, p.y]

/-- The numbers as points. -/
def pointsOfVec (v : Vec) : Array Point :=
  (Array.range (v.size / 2)).map fun i => ⟨v.getD (2 * i) 0, v.getD (2 * i + 1) 0⟩

/-- The mean of the points. -/
def meanPoint (ps : Array Point) : Point :=
  let n := max 1 ps.size.toFloat
  let s := ps.foldl (· + ·) ⟨0, 0⟩
  ⟨s.x / n, s.y / n⟩

/-- The point turned about the origin by the angle whose cosine and sine are `r`. -/
def spinBy (r : Point) (p : Point) : Point := ⟨r.x * p.x - r.y * p.y, r.y * p.x + r.x * p.y⟩

/-- The direction of the angle `a`, in radians. -/
def direction (a : Float) : Point := ⟨a.cos, a.sin⟩

/-- Half a turn, in radians. -/
def halfTurn : Float := 3.141592653589793

/-- The attributes of a line but for what varies. -/
def penAttrs (p : Pen) : Array (String × String) :=
  (if p.cap != "butt" then #[("stroke-linecap", p.cap)] else #[]) ++
    (if p.join != "miter" then #[("stroke-linejoin", p.join)] else #[]) ++
    #[("stroke-miterlimit", fmtNum p.miter)]

/-- The next id of a definition. -/
def freshId (o : WebOptions) : Write String :=
  modifyGet fun w => (s!"{safeToken o.idPrefix}-{w.next}", { w with next := w.next + 1 })

/-- The definition added. -/
def define (n : Node) : Write Unit := modify fun w => { w with defs := w.defs.push n }

/-- A gradient whose stops have the colors `hues` and the places `offsets` (each an attribute with
its animation), with the attributes `geometry` and the animations `anims` of them; its id. -/
def gradientDef (o : WebOptions) (radial : Bool) (hues : Array Hue)
    (offsets : Array ((String × String) × Array Node)) (geometry : Array (String × String))
    (anims : Array Node) : Write String := do
  let id ← freshId o
  let mut nodes : Array Node := #[]
  for (c, at_, moves) in hues.zip offsets do
    nodes := nodes.push (el "stop" (#[at_] ++ (← paintHue o "stop-color" c)) moves)
  define (el (if radial then "radialGradient" else "linearGradient")
    (#[("id", id), ("gradientUnits", "userSpaceOnUse")] ++ geometry) (anims ++ nodes))
  return id

/-- The attributes of a gradient and how each is read from its two points. -/
def gradientGeometry (radial : Bool) : Array (String × (Point → Point → Float)) :=
  if radial then #[("cx", fun a _ => a.x), ("cy", fun a _ => a.y), ("r", fun a b => (b - a).norm)]
  else #[("x1", fun a _ => a.x), ("y1", fun a _ => a.y), ("x2", fun _ b => b.x),
    ("y2", fun _ b => b.y)]

/-- The group of the attribute `clip-path` for the outline whose path data are `d` (with its
animation). -/
def clipDef (o : WebOptions) (d : (String × String) × Array Node) (rule : Raster.FillRule) :
    Write (Array (String × String)) := do
  let id ← freshId o
  define (el "clipPath" #[("id", id)] #[el "path" (#[d.1] ++
    (if rule == .evenOdd then #[("clip-rule", "evenodd")] else #[])) d.2])
  return #[("clip-path", s!"url(#{id})")]

/-! ### The motion of a shape -/

/-- The motion of a shape: its outline at a time is `shape`, turned by `turn` about its center, then
moved by `shift`. -/
structure Motion where
  /-- The shifts, in pixels. -/
  shift : Array Span := #[]
  /-- The turns: the angle in degrees and the center. -/
  turn : Array Span := #[]
  /-- The points of the outline, and then those of its gradient. -/
  shape : Array Span := #[]
  /-- For a shape that stays upright while its object turns: its own center, about which it turns
  back by the same angle. -/
  upright : Option Point := none

/-- The center of the turn of a motion in an interval, from samples: the direction `r` of the
angle, the shift `m` that a turn about the origin would leave, and the progress `f` of the angle.
It is the center for which the shift that is left is constant, or, if there is none, for which it
is proportional to the progress; `none` when there is neither. -/
def turnCenter? (tol : Float) (xs : Array (Point × Point × Float)) : Option Point :=
  let n := max 1 xs.size.toFloat
  let mean := fun (g : Point × Point × Float → Point) => meanPoint (xs.map g)
  -- the best center when what is left of `r` and `m` after a regression on `f` cancels
  let solve := fun (slope : Bool) => Id.run do
    let r₀ := mean (·.1)
    let m₀ := mean (·.2.1)
    let f₀ := xs.foldl (fun a x => a + x.2.2) 0 / n
    let ff := xs.foldl (fun a x => a + (x.2.2 - f₀) * (x.2.2 - f₀)) 0
    let along := fun (g : Point × Point × Float → Point) (g₀ : Point) =>
      if !slope || ff < 1e-12 then (⟨0, 0⟩ : Point)
      else (1 / ff) * xs.foldl (fun a x => a + ((x.2.2 - f₀) * (g x - g₀))) ⟨0, 0⟩
    let rs := along (·.1) r₀
    let ms := along (·.2.1) m₀
    let mut num : Point := ⟨0, 0⟩
    let mut den : Float := 0
    let mut rest : Array (Point × Point) := #[]
    for x in xs do
      let r := x.1 - r₀ - ((x.2.2 - f₀) * rs)
      let m := x.2.1 - m₀ - ((x.2.2 - f₀) * ms)
      num := num + ⟨r.x * m.x + r.y * m.y, r.x * m.y - r.y * m.x⟩
      den := den + r.x * r.x + r.y * r.y
      rest := rest.push (r, m)
    let k : Point := if den < 1e-12 then ⟨0, 0⟩ else ⟨-num.x / den, -num.y / den⟩
    let off := rest.foldl (fun a (r, m) => max a (m + spinBy r k).norm) 0
    return (k, off)
  let (k, off) := solve false
  let (k', off') := solve true
  let far := fun (p : Point) => !p.isFinite || p.norm > 1e5
  let r := fun (x : Float) => (x * 10000).round / 10000
  if off ≤ tol && !far k then some ⟨r k.x, r k.y⟩
  else if off' ≤ tol && !far k' then some ⟨r k'.x, r k'.y⟩
  else none

section Moves

variable {K : Type} [Scalar K] [Approx K]

/-- The points of a shape and of its gradient. -/
def Leaf.points (l : Leaf) : Array Point := pointsOf l.outline ++ l.anchors

/-- The times at which the motion of a shape is looked at, by interval. -/
def Course.samples (c : Course K) (shown : Shown) : Array (Nat × Rat) :=
  (Array.range c.ivs.size).flatMap fun i =>
    let iv := c.ivs.getD i default
    if !shown.getD i false then #[]
    else if iv.still then #[(i, iv.left)]
    else (#[iv.left] ++ iv.looks ++ #[iv.right]).map (i, ·)

/-- The number that `a` is, changed by whole turns to be the nearest to `b` (in radians). -/
def nearestTurn (a b : Float) : Float := a + 2 * halfTurn * ((b - a) / (2 * halfTurn)).round

/-- An angle at a time, with its speed there, in radians and radians per second. -/
structure Heading where
  /-- The time. -/
  time : Rat
  /-- The angle, with its whole turns. -/
  angle : Float
  /-- The speed. -/
  speed : Float
  deriving Inhabited

/-- The time over which the speed of a turn is measured. A turn is followed when it is less than
half a turn in this time: up to 32768 turns a second. -/
def speedTime : Rat := 1 / 65536

/-- The angle at the time `t`, of which `a` is known up to whole turns, from the headings `hs`: the
one nearest to where the heading before `t` leads. -/
def angleFrom (hs : Array Heading) (t : Rat) (a : Float) : Float := Id.run do
  let mut lo := 0
  let mut hi := hs.size
  for _ in [0:64] do
    if hi ≤ lo + 1 then break
    let mid := (lo + hi) / 2
    if (hs.getD mid default).time ≤ t then lo := mid else hi := mid
  let h := hs.getD lo default
  -- the heading after `t` is as good, and nearer in the second half of the step
  let h' := hs.getD hi h
  let h := if h'.time - t < t - h.time then h' else h
  return nearestTurn a (h.angle + h.speed * Exact.toFloat (t - h.time))

/-- The speed of the angle `seen` at the time `t`, measured between the times `start` and `stop`:
over a step after `t` or before it that gives the speed that a sixteenth of it gives. A jump of the
angle gives two speeds, and it lies on one side of `t` or is out of the smaller steps, so a jump is
not taken for a speed. `none` for no such step, and for more than half a turn in `speedTime`. -/
def speedAt (seen : Rat → Write Float) (start stop t : Rat) : Write (Option Float) := do
  let a ← seen t
  for k in [0:3] do
    let step := speedTime / 16 ^ k
    for d in [step, -step] do
      if start ≤ t + d && t + d < stop then
        let far := nearestTurn (← seen (t + d)) a - a
        let near := nearestTurn (← seen (t + d / 16)) a - a
        if (far - 16 * near).abs ≤ halfTurn / 32 then
          let v := far / Exact.toFloat d
          return if v.abs * Exact.toFloat speedTime ≤ halfTurn then some v else none
  return none

/-- The heading at the time `t` to which the heading `h` leads, from the angles `seen` that the
drawings have, known up to whole turns, and whether it is sure. Between two times the turn is what
its speeds at both give, and the change of the speed says how far that may be off: the heading is
sure when that is at most an eighth of a turn and the angle that is seen is as near to it. `v` is
the speed at `t`. -/
def headingWith (seen : Rat → Write Float) (h : Heading) (t : Rat) (v : Float) :
    Write (Heading × Bool) := do
  let len := Exact.toFloat (t - h.time)
  let led := h.angle + len * (h.speed + v) / 2
  let a := nearestTurn (← seen t) led
  let eighth := halfTurn / 4
  return (⟨t, a, v⟩, len * (v - h.speed).abs / 2 ≤ eighth && (a - led).abs ≤ eighth)

/-- The headings of the shape `name` after the heading `h` up to the time `t`, in the interval from
`start` to `stop`. A step whose end is not sure (`headingWith`) is halved. A step that stays so down
to `switchPrecision` is a jump of the angle, when the angle has a speed at both of its ends
(`speedAt`) and the two fit together over the step; else the shape cannot be followed. At an end of
the interval the angle needs no speed: an arrow can shrink to a point there, without a direction. -/
def headingsTo (name : String) (seen : Rat → Write Float) (start stop : Rat) :
    (depth : Nat) → (h : Heading) → (t : Rat) → Write (Array Heading)
  | 0, h, _ => return #[h]
  | depth + 1, h, t => do
    let t' := if t + speedTime < stop then t + speedTime else t - speedTime
    let a ← seen t
    let (next, sure) ← headingWith seen h t
      ((nearestTurn (← seen t') a - a) / Exact.toFloat (t' - t))
    if sure then return #[next]
    if t - h.time ≤ switchPrecision then
      let v? ← speedAt seen start stop h.time
      let w? ← speedAt seen start stop t
      let v? := if h.time ≤ start then v?.or w? else v?
      let w? := if stop ≤ t then w?.or v? else w?
      if let (some v, some w) := (v?, w?) then
        if Exact.toFloat (t - h.time) * (v - w).abs / 2 ≤ halfTurn / 4 then
          return #[(← headingWith seen { h with speed := v } t w).1]
      giveUp s!"{name}: a turn at {fmtNum (Exact.toFloat t) 4} s is too fast to follow; it needs a \
        longer clip or fewer turns"
      return #[next]
    let before ← headingsTo name seen start stop depth h ((h.time + t) / 2)
    return before ++ (← headingsTo name seen start stop depth (before.back?.getD h) t)

/-- The headings of the shape `name` at every look, from the angles `seen` of its drawings. -/
def Course.headings (c : Course K) (name : String) (shown : Shown) (seen : Rat → Write Float) :
    Write (Array Heading) := do
  let mut out : Array Heading := #[]
  for i in [0:c.ivs.size] do
    let iv := c.ivs.getD i default
    if !shown.getD i false then continue
    -- the angle goes on from the one at the end of the interval before
    let a := nearestTurn (← seen iv.left) ((out.back?.map (·.angle)).getD 0)
    if iv.still || iv.right ≤ iv.left + 2 * speedTime then
      out := out.push ⟨iv.left, a, 0⟩
      continue
    let v := (nearestTurn (← seen (iv.left + speedTime)) a - a) / Exact.toFloat speedTime
    out := out.push ⟨iv.left, a, v⟩
    if iv.frames then
      for t in iv.looks do
        let a ← seen t
        let v := (nearestTurn (← seen (t + speedTime)) a - a) / Exact.toFloat speedTime
        out := out.push (← headingWith seen (out.back?.getD default) t v).1
      continue
    for t in iv.looks ++ #[iv.right] do
      if (← get).problem.isNone then
        out := out ++ (← headingsTo name seen iv.left iv.right 40 (out.back?.getD default) t)
  return out

/-- The motion of the shape with the path `path` of the object `name`. -/
def Course.motion (c : Course K) (path name : String) (shown : Shown) : Write Motion := do
  let st := c.stage
  let times := c.samples shown
  let mut leaves : Array (Nat × Rat × Leaf) := #[]
  for (i, t) in times do
    if let some l ← leafAt st path t then leaves := leaves.push (i, t, l)
  let some (_, _, l₀) := leaves[0]? | return {}
  let n := (pointsOf l₀.outline).size
  let center := fun (l : Leaf) => meanPoint (pointsOf l.outline)
  let ps₀ := l₀.points
  let m₀ := center l₀
  let tol := c.tol
  -- the shape seen from its own center
  let own := fun (l : Leaf) => let m := center l; l.points.map (· - m)
  let own₀ := own l₀
  let nearOwn := fun (r : Point) (l : Leaf) =>
    let ps := own l
    ps.size == own₀.size && (List.range ps.size).all fun i =>
      let d := ps.getD i default - spinBy r (own₀.getD i default)
      d.x.abs ≤ tol / 2 && d.y.abs ≤ tol / 2
  let rests := leaves.all fun (_, _, l) => (l.points.zip ps₀).all fun (p, q) =>
    (p.x - q.x).abs ≤ tol / 2 && (p.y - q.y).abs ≤ tol / 2
  let whole := fun (v : Vec) => c.ivs.map fun iv =>
    (⟨iv.u, iv.v, some v, some v, .linear, false⟩ : Span)
  if rests then return { shape := whole (vecOf ps₀) }
  let shiftOnly := leaves.all fun (_, _, l) => nearOwn ⟨1, 0⟩ l
  -- the angle by which the shape is turned from its first drawing, as the scene has it
  let named := fun (l : Leaf) => -2 * halfTurn * (l.turned - l₀.turned)
  let turns := leaves.any fun (_, _, l) => (named l).abs > 1e-9
  -- the angle as the drawing has it
  let seen := fun (l : Leaf) =>
    let (x, y) := ((own l).zip own₀).foldl (init := ((0 : Float), (0 : Float)))
      fun (x, y) (p, q) => (x + q.x * p.x + q.y * p.y, y + q.x * p.y - q.y * p.x)
    if x.abs + y.abs < 1e-9 then 0 else Float.atan2 y x
  let rigid := !shiftOnly && !turns && l₀.anchors.isEmpty &&
    leaves.all fun (_, _, l) => nearOwn (direction (seen l)) l
  let table ← if !rigid then pure #[] else c.headings name shown fun t => do
    return ((← leafAt st path t).map seen).getD 0
  let angle := fun (t : Rat) (l : Leaf) =>
    if turns then named l else if rigid then angleFrom table t (seen l) else 0
  -- the groups of intervals with one center: those of one turn, and those between turns, which
  -- keep the center before them
  let looked := (Array.range c.ivs.size).map fun i =>
    (leaves.filter (·.1 == i)).map fun (_, t, l) => (angle t l, l)
  let centerOver := fun (i j : Nat) =>
    let xs := (looked.extract i j).flatten
    let a := (xs[0]?.map (·.1)).getD 0
    let b := (xs.back?.map (·.1)).getD 0
    let top := xs.foldl (fun m (x, _) => if (x - a).abs > m.abs then x - a else m) (b - a)
    turnCenter? (tol / 4) (xs.map fun (x, l) =>
      let r := direction x
      (r, center l - spinBy r m₀, (x - a) / top))
  let varies := looked.map fun xs =>
    let a := (xs[0]?.map (·.1)).getD 0
    xs.any fun (x, _) => (x - a).abs > 1e-9
  let mut groups : Array (Nat × Nat × Option Point) := #[]
  let mut next := 0
  for i in [0:c.ivs.size] do
    if i < next then continue
    next := i + 1
    if varies.getD i false then
      let mut found : Option Point := none
      for (j, _) in c.ahead.getD i #[] do
        if found.isNone && allShown shown i j then
          if let some k := centerOver i j then
            found := some k
            next := j
      if found.isNone then
        let j ← c.runEnd shown i c.ivs.size fun _ _ => return true
        if i + 1 < j then
          if let some k := centerOver i j then
            found := some k
            next := j
      let k := (found.or (centerOver i (i + 1))).getD ⟨0, 0⟩
      -- one center for the turns about one point: the centers are known up to rounding
      let k := ((groups.filterMap (·.2.2)).find? fun k' => (k - k').norm < 0.001).getD k
      groups := groups.push (i, next, some k)
    else match groups.back? with
      | some (i₀, _, none) => groups := groups.pop.push (i₀, i + 1, none)
      | _ => groups := groups.push (i, i + 1, none)
  let ivs := c.ivs
  let shiftFor := fun (k : Point) (t : Rat) (l : Leaf) =>
    let r := direction (angle t l)
    center l - spinBy r m₀ + spinBy r k - k
  let shapeOf := fun (t : Rat) (l : Leaf) =>
    let a := angle t l
    let r := direction (-a)
    let m := center l
    vecOf (l.points.map fun p => m₀ + spinBy r (p - m))
  let get := fun (f : Rat → Leaf → Vec) (t : Rat) => do
    return (← leafAt st path t).map (f t)
  let turning := turns || rigid
  let slid ← if shiftOnly then c.track shown tol (get fun _ l => vecOf #[center l - m₀])
    else pure #[]
  if !turning && !shiftOnly then
    -- the outline as it is, or seen from its center when that takes fewer key frames
    let plain ← c.track shown tol (get fun _ l => vecOf l.points)
    if plain.size ≤ 2 * ivs.size + 8 then return { shape := plain }
    let shape ← c.track shown tol (get shapeOf)
    let shift ← c.track shown tol (get fun _ l => vecOf #[center l - m₀])
    if shape.size * (2 * n + 8) + shift.size * 10 < plain.size * (2 * n + 8) then
      return { shape, shift }
    return { shape := plain }
  let shape ← if shiftOnly || rigid then pure (whole (vecOf ps₀))
    else c.track shown tol (get shapeOf)
  if !turning then return { shape, shift := slid }
  -- the turn and the shift, group by group, since their center is the group's
  let mut turn : Array Span := #[]
  let mut shift : Array Span := #[]
  let mut last := ((groups.findSome? (·.2.2)).getD ⟨0, 0⟩)
  for (i, j, center?) in groups do
    let k := center?.getD last
    last := k
    let reach := max 1 (ps₀.foldl (fun a p => max a (p - k).norm) 0)
    let mut a ← c.trackOn shown tol (get fun t l => #[angle t l * reach]) i j
    let mut moved ← c.trackOn shown tol (get fun t l => vecOf #[shiftFor k t l]) i j
    -- the shift belongs to the angle: when it has a change that the looks at the angle missed, the
    -- two are followed as one quantity
    let missed ← moved.anyM fun s => do
      if s.t1 - s.t0 ≤ minSpan || s.x0.isNone then return false
      let t := (s.t0 + s.t1) / 2
      let some l ← leafAt st path t | return false
      let some b := a.find? fun s => s.t0 < t && t < s.t1 | return false
      let written := Vec.lerp (b.x0.getD #[]) (b.x1.getD #[]) (b.ease.eval
        (Exact.toFloat ((t - b.t0) / (b.t1 - b.t0))))
      return (written.getD 0 0 - angle t l * reach).abs > 4 * tol
    if missed then
      let both ← c.trackOn shown tol (get fun t l => #[angle t l * reach] ++
        vecOf #[shiftFor k t l]) i j
      let part := fun (f : Vec → Vec) => both.map fun s =>
        { s with x0 := s.x0.map f, x1 := s.x1.map f }
      a := part (·.extract 0 1)
      moved := part (·.extract 1 3)
    let turned := a.map fun s =>
      let f := fun (x : Vec) => (#[x.getD 0 0 / reach * 180 / halfTurn, k.x, k.y] : Vec)
      { s with x0 := s.x0.map f, x1 := s.x1.map f }
    let near := fun (x y : Vec) => x.getD 1 0 == k.x && x.getD 2 0 == k.y && y.getD 1 0 == k.x &&
      y.getD 2 0 == k.y && (x.getD 0 0 - y.getD 0 0).abs * halfTurn / 180 * reach ≤ tol / 2
    turn := joinEnds near (turn ++ turned)
    shift := shift ++ moved
  shift := settle (tol / 2) shift
  if shiftOnly then
    if slid.size ≤ turn.size + shift.size then return { shape, shift := slid }
    return { shape, turn, shift, upright := some m₀ }
  return { shape, turn, shift }

end Moves

/-! ### The colors of a shape -/

/-- The colors of a shape: one, or those of the stops of its gradient. -/
abbrev Hues := Array Hue

/-- A stretch of time in which a shape goes from the colors `a` to the colors `b`: the spans of the
fraction of the way. -/
structure Fade where
  /-- The colors at the start. -/
  a : Hues
  /-- The colors at the end. -/
  b : Hues
  /-- The start. -/
  t0 : Rat
  /-- The end. -/
  t1 : Rat
  /-- The fraction; empty for no change. -/
  spans : Array Span := #[]
  deriving Inhabited

/-- The fraction of the way from `a` to `b` at which the colors are nearest to `x`, and their
distance from it in levels of a channel. -/
def Hues.fraction (a b x : Hues) : Float × Float :=
  let (va, vb, vx) := (a.flatMap Hue.channels, b.flatMap Hue.channels, x.flatMap Hue.channels)
  let d := (va.zip vb).map fun (p, q) => q - p
  let den := d.foldl (fun s y => s + y * y) 0
  let f := if den == 0 then 0 else
    max 0 (min 1 (((vx.zip va).zip d).foldl (fun s ((p, q), y) => s + (p - q) * y) 0 / den))
  (f, ((Vec.lerp va vb f).zip vx).foldl (fun m (p, q) => max m (p - q).abs) 0)

/-- True if the colors are the same to within one level, since the channels are whole numbers. -/
def Hues.same (a b : Hues) : Bool := (Hues.fraction a a b).2 ≤ 1

/-- The tolerance of the fraction of the way from `a` to `b`. -/
def Hues.tolerance (a b : Hues) : Float :=
  let range := ((a.flatMap Hue.channels).zip (b.flatMap Hue.channels)).foldl
    (fun m (p, q) => max m (p - q).abs) 1
  max 0.004 (1.5 / range)

/-- The fade with its ends made its two colors. -/
def Fade.closed (f : Fade) : Fade :=
  let last := f.spans.size - 1
  { f with spans := f.spans.mapIdx fun i s =>
      let s := if i == 0 then { s with x0 := some #[0] } else s
      if i == last then { s with x1 := some #[1] } else s }

/-- The box of an inset as an outline, from its lower left corner. -/
def paneBox (p : PanePlan) : Outline :=
  Outline.rect p.box.x0 p.box.y1 p.box.width (-p.box.height)

section Paints

variable {K : Type} [Scalar K] [Approx K]

/-- The colors of the shape with the path `path` at the time `t`. -/
def huesAt (st : Stage K) (path : String) (t : Rat) : Write (Option Hues) := do
  return (← leafAt st path t).map (·.coat.hues)

/-- The fades of a shape in an interval: one when its colors go straight from the first to the
last, else those of the two halves, at most `depth` cuts deep. -/
def fadesIn (c : Course K) (path : String) :
    (depth : Nat) → (u v left right : Rat) → (looks : Array Rat) → Write (Array Fade)
  | depth, u, v, left, right, looks => do
    let get := huesAt c.stage path
    let some a ← get left | return #[]
    let some b ← get right | return #[]
    let mut inner : Array Hues := #[]
    for t in if looks.size < 7 then innerTimes u v ++ looks else looks do
      if left < t && t < right then
        if let some x ← get t then inner := inner.push x
    if inner.all (Hues.same a) && Hues.same a b then return #[⟨a, a, u, v, #[]⟩]
    let mid := (u + v) / 2
    match depth, inner.all fun x => (Hues.fraction a b x).2 ≤ 1.5 with
    | depth + 1, false =>
      return (← fadesIn c path depth u mid left mid (looks.filter (· < mid))) ++
        (← fadesIn c path depth mid v mid right (looks.filter (mid < ·)))
    | _, _ =>
      let spans ← fit (fun t => do return (← get t).map fun x => #[(Hues.fraction a b x).1])
        (Hues.tolerance a b) c.runs 8 u v left right looks
      return #[Fade.closed ⟨a, b, u, v, spans⟩]

/-- The fade of a shape over the intervals from `i` to before `j`, when it is one form. -/
def Course.fade? (c : Course K) (path : String) (i j : Nat) (es : List Easing) :
    Write (Option Fade) := do
  let get := huesAt c.stage path
  let first := c.ivs.getD i default
  let last := c.ivs.getD (j - 1) default
  let some a ← get first.left | return none
  let some b ← get last.right | return none
  let one ← c.whole? (Hues.tolerance a b) (fun t => do
    return (← get t).bind fun x =>
      let (f, off) := Hues.fraction a b x
      if off ≤ 1.5 then some #[f] else none) i j es
  return one.map fun s =>
    if Hues.same a b then ⟨a, a, first.u, last.v, #[]⟩
    else Fade.closed ⟨a, b, first.u, last.v, #[s]⟩

/-- The colors of a shape, in the order in which it takes them, each with the spans of the opacity
of its copy: a copy is over the ones before it, appears as the shape goes to its colors, and is
hidden when the next one covers it. The last value is true if the colors are sampled. -/
def Course.copies (c : Course K) (path : String) (shown : Shown) :
    Write (Array (Hues × Array Span) × Bool) := do
  let mut fades : Array Fade := #[]
  let mut next := 0
  for i in [0:c.ivs.size] do
    if i < next then continue
    next := i + 1
    let iv := c.ivs.getD i default
    if !shown.getD i false then continue
    if iv.still then
      if let some a ← huesAt c.stage path iv.left then fades := fades.push ⟨a, a, iv.u, iv.v, #[]⟩
      continue
    let mut found : Option Fade := none
    for (j, es) in c.ahead.getD i #[] do
      if found.isNone && allShown shown i j then
        if let some f ← c.fade? path i j es then
          found := some f
          next := j
    match found with
    | some f => fades := fades.push f
    | none =>
      if iv.frames then
        -- the shape can be missing in the frame after the interval
        let right := iv.looks.back?.getD iv.left
        fades := fades ++ (← fadesIn c path 12 iv.u iv.v iv.left right iv.looks)
      else
        let j ← c.runEnd shown i c.ivs.size fun s t => do
          return match ← huesAt c.stage path s, ← huesAt c.stage path t with
            | some x, some y => Hues.same x y
            | _, _ => false
        next := j
        let last := c.ivs.getD (j - 1) default
        fades := fades ++
          (← fadesIn c path 12 iv.u last.v iv.left last.right (c.looksOver i j))
  let ends := (fades.zip (fades.extract 1 fades.size)).any fun (f, f') =>
    !c.times.contains f.t1 && (!f.spans.isEmpty || !f'.spans.isEmpty || !Hues.same f.b f'.a)
  let sampled := ends || fades.any (c.follows ·.spans)
  -- each copy with the time at which it is needed, how it comes, and when it is covered
  let mut copies : Array (Hues × Array Span × Rat) := #[]
  for f in fades do
    let same := fun (x : Hues) => (copies.back?.map fun (y, _) => Hues.same x y).getD false
    if !same f.a then copies := copies.push (f.a, #[], f.t0)
    if !f.spans.isEmpty then copies := copies.push (f.b, f.spans, f.t1)
  let mut out : Array (Hues × Array Span) := #[]
  for i in [0:copies.size] do
    let (hues, rise, full) := copies.getD i default
    let covered := (copies[i + 1]?.map (·.2.2)).getD c.cycle
    let flat := fun (a b : Rat) (x : Float) =>
      if a < b then #[(⟨a, b, some #[x], some #[x], .linear, false⟩ : Span)] else #[]
    -- a file that stays at its end has an instant there, in which the last copy is seen
    let shownFrom := if i == 0 then 0 else full
    let seen : Array Span := if c.once && shownFrom == c.cycle && covered == c.cycle &&
        i + 1 == copies.size && rise.isEmpty then
        #[⟨covered, covered, some #[1], some #[1], .linear, false⟩] else flat shownFrom covered 1
    -- a copy that is covered at the end of a file that stays there is hidden there
    let hidden : Array Span := if c.once && covered == c.cycle && i + 1 < copies.size then
        #[⟨covered, covered, some #[0], some #[0], .linear, false⟩] else flat covered c.cycle 0
    let begins := if i == 0 then 0 else (rise[0]?.map (·.t0)).getD full
    out := out.push (hues, flat 0 begins 0 ++ rise ++
      seen ++ hidden)
  return (out, sampled)

end Paints

/-! ### The tree -/

/-- The parts of a group that only carries its children: its animation, and the other children. -/
def carrier? : Node → Option (Node × Array Node)
  | Node.element "g" #[] kids =>
    match kids[0]? with
    | some (Node.element "animateTransform" as cs) =>
      some (Node.element "animateTransform" as cs, kids.extract 1 kids.size)
    | _ => none
  | _ => none

/-- True if the two animations are the same text. -/
def sameAnimation : Node → Node → Bool
  | .element a as _, .element b bs _ => a == b && as == bs
  | _, _ => false

/-- The nodes with neighbors that are carried alike put in one group, and so the groups inside
it. -/
partial def shareCarriers (nodes : Array Node) : Array Node := Id.run do
  let mut out : Array Node := #[]
  let mut open_ : Option (Node × Array Node) := none
  let close := fun (out : Array Node) (o : Option (Node × Array Node)) => match o with
    | some (a, kids) => out.push (el "g" #[] (#[a] ++ shareCarriers kids))
    | none => out
  for n in nodes do
    match carrier? n, open_ with
    | some (a, kids), some (b, before) =>
      if sameAnimation a b then open_ := some (b, before ++ kids)
      else
        out := close out open_
        open_ := some (a, kids)
    | some (a, kids), none => open_ := some (a, kids)
    | none, _ =>
      out := (close out open_).push n
      open_ := none
  return close out open_

/-- The nodes in the group `g` with the attributes `attrs`. A group without a clip whose children
are carried alike goes inside what carries them, so that its neighbors can share it. -/
partial def groupNodes (attrs : Array (String × String)) (anims nodes : Array Node) :
    Array Node :=
  let nodes := shareCarriers nodes
  if attrs.isEmpty && anims.isEmpty then nodes
  else match (if nodes.size == 1 then nodes[0]?.bind carrier? else none) with
    | some (a, kids) =>
      if attrs.any (·.1 == "clip-path") then #[el "g" attrs (anims ++ nodes)]
      else #[el "g" #[] (#[a] ++ groupNodes attrs anims kids)]
    | none => #[el "g" attrs (anims ++ nodes)]

section Tree

variable {K : Type} [Scalar K] [Approx K]

/-- The name noted as that of a sampled object. -/
def noteName (name : String) : Write Unit :=
  modify fun w => if w.sampled.contains name then w
    else { w with sampled := w.sampled.push name }

/-- The object `name` noted as sampled when one of the tracks follows a curve. -/
def Course.note (c : Course K) (name : String) (tracks : List (Array Span)) : Write Unit :=
  if tracks.any c.follows then noteName (c.listed.getD name) else return

/-- The intervals of `shown` in which the shape with the path `path` can be in the window of the
course. Between two looks a shape is taken to stay near the boxes that it has at both, by half of
what they differ and four pixels. A shape that does not change stays shown when it is ever in the
window. -/
def Course.inWindow (c : Course K) (path : String) (shown : Shown) : Write Shown := do
  let some (n, window) := c.window | return shown
  let st := c.stage
  let mut on : Shown := #[]
  let mut first : Option Leaf := none
  let mut varies := false
  for i in [0:c.ivs.size] do
    let iv := c.ivs.getD i default
    if !shown.getD i false then on := on.push false; continue
    let mut inside := false
    let mut last : Option Box := none
    for t in if iv.still then #[iv.left] else #[iv.left] ++ iv.looks ++ #[iv.right] do
      let (some l, some p) := (← leafAt st path t, ← paneAt st n t) | continue
      match first with
      | none => first := some l
      | some l₀ => if !l₀.looksLike l then varies := true
      let some b := l.outline.controlBounds | continue
      -- a sharp corner of a line reaches as far as its miter limit lets it
      let room := 4 + p.zoom * (l.pen.map fun q =>
        q.width / 2 * (if q.join == "miter" then max 1.5 q.miter else 1.5)).getD 0
      let b : Box := ⟨p.zoom * (b.x0 + p.shift.x) - room, p.zoom * (b.y0 + p.shift.y) - room,
        p.zoom * (b.x1 + p.shift.x) + room, p.zoom * (b.y1 + p.shift.y) + room⟩
      let a := last.getD b
      let slack := [a.x0 - b.x0, a.y0 - b.y0, a.x1 - b.x1, a.y1 - b.y1].foldl
        (fun m x => max m x.abs) 0 / 2
      let u := a.union b
      if u.x0 - slack ≤ window.x1 && window.x0 ≤ u.x1 + slack && u.y0 - slack ≤ window.y1 &&
          window.y0 ≤ u.y1 + slack then inside := true
      last := some b
    on := on.push inside
  return if varies || !on.any id then on else shown

/-- The object `name` noted as one that follows others when one of the tracks changes and no clip
and no function changes the object, a part of it or a scope around it. -/
def Course.noteFollower (c : Course K) (name : String) (tracks : List (Array Span)) : Write Unit :=
  let values := fun (spans : Array Span) => spans.flatMap fun s => #[s.x0, s.x1].filterMap id
  let changes := tracks.any fun spans =>
    let xs := values spans
    xs.any fun x => !Vec.near 1e-9 (xs.getD 0 #[]) x
  let own := c.moved.any fun n =>
    n == name || name.startsWith (n ++ ".") || n.startsWith (name ++ ".")
  if !changes || own then return else
    modify fun w => if w.followers.contains name then w
      else { w with followers := w.followers.push name }

/-- The nodes of the shape with the path `path` of the object `owner`. -/
def Course.leaf (c : Course K) (path owner : String) (shown : Shown) : Write (Array Node) := do
  let st := c.stage
  let shown ← c.inWindow path shown
  if !shown.any id then return #[]
  let o := st.opts
  if (← get).problem.isSome then return #[]
  -- the opacity, zero where the shape is not drawn
  let ivs := c.ivs
  let mut alpha ← c.track shown 0.004 fun t => do
    return (← leafAt st path t).map fun l => #[l.alpha]
  alpha := alpha.map fun s =>
    if s.x0.isNone then { s with x0 := some #[0], x1 := some #[0] } else s
  let write1 := fun (d : Nat) (v : Vec) => fmtNum (v.getD 0 0) d
  let opacity := keyFrames (jumpLead c.cycle) (write1 4) alpha
  if opacity.const? == some "0" then return #[]
  -- the intervals in which something is seen; elsewhere nothing else of the shape matters
  let visible : Shown := (Array.range ivs.size).map fun i =>
    let iv := ivs.getD i default
    shown.getD i false && alpha.any fun s =>
      (if iv.u == iv.v then s.t0 == iv.u && s.t1 == iv.v else s.t0 < iv.v && iv.u < s.t1) &&
        ((s.x0.map (·.getD 0 0)).getD 0 > 0 ||
        (s.x1.map (·.getD 0 0)).getD 0 > 0)
  let some first := (List.range ivs.size).find? (visible.getD · false) | return #[]
  let some l₀ ← leafAt st path (ivs.getD first default).left | return #[]
  let m ← c.motion path (sampledName path owner) visible
  let n := (pointsOf l₀.outline).size
  -- Firefox draws a line of four straight pieces around a box as a box, with the dash from a corner
  -- of its own; a move after the pieces keeps the line a line
  let plain := l₀.part.isNone || l₀.outline.cmds.any fun
    | .quad .. | .cubic .. => true
    | _ => false
  let long := max 1 ((Curve.subs l₀.outline).foldl (fun a s => a + s.length) 0)
  -- the length of a long line that is drawn in part must not change by the rounding of its points
  let decimals := c.decimals + if l₀.part.isSome && long > 2000 then 2
    -- a joint of a trail is a line of about a pixel, whose direction counts
    else if l₀.fine && long < 100 then 2 else 0
  let data := fun (v : Vec) =>
    let o := withPoints l₀.outline ((pointsOfVec v).extract 0 n)
    pathData (if plain then o else ⟨o.cmds.push (.move ((pointsOf o).getD 0 ⟨0, 0⟩))⟩) decimals
  let (d, dAnims) := c.attribute "d" m.shape data
  if l₀.traced then
    let bytes := dAnims.foldl (init := 0) fun n a => match a with
      | .element _ as _ => as.foldl (fun n (_, v) => n + v.utf8ByteSize) n
      | _ => n
    modify fun w => { w with traced := w.traced + bytes }
    if (← get).traced > o.trailBytes then
      giveUp s!"{sampledName path owner}: the outlines of the trail, which fades and is sampled, \
        take more than {o.trailBytes} bytes; a trail with fewer `steps`, a shorter `fade` or no \
        fade takes less, and `WebOptions.trailBytes` is the limit"
      return #[]
  let mut attrs := #[d]
  let mut anims := dAnims
  let mut tracks := [alpha, m.shape, m.shift, m.turn]
  -- the line
  if let some pen := l₀.pen then
    let get := fun (f : Pen → Vec) (t : Rat) => do
      return (← leafAt st path t).bind fun l => l.pen.map f
    let width ← c.track visible (c.tol / 2) (get fun p => #[p.width])
    tracks := width :: tracks
    let (a, as) := c.attribute "stroke-width" width (write1 3)
    attrs := attrs ++ #[("fill", "none"), a] ++ penAttrs pen
    anims := anims ++ as
    if !pen.dash.isEmpty then
      let list := fun (v : Vec) => " ".intercalate (v.toList.map (fmtNum · 3))
      let dash ← c.track visible (c.tol / 2) (get (·.dash))
      let (a, as) := c.attribute "stroke-dasharray" dash list
      let offset ← c.track visible (c.tol / 2) (get fun p => #[p.offset])
      tracks := dash :: offset :: tracks
      let (b, bs) := c.attribute "stroke-dashoffset" offset (write1 3)
      attrs := attrs ++ #[a, b]
      anims := anims ++ as ++ bs
    if l₀.part.isSome then
      -- the part of the line, as a dash on a line of the length 1
      let digits := if long > 5000 || (l₀.fine && long > 100) then 8 else 6
      let part ← c.track visible (c.tol / 2) fun t => do
        return (← leafAt st path t).bind fun l => l.part.map fun (a, b) => #[a * long, b * long]
      tracks := part :: tracks
      attrs := attrs.push ("pathLength", "1")
      let fromStart := part.all fun s => [s.x0, s.x1].all fun x => match x with
        | some v => (v.getD 0 0).abs < 1e-6
        | none => true
      if fromStart then
        let (b, bs) := c.attribute "stroke-dashoffset" part fun v =>
          fmtNum (1 - v.getD 1 0 / long) digits
        attrs := attrs ++ #[("stroke-dasharray", "1 2"), b]
        anims := anims ++ bs
      else
        let (a, as) := c.attribute "stroke-dasharray" part fun v =>
          fmtNum (max 0 ((v.getD 1 0 - v.getD 0 0) / long)) digits ++ " 2"
        let (b, bs) := c.attribute "stroke-dashoffset" part fun v =>
          fmtNum (-(v.getD 0 0) / long) digits
        attrs := attrs ++ #[a, b]
        anims := anims ++ as ++ bs
  else if l₀.rule == .evenOdd then attrs := attrs.push ("fill-rule", "evenodd")
  -- the paint: a copy of the shape for each of its colors
  let prop := if l₀.pen.isSome then "stroke" else "fill"
  let (copies, mixed) ← c.copies path visible
  if mixed then noteName (c.listed.getD (sampledName path owner))
  let paint ← match l₀.coat with
    | .gradient radial _ => do
      let mut geometry : Array (String × String) := #[]
      let mut moves : Array Node := #[]
      for (name, f) in gradientGeometry radial do
        let (a, as) := c.attribute name m.shape fun v =>
          let ps := pointsOfVec v
          fmtNum (f (ps.getD n ⟨0, 0⟩) (ps.getD (n + 1) ⟨0, 0⟩)) 3
        geometry := geometry.push a
        moves := moves ++ as
      let places ← c.track visible 0.0002 fun t => do
        return (← leafAt st path t).map (·.coat.offsets)
      tracks := places :: tracks
      let offsets := (Array.range l₀.coat.offsets.size).map fun i =>
        c.attribute "offset" places fun v => fmtNum (v.getD i 0) 5
      pure fun (hues : Hues) => do
        let id ← gradientDef o radial hues offsets geometry moves
        return #[(prop, s!"url(#{id})")]
    | .flat _ => pure fun (hues : Hues) => paintHue o prop (hues.getD 0 default)
  c.note (sampledName path owner) tracks
  c.noteFollower (sampledName path owner) tracks
  let body ← copies.mapM fun (hues, spans) => do
    let k := keyFrames (jumpLead c.cycle) (write1 4) spans
    return (attrs ++ (← paint hues), if k.const? == some "1" then none else some k)
  let fade := fun (k : KeyFrames) => match k.const? with
    | some v => (#[("opacity", v)], (#[] : Array Node))
    | none =>
      (#[("opacity", k.first)],
        #[k.animate c.cycle c.once "animate" #[("attributeName", "opacity")]])
  let solid := opacity.const? == some "1"
  let nodes := match body with
    | #[(as, none)] =>
      let (f, fs) := if solid then (#[], #[]) else fade opacity
      #[el "path" (as ++ f) (anims ++ fs)]
    | copies =>
      let paths := copies.map fun (as, k) => match k with
        | some k => let (f, fs) := fade k; el "path" (as ++ f) (anims ++ fs)
        | none => el "path" as anims
      let (f, fs) := if solid then (#[], #[]) else fade opacity
      groupNodes f fs paths
  let deg := fun (v : Vec) =>
    s!"{fmtNum (v.getD 0 0) 5} {fmtNum (v.getD 1 0) 4} {fmtNum (v.getD 2 0) 4}"
  let nodes := match m.upright with
    | none => nodes
    | some p => c.carry "rotate" (·.startsWith "0 ") m.turn
        (fun v => deg #[-(v.getD 0 0), p.x, p.y]) nodes
  let turned := c.carry "rotate" (·.startsWith "0 ") m.turn deg nodes
  let xy := fun (v : Vec) => s!"{fmtNum (v.getD 0 0) 3} {fmtNum (v.getD 1 0) 3}"
  return c.carry "translate" (· == "0 0") m.shift xy turned

/-- The keys of the lists `seqs` in one order that each list agrees with, when there is one. -/
def mergeOrder (order seq : Array String) : Option (Array String) := Id.run do
  let mut out := order
  let mut at_ := 0
  for k in seq do
    match out.findIdx? (· == k) with
    | some j =>
      if j < at_ then return none
      at_ := j + 1
    | none =>
      out := out.insertIdxIfInBounds at_ k
      at_ := at_ + 1
  return some out

/-- The nodes of the items under the path `path` of the object `owner`. Items keep the order of
drawing: where two intervals have two orders, an item has two places in the file, one for each. -/
partial def Course.children (c : Course K) (path owner : String) (shown : Shown) :
    Write (Array Node) := do
  let st := c.stage
  let mut orders : Array (Array String × Shown) := #[]
  let mut keys : Array (Array String) := #[]
  for i in [0:c.ivs.size] do
    if !shown.getD i false then keys := keys.push #[]; continue
    let d ← drawnAt st (c.ivs.getD i default).left
    let seq := (d.under path).map Item.key
    keys := keys.push seq
    let mut placed := false
    for j in [0:orders.size] do
      let (order, on) := orders.getD j default
      if let some order' := mergeOrder order seq then
        orders := orders.set! j (order', on.set! i true)
        placed := true
        break
    if !placed then
      orders := orders.push (seq, (c.ivs.map fun _ => false).set! i true)
  let mut out : Array Node := #[]
  for (order, on) in orders do
    for k in order do
      let on' : Shown := (Array.range c.ivs.size).map fun i =>
        on.getD i false && (keys.getD i #[]).contains k
      let some i := (List.range c.ivs.size).find? (on'.getD · false) | continue
      let p := path ++ "\n" ++ k
      match (← drawnAt st (c.ivs.getD i default).left).index[p]? with
      | some (.leaf ..) => out := out ++ (← c.leaf p owner on')
      | some (.knot _ g _) => out := out ++ (← knot p g on')
      | none => pure ()
  return out
where
  /-- The nodes of the group with the path `p`. -/
  knot (p : String) (g : Knot) (shown : Shown) : Write (Array Node) := do
    let st := c.stage
    let owner := if g.object.isEmpty then owner else g.object
    let spans ← c.track shown 0.002 fun t => do return (← knotAt st p t).map fun g => #[g.opacity]
    c.note (sampledName p owner) [spans]
    let k := keyFrames (jumpLead c.cycle) (fun v => fmtNum (v.getD 0 0) 4) spans
    if k.const? == some "0" then return #[]
    let inner ← c.children p owner shown
    if inner.isEmpty then return #[]
    let mut attrs : Array (String × String) := #[]
    let mut anims : Array Node := #[]
    if !g.object.isEmpty then attrs := attrs.push ("data-object", g.object)
    if let some (o, rule) := g.clip then
      let clip ← c.track shown c.tol fun t => do
        return (← knotAt st p t).bind fun g => g.clip.map fun (o, _) => vecOf (pointsOf o)
      c.note (sampledName p owner) [clip]
      attrs := attrs ++ (← clipDef st.opts (c.attribute "d" clip fun v =>
        pathData (withPoints o (pointsOfVec v)) c.decimals) rule)
    if k.const? != some "1" then
      attrs := attrs.push ("opacity", k.first)
      if k.const?.isNone then
        anims := anims.push (k.animate c.cycle c.once "animate" #[("attributeName", "opacity")])
    return groupNodes attrs anims inner

/-- The name in `WebData.sampled` of the camera of the inset `name`. -/
def paneCameraName (name : String) : String := s!"({name} camera)"

/-- The nodes of the inset number `i`: the border of its region, its box in the color of the page
with what it shows, and the border of the box. -/
def Course.pane (c : Course K) (i : Nat) : Write (Array Node) := do
  let st := c.stage
  let some plan := st.panes[i]? | return #[]
  let shown ← c.ivs.mapM fun iv => return (← paneAt st i iv.left).isSome
  if !shown.any id then return #[]
  -- the opacity, zero where the inset is not on the page
  let level ← c.track shown 0.002 fun t => do
    return (← paneAt st i t).map fun p => #[p.opacity]
  let level := level.map fun s =>
    if s.x0.isNone then { s with x0 := some #[0], x1 := some #[0] } else s
  c.note plan.name [level]
  let k := keyFrames (jumpLead c.cycle) (fun v => fmtNum (v.getD 0 0) 4) level
  if k.const? == some "0" then return #[]
  -- the camera of the inset
  let zoom ← (c.samples shown).foldlM (init := (0 : Float)) fun z (_, t) => do
    return max z (((← paneAt st i t).map (·.zoom)).getD 0)
  let zoom := if zoom > 0 then zoom else 1
  let b := plan.box
  let mid : Point := ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩
  let half := (b.width + b.height) / 2
  let own : Course K := { c with
    tol := st.opts.tolerance / zoom
    decimals := 2 + (max 1 zoom).log10.ceil.toUInt64.toNat
    window := some (i, ⟨-b.width / 2, -b.height / 2, b.width / 2, b.height / 2⟩) }
  let shift ← own.track shown own.tol fun t => do
    return (← paneAt st i t).map fun p => #[p.shift.x, p.shift.y]
  let scale ← c.track shown st.opts.tolerance fun t => do
    return (← paneAt st i t).map fun p => #[p.zoom * half]
  let name := paneCameraName plan.name
  if c.follows shift || c.follows scale then noteName name
  let steady := (keyFrames (jumpLead c.cycle) (fun v => fmtNum (v.getD 0 0) 6) scale).const?.isSome &&
    (keyFrames (jumpLead c.cycle) (fun v => s!"{fmtNum (v.getD 0 0) 6} {fmtNum (v.getD 1 0) 6}") shift).const?.isSome
  let zooms := ((prepCues st plan.name).any fun q => match q.clip with
    | .camera _ (.follow _) .. => false
    | .camera .. => true
    | _ => false)
  let own := { own with listed := if steady && !zooms then none else some name }
  let content := shareCarriers (← own.children (paneRoot i "view") "" shown)
  let far := fun (p : Point) (v : Vec) =>
    let n := own.decimals + 1
    s!"{fmtNum (v.getD 0 0 + p.x) n} {fmtNum (v.getD 1 0 + p.y) n}"
  let one := (keyFrames (jumpLead c.cycle) (fun v => fmtNum (v.getD 0 0 / half) 6) scale).const? == some "1"
  let moved := if one then own.carry "translate" (· == "0 0") shift (far mid) content
    else
      c.carry "translate" (· == "0 0")
        (shown.mapIdx fun k _ => let iv := c.ivs.getD k default
          (⟨iv.u, iv.v, some #[mid.x, mid.y], some #[mid.x, mid.y], .linear, false⟩ :
            Span))
        (fun v => s!"{fmtNum (v.getD 0 0)} {fmtNum (v.getD 1 0)}")
        (own.carry "scale" (· == "1") scale (fun v => fmtNum (v.getD 0 0 / half) 7)
          (own.carry "translate" (· == "0 0") shift (far ⟨0, 0⟩) content))
  let window := (paneBox plan)
  let clip ← clipDef st.opts (("d", pathData window c.decimals), #[]) .nonZero
  let page ← paintHue st.opts "fill" ⟨st.opts.light.page, st.opts.dark.page⟩
  let edge : Course K := { c with tol := st.opts.tolerance, decimals := 2 }
  let region ← edge.children (paneRoot i "region") plan.name shown
  let border ← edge.children (paneRoot i "border") plan.name shown
  let (opacity, anims) := match k.const? with
    | some "1" => (#[], #[])
    | some v => (#[("opacity", v)], #[])
    | none => (#[("opacity", k.first)],
        #[k.animate c.cycle c.once "animate" #[("attributeName", "opacity")]])
  let ground := el "path" (#[("d", pathData window c.decimals)] ++ page)
  return #[el "g" (#[("data-object", plan.name)] ++ opacity)
    (anims ++ region ++ #[el "g" clip (#[ground] ++ moved)] ++ border)]
where
  /-- The cues of the camera of the inset `name`. -/
  prepCues (st : Stage K) (name : String) : List (Cue K) :=
    ((st.prep.insets.find? (·.1 == name)).map (·.2.2)).getD []

end Tree

/-! ### Stills -/

/-- The nodes of the items of a still. -/
partial def stillNodes (o : WebOptions) (items : Array Item) : Write (Array Node) := do
  let mut out : Array Node := #[]
  for i in items do
    match i with
    | .knot _ g cs =>
      if g.opacity ≤ 0 then continue
      let inner ← stillNodes o cs
      if inner.isEmpty then continue
      let mut attrs : Array (String × String) := #[]
      if !g.object.isEmpty then attrs := attrs.push ("data-object", g.object)
      if let some (c, rule) := g.clip then
        attrs := attrs ++ (← clipDef o (("d", pathData c), #[]) rule)
      if g.opacity != 1 then attrs := attrs.push ("opacity", fmtNum g.opacity 4)
      out := out ++ groupNodes attrs #[] inner
    | .leaf _ l =>
      if l.alpha ≤ 0 then continue
      let mut attrs := #[("d", pathData l.outline)]
      if let some p := l.pen then
        attrs := attrs ++ #[("fill", "none"), ("stroke-width", fmtNum p.width)] ++ penAttrs p
        if !p.dash.isEmpty then
          attrs := attrs ++ #[("stroke-dasharray", " ".intercalate (p.dash.toList.map (fmtNum ·))),
            ("stroke-dashoffset", fmtNum p.offset)]
      else if l.rule == .evenOdd then attrs := attrs.push ("fill-rule", "evenodd")
      let prop := if l.pen.isSome then "stroke" else "fill"
      match l.coat with
      | .flat c => attrs := attrs ++ (← paintHue o prop c)
      | .gradient radial stops =>
        let a := l.anchors.getD 0 ⟨0, 0⟩
        let b := l.anchors.getD 1 ⟨0, 0⟩
        let id ← gradientDef o radial (stops.map (·.2))
          (stops.map fun (x, _) => (("offset", fmtNum x 5), #[]))
          ((gradientGeometry radial).map fun (n, f) => (n, fmtNum (f a b))) #[]
        attrs := attrs.push (prop, s!"url(#{id})")
      if l.alpha != 1 then attrs := attrs.push ("opacity", fmtNum l.alpha 4)
      out := out.push (el "path" attrs)
  return out

section Stills

variable {K : Type} [Scalar K] [Approx K]

/-- The items under the scaling and translation `m`. -/
partial def Item.under (m : Affine) : Item → Item
  | .knot k g cs =>
    .knot k { g with clip := g.clip.map fun (o, r) => (o.transform m, r) } (cs.map (Item.under m))
  | .leaf k l =>
    let z := m.maxScale
    .leaf k { l with
      outline := l.outline.transform m, anchors := l.anchors.map m.apply
      pen := l.pen.map fun p =>
        { p with width := p.width * z, dash := p.dash.map (· * z), offset := p.offset * z } }

/-- The items without the shapes that are outside the window, in the coordinates of the page to
which `p` takes them. -/
partial def Pane.crop (p : Pane) (window : Box) (items : Array Item) : Array Item :=
  items.filterMap fun i => match i with
    | .knot k g cs =>
      let inner := p.crop window cs
      if inner.isEmpty then none else some (.knot k g inner)
    | .leaf _ l => l.outline.controlBounds.bind fun b =>
      let room := 4 + p.zoom * (l.pen.map fun q =>
        q.width / 2 * (if q.join == "miter" then max 1.5 q.miter else 1.5)).getD 0
      if p.zoom * (b.x0 + p.shift.x) - room ≤ window.x1 &&
          window.x0 ≤ p.zoom * (b.x1 + p.shift.x) + room &&
          p.zoom * (b.y0 + p.shift.y) - room ≤ window.y1 &&
          window.y0 ≤ p.zoom * (b.y1 + p.shift.y) + room then some i else none

/-- The nodes of the picture of the scene at the time `t`, as the camera shows it then. -/
def stillAt (st : Stage K) (t : Rat) : Write (Array Node) := do
  let (c, z) := (← drawnAt st t).view
  let view : Affine := { a := z, d := z, e := -z * c.x, f := -z * c.y }
  let d ← modifyGet fun w =>
    let memory := w.memory
    let w := { w with memory := { engine := memory.engine } }
    let (d, memory) := (st.draw t false view).run memory
    (d, { w with memory })
  let o := st.opts
  let mut out ← stillNodes o d.items
  for i in [0:st.panes.size] do
    let (some plan, some (some p)) := (st.panes[i]?, d.panes[i]?) | continue
    if p.opacity ≤ 0 then continue
    let b := plan.box
    let mid : Point := ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩
    let window : Box := ⟨-b.width / 2, -b.height / 2, b.width / 2, b.height / 2⟩
    let at_ := mid + (p.zoom * p.shift)
    let toPage : Affine := { a := p.zoom, d := p.zoom, e := at_.x, f := at_.y }
    let content ← stillNodes o
      ((p.crop window (d.under (paneRoot i "view"))).map (Item.under toPage))
    let clip ← clipDef o (("d", pathData (paneBox plan)), #[]) .nonZero
    let page ← paintHue o "fill" ⟨o.light.page, o.dark.page⟩
    let region ← stillNodes o (d.under (paneRoot i "region"))
    let border ← stillNodes o (d.under (paneRoot i "border"))
    let ground := el "path" (#[("d", pathData (paneBox plan))] ++ page)
    out := out.push (el "g" (#[("data-object", plan.name)] ++
        if p.opacity == 1 then #[] else #[("opacity", fmtNum p.opacity 4)])
      (region ++ #[el "g" clip (#[ground] ++ content)] ++ border))
  return out ++ (← stillNodes o (d.under pinRoot))

end Stills

/-! ### The file -/

/-- How a file shows the two themes. -/
inductive Mode where
  /-- Both, as the reader or the page asks. -/
  | auto
  /-- The light theme. -/
  | light
  /-- The dark theme. -/
  | dark
  deriving BEq, Repr, Inhabited

/-- What one SVG file is made of, before a theme is chosen. -/
structure Sheet where
  /-- The width in pixels. -/
  width : Float
  /-- The height. -/
  height : Float
  /-- The title, as text without the marks of formulas (`plainText`). -/
  title : String := ""
  /-- The description. -/
  description : String := ""
  /-- The page, a rectangle. -/
  page : Node
  /-- The definitions. -/
  defs : Array Node := #[]
  /-- The classes of colors: the name, the property and the color of each. -/
  hues : Array (String × String × Hue) := #[]
  /-- The drawing. -/
  body : Array Node := #[]
  /-- For a drawing that moves: the still that is shown under reduced motion in its place. -/
  poster : Option (Array Node) := none
  deriving Inhabited

/-- The node with the light or the dark colors as attributes, and no classes. -/
partial def Sheet.fixed (hues : Std.HashMap String (String × Hue)) (dark : Bool) : Node → Node
  | .text s => .text s
  | .element n as cs =>
    let cls := (as.find? (·.1 == "class")).bind fun (_, c) => hues[c]?
    let as := match cls with
      | none => as
      | some (prop, h) =>
        let own := paintHue.hueAttrs prop (if dark then h.dark else h.light)
        (as.filter fun (k, _) => k != "class" && k != prop && !own.any (·.1 == k)) ++ own
    .element n as (cs.map (Sheet.fixed hues dark))

/-- The style sheet of the colors for both themes, and, with a poster, the rules that show it under
reduced motion. -/
def Sheet.style (s : Sheet) (mode : Mode) (poster : Bool) : Array Node :=
  let rules := fun (scope : String) (pick : Hue → Rgba) =>
    String.join (s.hues.toList.filterMap fun (name, prop, c) =>
      if c.light == c.dark then none
      else some s!"{scope}.{name}\{{declare prop (pick c)}}")
  let colors := if mode != .auto then "" else
    let dark := rules ":root:not([data-theme=light]) " (·.dark)
    if dark.isEmpty then "" else
      rules "" (·.light) ++ "@media (prefers-color-scheme:dark){" ++ dark ++ "}" ++
        rules ":root[data-theme=dark] " (·.dark)
  let motion := match poster, Animation.reducedMotionStyle with
    | true, .element _ _ #[.text t] => t
    | _, _ => ""
  let text := colors ++ motion
  if text.isEmpty then #[] else #[el "style" #[] #[.text text]]

/-- The sheet as the nodes of an SVG document; with its poster when `poster` is true and it has
one. -/
def Sheet.root (s : Sheet) (mode : Mode := .auto) (poster : Bool := true) : Node :=
  let still := if poster then s.poster else none
  let (w, h) := (fmtNum s.width, fmtNum s.height)
  let names := (if s.title.isEmpty then #[] else #[el "title" #[] #[.text s.title]]) ++
    (if s.description.isEmpty then #[] else #[el "desc" #[] #[.text s.description]])
  let body := match still with
    | some nodes =>
      #[el "g" #[("class", Animation.liveClass)] s.body,
        el "g" #[("class", Animation.posterClass)] nodes]
    | none => s.body
  let nodes := (if s.defs.isEmpty then #[] else #[el "defs" #[] s.defs]) ++ #[s.page] ++ body
  let hues : Std.HashMap String (String × Hue) :=
    s.hues.foldl (fun m (n, x) => m.insert n x) {}
  let nodes := if mode == .auto then nodes else nodes.map (Sheet.fixed hues (mode == .dark))
  el "svg" #[("xmlns", "http://www.w3.org/2000/svg"), ("width", w), ("height", h),
      ("viewBox", s!"{fmtNum (-s.width / 2)} {fmtNum (-s.height / 2)} {w} {h}"), ("role", "img")]
    (names ++ s.style mode still.isSome ++ nodes)

/-- The sheet as an SVG document. -/
def Sheet.toSvg (s : Sheet) (mode : Mode := .auto) (poster : Bool := true) : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++ render 0 (s.root mode poster) ++ "\n"

/-- A pause point of a scene, for a page. -/
structure WebPause where
  /-- The name. -/
  name : String
  /-- The time, in seconds from the start of the scene and of the file. -/
  time : Rat
  /-- The caption, a text with mathematics between dollar signs. -/
  caption : String
  /-- The picture there (`Scene.slides`). -/
  still : Sheet
  deriving Inhabited

/-- A scene for the web: its animated file, and what a page needs to show it with a player. All
times are in seconds from the start of the file. -/
structure WebData where
  /-- The title of the scene. -/
  title : String
  /-- The description. -/
  description : String
  /-- The width of the page in pixels. -/
  width : Float
  /-- The height. -/
  height : Float
  /-- The animated file. -/
  sheet : Sheet
  /-- The duration of the scene: from here the file stays on the last picture, or starts again. -/
  dur : Rat
  /-- The length of the cycle: the `dur` of every animation of the file. -/
  cycle : Rat
  /-- Whether the file starts again after each cycle. If not, it plays once and stays on its last
  picture. -/
  loops : Bool
  /-- The pause points, in order. -/
  pauses : Array WebPause
  /-- The time of the poster. -/
  posterTime : Rat
  /-- The poster: the still that stands for the scene where nothing moves. -/
  poster : Sheet
  /-- The objects that are drawn by a function, each with the longest time, in seconds, between two
  looks of the writer at it: the dependent elements while a tracked value runs, custom clips,
  key-frame motions, places on a path, and the objects that change without a clip of their own, as
  an arrow between two others does. What such an object shows for less than that time may be missing
  in the file, whether or not it is in `sampled`. -/
  functions : Array (String × Rat)
  /-- The objects of which some property is sampled: a place, an outline, an opacity, a color, a
  width, a dash; and those of which a shape comes or goes, or a property jumps, at a time that no
  clip gives. Whether an object is here does not depend on the other objects. An
  element without a name has the id of its mark, and the camera `cameraName`. What is sampled in an
  inset whose camera moves is listed as that camera (`paneCameraName`). -/
  sampled : Array String
  deriving Inhabited

/-- The animated file: it plays by itself, and shows the poster under reduced motion. -/
def WebData.svg (w : WebData) (mode : Mode := .auto) : String := w.sheet.toSvg mode

/-- The animated file for a page whose player moves its clock: it has no poster of its own, so that
a reader who asks for reduced motion can still play it. -/
def WebData.live (w : WebData) (mode : Mode := .auto) : String := w.sheet.toSvg mode false

/-- The name of the camera in `WebData.sampled`. No element has it: an id has no parentheses. -/
def cameraName : String := "(camera)"

section Web

variable {K : Type} [Scalar K] [Approx K]

/-- What the writer has gathered and the nodes `body`, as a sheet. -/
def Stage.sheet (st : Stage K) (w : Writer) (page : Node) (body : Array Node) : Sheet :=
  { width := st.size.1, height := st.size.2, title := plainText st.scene.title
    description := plainText st.scene.description, page, defs := w.defs
    hues := w.names.filterMap fun n => (w.hues[n]?).map (n, ·), body }

/-- The page of the file. -/
def Stage.pageNode (st : Stage K) : Write Node := do
  let (w, h) := st.size
  let color ← paintHue st.opts "fill" ⟨st.opts.light.page, st.opts.dark.page⟩
  return el "rect" (#[("x", fmtNum (-w / 2)), ("y", fmtNum (-h / 2)), ("width", fmtNum w),
    ("height", fmtNum h)] ++ color)

/-- The writer with nothing gathered but the drawings, the texts and what is wrong. -/
def Writer.afresh (w : Writer) : Writer :=
  { memory := w.memory, errors := w.errors, problem := w.problem }

/-- The picture of the scene at the time `t` as a sheet that does not move. -/
def Stage.still (st : Stage K) (t : Rat) : Write Sheet := do
  modify Writer.afresh
  let page ← st.pageNode
  let body ← stillAt st t
  return st.sheet (← get) page body

/-- `Stage.still` at the time `t` for the scene made ready as `prep`: the drawings made for the
stage itself, by their times, are not those of `prep`. -/
def Stage.stillOf (st : Stage K) (prep : Prepared K) (t : Rat) : Write Sheet := do
  let own := (← get).memory
  modify fun w =>
    { w with memory := { own with drawn := {}, held := 0, grown := {}, kept := none } }
  let sheet ← ({ st with prep } : Stage K).still t
  modify fun w =>
    { w with memory := { own with engine := w.memory.engine, texts := w.memory.texts } }
  return sheet

/-- The animated sheet of the scene, with the poster at the time `poster`; the length of its cycle,
its sampled objects, and those that functions draw (`WebData.functions`). -/
def Stage.film (st : Stage K) (poster : Rat) :
    Write (Sheet × Rat × Array String × Array (String × Rat)) := do
  modify Writer.afresh
  let (turn, cycle) := webClock st.scene
  let once := st.scene.loop.isNone
  if cycle ≤ 0 then return (← st.still 0, 0, #[], #[])
  let ivs ← intervals st
  if (← get).problem.isSome then return (default, 0, #[], #[])
  let looks := ivs.toList.flatMap fun iv => iv.left :: iv.right :: iv.looks.toList
  modify fun w => { w with memory := w.memory.keep looks }
  let zoom ← ivs.foldlM (init := (1 : Float)) fun z iv => do
    let looks ← (#[iv.left, iv.right] ++ iv.looks).mapM fun t => return (← drawnAt st t).view.2
    return looks.foldl max z
  let runs := st.runs
  let drawn := drawnByFunctions st.scene
  let moved := drawn.map (·.1) ++ st.scene.cues.flatMap Cue.names
  let ids := st.scene.stage.zipIdx.flatMap fun (e, i) => idsWithoutName {} i e
  let moved := (moved ++ (ids.filter fun (n, _) => moved.contains n).map (·.2)).eraseDups
  let c : Course K :=
    { stage := st, ivs, runs, moved
      ahead := aheadOf ivs runs, cycle, once
      times := .ofList (turn :: cycle :: st.times ++
        (ivs.toList.filter (·.still)).map (·.v))
      switches := st.switches.foldl (·.insert ·) {}
      tol := st.opts.tolerance / zoom, decimals := 2 + (zoom.log10).ceil.toUInt64.toNat }
  let all : Shown := ivs.map fun _ => true
  let page ← st.pageNode
  let nodes := shareCarriers (← c.children "" "" all)
  -- the camera: a scaling about the center of the page, and a translation inside it
  let reach := (st.size.1 + st.size.2) / 2
  let shift ← c.track all c.tol fun t => do
    let (p, _) := (← drawnAt st t).view
    return some #[-p.x, -p.y]
  let scale ← c.track all st.opts.tolerance fun t => do
    return some #[(← drawnAt st t).view.2 * reach]
  if c.follows shift || c.follows scale then noteName cameraName
  let moved := c.carry "translate" (· == "0 0") shift
    (fun v => s!"{fmtNum (v.getD 0 0) (c.decimals + 1)} {fmtNum (v.getD 1 0) (c.decimals + 1)}")
    nodes
  let mut seen := c.carry "scale" (· == "1") scale (fun v => fmtNum (v.getD 0 0 / reach) 6) moved
  for i in [0:st.panes.size] do seen := seen ++ (← c.pane i)
  let fixed : Course K := { c with tol := st.opts.tolerance, decimals := 2 }
  seen := seen ++ shareCarriers (← fixed.children pinRoot "" all)
  -- the seam: the last picture fades out and the first one fades in
  let level := fun (a b : Rat) (x y : Float) =>
    if a < b then #[(⟨a, b, some #[x], some #[y], .linear, false⟩ : Span)] else #[]
  let seam := keyFrames 0 (fun v => fmtNum (v.getD 0 0) 4)
    (level 0 st.prep.dur 1 1 ++ level st.prep.dur turn 1 0 ++ level turn cycle 0 1)
  let body := if turn < cycle && cycle > 0 then
      #[el "g" #[] (#[seam.animate cycle once "animate" #[("attributeName", "opacity")]] ++ seen)]
    else seen
  let still ← stillAt st poster
  let sheet := { st.sheet (← get) page body with poster := some still }
  let followers := (← get).followers.toList.flatMap fun n => st.scene.cues.filterMap fun q =>
    if q.start < q.stop then some (n, q.start, q.stop) else none
  let functions := (drawn ++ followers).foldl (init := #[]) fun out (n, a, b) =>
    let gap := longestGap ivs a b
    match out.findIdx? (·.1 == n) with
    | some i => out.modify i fun (n, g) => (n, max g gap)
    | none => out.push (n, gap)
  return (sheet, cycle, (← get).sampled, functions)

/-- The time of the poster of a scene that names none: its end or, when nothing is left there, the
last boundary at which something is seen. -/
def Stage.posterTime (st : Stage K) : Write Rat := do
  let d := st.prep.dur
  for t in d :: st.scene.boundaries.reverse do
    let d ← drawnAt st t
    if !(visibleItems d.items).isEmpty || d.panes.any (·.isSome) ||
        !(visibleItems (d.under pinRoot)).isEmpty then return t
  return d

/-- The errors of the pictures of the scene at the times `ts`, each with its first time. -/
def Stage.errors (st : Stage K) (ts : List Rat) : List String :=
  let found := ts.flatMap fun t =>
    let d := (st.picture t).drawing { theme := st.opts.light, engine := st.opts.engine }
    d.errors.map fun e => (e, t)
  (found.map (·.1)).eraseDups.map fun e => s!"at {(found.lookup e).getD 0} s: {e}"

/-- The scene as an animated SVG file, with what a page needs to show it (`WebData`), or the reasons
that there is none: a problem of the scene (`Scene.check`; among them a loop with a cut whose last
picture is not its first one), an error of its picture at a time at which the writer looked, or a
change that it cannot follow. -/
def _root_.PILean.Scene.web [DecidableEq K] (s : Scene K) (opts : WebOptions := {}) :
    Except String WebData := do
  let refuse := fun (es : List String) =>
    (throw ("the scene is not written: " ++ "; ".intercalate es) : Except String Unit)
  let problems := s.check
  if !problems.isEmpty then throw (refusalText problems)
  let st := Stage.of s opts
  let d := st.prep.dur
  let errors := st.errors s.boundaries
  if !errors.isEmpty then refuse errors
  if let some why := s.lastingRefusal? { theme := opts.light, engine := opts.engine } then throw why
  let run : Write WebData := do
    let posterTime ← match s.poster with
      | some t => pure (max 0 (min t d))
      | none => st.posterTime
    let (sheet, cycle, sampled, functions) ← st.film posterTime
    let poster ← st.still posterTime
    let mut pauses : Array WebPause := #[]
    for ((name, time, caption), prep) in s.pausePrepared st.prep do
      pauses := pauses.push { name, time, caption, still := ← st.stillOf prep time }
    return { title := s.title, description := s.description, width := st.size.1
             height := st.size.2, sheet, dur := d, cycle
             loops := s.loop.isSome, pauses, posterTime, poster, functions, sampled }
  let (data, w) := run.run { memory := st.memory }
  if let some why := w.problem then refuse [why]
  if !w.errors.isEmpty then refuse (w.errors.toList.map fun (e, t) =>
    s!"at {fmtNum (Exact.toFloat t) 4} s: {e}")
  return data

end Web

end PILean.Scene
