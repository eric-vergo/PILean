/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Motions" =>
%%%
tag := "motions"
%%%

```lean -show
namespace PILeanManual.Motions
```

A *motion* is a looping animation of a plane figure. It is given by its rests, not by a function
of time. It has a list of exact figures, the *key frames*. For each step between two consecutive
key frames, it tells what moves.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Plane PILean.Anim
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

PILean writes the motion as an animated SVG that the browser plays without help (SMIL, no
script). Next to it, PILean writes one still for each key frame. The still is the key frame,
drawn by the pipeline of the plane figures. Thus a reader of a page sees a figure move. A reader
who cannot see motion, or does not want it, sees the key frames in order, each with a caption.
Each of them is an exact figure of the library, with its checks and its metadata.

This chapter follows the writing of one motion from the figures to the page. The documentation
of the model is {api}`PILean.Plane.Motion`. The documentation of the timing is
{api}`PILean.Anim.Timeline`. The documentation of the outputs and the checks is
{api}`PILean.Trust.Motion`. Use an {name}`PILean.Animation`, a drawing as a function of time
({ref "animations"}[Animations]), for a plot that changes continuously. Use a motion for a
construction that goes from one picture to the next.

# Key Frames and Actors
%%%
tag := "motions-keys"
%%%

A {name}`PILean.Plane.Motion` has `keys`, an array of {name}`PILean.Plane.Figure`s. Key `k` is
the picture at rest `k`. The first key is shown while the loop starts, and the last key before
the loop closes. Each key frame is an ordinary plane figure. Thus it can use all that the chapter
on plane figures describes: exact points, labels, metadata, incidences and color roles.

Nothing changes scale while a motion runs. All keys are drawn in one view. The view holds each
key and all that the turns sweep. That is each turning actor at the start and the end of its
turn, and where its points are farthest on their circles. Thus a key that sets its own frame is an error.

An *actor* is an item that moves. It is a top-level item of the key figures that has an id
({name}`PILean.Plane.Item.actor`, the same as {name}`PILean.Plane.Item.withId`). The same id in
consecutive keys names the same actor. An item without an id does not move. If such an item is
different in two keys, it crossfades, and a note says so. A group can hold a point and its
label, or a polygon and its vertex marks, as one actor.

```lean
/-- A rational point. -/
abbrev Q := Rat × Rat

/-- The origin. -/
def O : Q := (0, 0)

/-- The triangle `T` before and after its quarter turn about `O`. -/
def before : Q × Q × Q := ((1, 0), (3, 0), (1, 1))
def after : Q × Q × Q := ((0, 1), (0, 3), (-1, 1))

/-- The two positions of the mark `S`. -/
def S₀ : Q := (-2, -2)
def S₁ : Q := (0, -2)

/-- Faint reference marks, the same in every key: the origin and its name.
-/
def backdrop : Array Item :=
  #[Plane.Exact.point O |>.faint,
    Plane.Exact.label "O" O .belowLeft |>.faint]

/-- The triangle `T` (actor `"T"`), with its label at its first vertex. -/
def triangle : Q × Q × Q → Item := fun (a, b, c) =>
  (group #[Plane.Exact.polygon [a, b, c] |>.filled |>.accent 0,
    Plane.Exact.label "T" a .aboveRight |>.accent 0]).actor "T"

/-- The square mark `S` (actor `"S"`). -/
def mark (p : Q) : Item :=
  Plane.Exact.point p |>.marker .square |>.accent 2 |>.actor "S"

/-- The point `B` with its label (actor `"B"`). -/
def newcomer : Item :=
  (group #[Plane.Exact.point ((-3, 1) : Q) |>.accent 1,
    Plane.Exact.label "B" ((-3, 1) : Q) .above |>.accent 1]).actor "B"

/-- The disk `D` (actor `"D"`) of radius `r`. -/
def disk (r : Rat) : Item :=
  Plane.Exact.disk ((3, -2) : Q) r |>.accent 1 |>.actor "D"

/-- The key frame of the motion below with the triangle at `t`, the mark at
`s` (if any), `B` present or not and the disk of radius `r`. -/
def tourKey (t : Q × Q × Q) (s : Option Q) (b? : Bool) (r : Rat) :
    Plane.Figure :=
  { items := backdrop ++ #[triangle t] ++
      (s.map fun p => #[mark p]).getD #[] ++
      (if b? then #[newcomer] else #[]) ++ #[disk r],
    width := 420 }
```

# Declaring Moves
%%%
tag := "motions-moves"
%%%

For each step, {name}`PILean.Plane.MotionStep` lists the moves of the actors that it moves, by id
(`moves : Array (String × Move)`). An actor that is not named stays where it is. A
{name}`PILean.Plane.Move` is one of these:

* `turn centre turns`: a turn about `centre` by an exact fraction of a full turn,
  counterclockwise in the coordinates of the figure (`1/4` is 90°).
  {name}`PILean.Plane.Exact.turnAbout` takes the center as an exact point.
* `slide v`: a slide along the vector `v`. {name}`PILean.Plane.Exact.slideFromTo` takes the two
  exact points.
* `appear`: the actor is in the next key and not in this key, and it fades in.
* `vanish`: the actor is in this key and not in the next key, and it fades out.
* `morph`: the drawing of the actor changes between the keys, for example a disk whose radius
  changes. The browser interpolates the path data. Where the drawings cannot be interpolated,
  they crossfade, and this is an error under the default level of checks. If an author has the
  exact figure at fractions of the step, `Motion.between` can give it, and the morph is sampled
  there.

A turn is drawn as true arcs. Each point of the actor moves on its circle at the eased angle. The
labels and the markers of a turning actor move with the turn, but they do not turn. Thus text
stays upright. A step in which nothing moves is {name}`PILean.Plane.MotionStep.idle`. It takes
its time.

```lean
/-- Six key frames and five steps, one for each kind of move. -/
@[figure illustration]
def tour : Motion where
  keys :=
    #[tourKey before S₀ false (1 / 2), tourKey after S₀ false (1 / 2),
      tourKey after S₁ false (1 / 2), tourKey after S₁ true (1 / 2),
      tourKey after S₁ true 1, tourKey after none true 1]
  captions := #["T, the square S, the disk D.",
    "T turns a quarter about O.", "S slides two to the right.",
    "B appears.", "The radius of D grows from 1/2 to 1.", "S vanishes."]
  steps := #[
    { moves := #[("T", Plane.Exact.turnAbout O (1 / 4))] },
    { moves := #[("S", Plane.Exact.slideFromTo S₀ S₁)] },
    { moves := #[("B", .appear)] },
    { moves := #[("D", .morph)] },
    { moves := #[("S", .vanish)] }]
  info :=
    let description := "A triangle turns about the origin, a mark slides, \
      a point appears, a disk grows and the mark vanishes."
    { title := "One of each move", description }
```

:::figure PILeanManual.Motions.tour (alt := "A blue triangle labeled T turns a quarter about the origin O, and a green square slides to the right. A point B appears, an orange disk grows and the square vanishes. Then the picture starts again.")
Each kind of move, one step for each.
:::

The check makes sure that each declared move lands on the next key (the next section). For a
turn, this means that the actor in key `k`, turned about the center by the stated fraction, is
the actor in key `k + 1`. The check compares leaf by leaf the kinds, the looks, the texts, the
metadata and the anchors that fix each drawing. The anchors are a point, the ends of a segment,
the center of a circle, and the vertices of a polygon. They are also the ends of an arc and the
point of a label.
The tolerance is 0.01 px.

The check does not see the direction or the number of revolutions of a turn. A turn by `1/5`
and a turn by `6/5` land at the same position. Thus a turn by a whole turn or more is an error,
unless the step sets `allowFullTurns`.

# Pacing and Easing
%%%
tag := "motions-pacing"
%%%

The timing is exact. Durations are rational numbers of seconds ({name}`PILean.Anim.Pacing`,
{name}`PILean.Anim.Timeline`). Thus the cycle, the start of each segment and the boundaries as
fractions of the cycle are exact. You can state facts about them as theorems about rationals.

A cycle rests on key `0` for `firstHold`. Then, for each step, it moves for the duration of the
step. Then it rests on the next key for `hold` (`lastHold` after the last step). A key can set its
own rest time (`rest` of {name}`PILean.Plane.MotionKey`, in the `keyOptions` of the motion). This
time has priority over the three values.

By default, a step takes the time of the pacing for the longest kind of move that it has:

* `turn`: 1 s
* `slide`: 0.8 s. A morph also takes this time.
* `fade`: 0.35 s, for an appearance, a disappearance, and a step with no moves
* `idle`: 0.9 s, for an idle step (`MotionStep.idle`). An idle step is not eased.

A step can set its own `duration` and its own `easing`. Progress through each segment is eased
by a cubic Bézier curve, as in the `keySplines` of SMIL and in CSS. The easings are
{name}`PILean.Anim.Easing.standard` (`ease-in-out`, the default), `Easing.linear`, and
`Easing.spline x₁ y₁ x₂ y₂`.

The loop closes with the *seam*. Under `Seam.crossfade d` (the default, 0.4 s), the picture fades
out at the end of the cycle, and fades in at its start. The jump from the last key back to the
first key occurs while nothing is visible. Under `Seam.cut`, the picture jumps.

```lean (name := cycleEx)
#eval tour.timeline.cycle
#eval tour.timeline.keyTimes.size
#eval tour.animSteps.map (·.dur)
```

```leanResult cycleEx
```

The cycle is the holds plus the steps plus the seam: 1.2 + 3.3 + 4 × 0.6 + 1.8 + 0.4 = 9.1 s. The
key times are the 14 boundaries of the segments, as fractions of the cycle.

# A Mark That Announces the Next Move
%%%
tag := "motions-announce"
%%%

A mark can announce the next move, for example an arrow in the direction of the next turn about
its center. Such a mark must appear while all other items stand still. It must stay through the
move and go after it. It must not make the loop longer, and it must not add stills of the change
between marks. Three values give this result. You set them for each key
({name}`PILean.Plane.MotionKey`, in the `keyOptions` of the motion, empty or one for each key)
and for each step (`MotionStep.windows`):

* the `rest` of a key, in seconds.
* `fades` during the rest on a key. In a {name}`PILean.Plane.Window` of the rest, an actor
  appears or vanishes. It appears if it is in the key and not in the key before. It vanishes if
  it is in the key before and not in this key. The windows are `Window.seconds a b`, `Window.first s`,
  `Window.last s` or `Window.fractions a b`. The figure of a key is the picture at the end of its
  rest, after its fades. Thus its still is the state that the reader studies, with the mark of
  the next move already there.
* `windows` of a step: an appearance or a disappearance in a part of its step. It occurs next to
  a turn of another actor in the same step. It is eased as that part of the step is eased.

Here the triangle turns a quarter about `A`, and then a quarter about `B`. On key 0, an arrow
about `A` announces the first turn. The rest on key 1 is 0.9 s long:

1. In its first 0.2 s, the arrow about `A` fades out.
2. In the next 0.2 s, the arrow about `B` fades in.
3. For 0.5 s, the triangle stands with that arrow.

That arrow fades out in the last 0.3 s of the turn that it announced. Each arrow is in one key
only. Thus the motion does not use keys for the change between arrows, and it has one still for
each state:

```lean
/-- The centers of the two turns. -/
def A : Q := (0, 0)
def B : Q := (0, 2)

/-- The triangle at the start and after each of the two turns. -/
def T₀ : Q × Q × Q := ((1, 0), (2, 0), (1, 1))
def T₁ : Q × Q × Q := ((0, 1), (0, 2), (-1, 1))
def T₂ : Q × Q × Q := ((1, 2), (0, 2), (1, 1))

/-- The centers `A` and `B` of the turns, faint, with their names. -/
def centresAB : Array Item :=
  #[Plane.Exact.point A |>.faint,
    Plane.Exact.label "A" A .below |>.faint,
    Plane.Exact.point B |>.faint,
    Plane.Exact.label "B" B .above |>.faint]

/-- A curved arrow of a counterclockwise turn about `c`, from the angle `θ₀`
to `θ₁` (radians), the actor `id`. -/
def senseArrow (id : String) (c : Q) (θ₀ θ₁ : Float) : Item :=
  Plane.Exact.arc c (1 / 2 : Rat) θ₀ θ₁ |>.withArrow |>.accent 1 |>.actor id

/-- The key of `announce` with the triangle `(a, b, c)` and the marks. -/
def announceKey : Q × Q × Q → Array Item → Plane.Figure :=
  fun (a, b, c) marks => {
    items := centresAB ++
      #[Plane.Exact.polygon [a, b, c] |>.filled |>.accent 0 |>.actor "T"] ++
      marks,
    width := 320 }

/-- A triangle turned a quarter about `A`, then a quarter about `B`. An
arrow announces each turn. -/
@[figure illustration]
def announce : Motion where
  keys := #[
    announceKey T₀ #[senseArrow "toA" A 1.9 3.9],
    announceKey T₁ #[senseArrow "toB" B (-0.7) 1.3],
    announceKey T₂ #[]]
  captions := #["The arrow about A announces a quarter turn about A.",
    "Turned about A; the arrow about B announces a quarter turn about B.",
    "Turned about B."]
  steps := #[
    { moves := #[("T", Plane.Exact.turnAbout A (1 / 4))] },
    { moves := #[("T", Plane.Exact.turnAbout B (1 / 4)),
        ("toB", .vanish)],
      windows := #[("toB", .last (3 / 10))] }]
  keyOptions := #[{},
    { rest := some (9 / 10),
      fades := #[("toA", .vanish, .first (1 / 5)),
        ("toB", .appear, .seconds (1 / 5) (2 / 5))] },
    {}]
  info := { title := "Arrows that announce the next turn",
            description := "A triangle turns about A, then about B; \
              before each turn an arrow shows its sense about its centre." }
```

:::figure PILeanManual.Motions.announce (alt := "A triangle turns a quarter about A, then a quarter about B. Before each turn, a curved arrow about its center shows its sense. While the triangle rests between the turns, the arrow about A fades out and the arrow about B fades in.")
An arrow that announces the next turn during a rest.
:::

The rest on key 1 is cut at the ends of the windows of the fades. The turn about `B` is cut at
0.7 s of its second. Each part of the turn is eased as that part of the whole turn is. Thus the
triangle keeps its eased motion while the arrow fades. The key is shown still in the last part of
its rest, after its fades. The rest check, the time of the poster and the browser check use the
middle of that part.

```lean (name := announceEx)
#eval announce.problems.size
#eval (announce.timeline.segments.filter (·.kind == .rest 1)).map (·.dur)
#eval (announce.timeline.segments.filter (·.kind == .move 1)).map (·.dur)
#eval announce.restRows.map fun r =>
  (r.key, r.duration, r.fades.map (·.words))
```

```leanResult announceEx
```

These rules apply, and a violation of each is an error:

* An actor fades one time at most in a rest.
* An actor does not move in the step before a rest in which it fades. It is drawn as the key
  before draws it, until it is gone.
* A window is inside its rest or its step, and it ends after it starts.
* The rest continues for 0.1 s or more after its last fade ends ({name}`PILean.Plane.minStillPart`).
  Thus the key is shown still for long enough for a check in a browser.
* The windows of one rest are apart or the same. This also applies across the panels of a
  picture.
* Only an appearance or a disappearance runs in a part of a step. It never runs in a step that is
  sampled for a morph, in a picture of panels by any panel.

A turn, a slide or a morph runs through its whole step. The reason is that one interval of the
clock has one easing for all animations in it.

Write these two cases in one way only:

* *A fade across the end of a step and the start of a rest* cannot be one window. The reason is
  that a window is in one step or one rest. Write it as two fades of two actors, or choose one side.
  For example, a mark can start to fade in during a turn and finish in the rest after it. Such a
  mark fades in during the last part of the turn (`MotionStep.windows`, `Window.last`). Then it is
  there, without change, during the rest.
* *An actor that fades during a rest cannot move in the step before it.* A mark can turn with the
  figure and then fade out. It fades out in the next step, or in a window of that step, not
  during the rest. A mark that fades in during a rest can move in the steps after the rest, as all
  actors of its key can.

The stills follow from the rule that the figure of a key is the picture at the end of its rest.
When marks announce the next move, each still shows the mark of the move that comes after it.
For example, the still of key 1 shows the triangle turned about `A`, and the arrow about `B`.
Write each caption for that state: what occurred, and what the mark says comes next, as the
captions of `announce` do.

A key that the motion only goes through can say so (`still := false`). The key is part of the
motion and of each check. But it has no still files, it is not in the grid of stills or the
contact sheet, and it is not counted in "Step k of N". Its caption can be empty. The poster is a
still. The other stills keep the number of their key in the names of their files (`d-key-0`,
`d-key-1`, `d-key-3` when key 2 is not a still).

# Checks
%%%
tag := "motions-checks"
%%%

A motion that contradicts its keys is not drawn. {name}`PILean.Plane.Motion.report` calculates
the keys as drawn, the plan and the problems one time. {name}`PILean.Plane.Motion.svg?` and
{name}`PILean.Plane.Motion.animation?` return the animated SVG and the baked frames, or the
messages of the errors that stop them. A problem is an error or a note. The checks are in these
groups:

* the *arrival* of each declared move at its key (above), and the other rules of a step. The
  rules find these actors:
  - an actor that is different without a declared move;
  - an actor that comes without `appear`, or that goes without `vanish`;
  - an actor that has a morph that cannot be interpolated.
* the *layout checks* of the plane figures on each key (overlaps, contrast, labels). Before these
  checks, the automatic label placements are fixed on the first key where their actor appears.
  Thus a label moves with its actor on each later key. The animation uses the SVG text
  mode of key zero. All keys must use that mode. To draw outlines, use one text engine
  and set `textAsShapes` to `true` on all keys. The check compares each label with
  the same label drawn in the style of key zero. The outlines for images must agree
  even if the SVG uses native text. The style must also give the same layout checks.
* the *rests*. The check uses the middle of the rest of each key (of its last part, after its
  fades). There, the whole baked drawing, each path and each text, is the still of the key in
  0.05 px. This sets a
  limit on the sum of the tolerances of the steps. It also finds an incorrect counter-rotation or
  stacking order.
* the *fades*. The fades of a rest, and those in a part of a step, agree with their keys and
  their windows ({ref "motions-announce"}[above]).
* the *writer against the baker*. The written SVG, read back with the evaluator of SMIL timing,
  is what the baker draws. This applies to the position and the opacity of each actor, at the
  middle of each part of each rest and each move.
* the *bounds*: no part of a layer leaves the picture while it moves.

This example shows a step that cannot be as declared:

```lean (name := badEx)
/-- `tour` with the first turn declared as an eighth, which does not land on
key 1. -/
def badTour : Motion :=
  let eighth : MotionStep :=
    { moves := #[("T", Plane.Exact.turnAbout O (1 / 8))] }
  { tour with steps := tour.steps.set! 0 eighth }

#eval match badTour.svg? with
  | .error es => es
  | .ok _ => #["written"]
#eval match tour.svg? with
  | .error es => es
  | .ok _ => #["written"]
```

```leanResult badEx
```

The *level* of the checks is `Motion.checks`:

* Under `CheckLevel.fail`, the default, an error stops the motion. `svg?` gives the messages, and
  nothing is written.
* Under `CheckLevel.warn`, the errors are warnings on the animated SVG. A move that does not land
  on its key is drawn as a crossfade between the two drawings.
* Under `ignore`, the checks are not reported.

At all levels, these motions are stopped:

* a motion that is not well formed. A well-formed motion has a caption for each key, and one
  step fewer than keys. Its poster is among the keys, and it has the options of no key or of
  each key.
* a motion whose poster is not a still
* a motion whose written picture has the same id two times, from actor ids that are different
  but written the same (`a b` and `a_b`)
* a motion whose panels use different text engines.

A motion is *checked strictly* when it was built at `fail` and has no error left. By default, a
build writes only such motions. `pilean-build` refuses the other motions before it renders
anything, and a site build fails.

`pilean-build --allow-unchecked` (for a site, `--figure-allow-unchecked`) writes a motion built
at a different level, for a draft. Its files record the level and the number of errors left
(`errorsLeft` in the manifest). Its figure page tells in words what that means.
{ref "trust-pilean-build"}[`pilean-build`] lists the options. `--require-checked` is accepted, and
it is the default.

# Frequent Questions
%%%
tag := "motions-questions"
%%%

* *A moving point that lands on a point of the next key.* On each key, the layout checks keep
  markers 2 px apart or more (`CheckOptions.markerGap`). Thus a moving copy cannot come to
  rest on a point that is a different item. Make them one actor. Give the point of the later key
  the id of the moving actor, so that the actor that moves is the point that stays. If the two
  must be different items, for example with a different look, they can only crossfade. Then the
  opacity of the point decreases for the length of the fade. The model has no declaration that
  one actor becomes a different item.
* *An item that appears or vanishes must have an id.* `appear` and `vanish` name an actor. Thus
  an item that is in one key and not in the next key has an id ({name}`PILean.Plane.Item.actor`).
  This is also true when the key is a static figure that is used again. The items that do not change do not
  have an id.
* *Labels placed automatically.* A label with an automatic placement is placed one time. This
  occurs on the first key where its actor appears, against the elements of that key. After that,
  it moves with its actor. A stroke that appears in a later key is not examined, and the layout
  checks of that key report the collision. Give such a label an explicit placement (`.above`,
  `.right`, …, or an offset). A placement against the elements of all keys together changes the
  placement, so PILean does not do it.
* *The same items, fainter.* {name}`PILean.Plane.Item.fillOpacity` sets the opacity of a tint.
  Strokes have no opacity. For a fainter stroke, use {name}`PILean.Plane.Item.faint`, or a color
  role of the style (`PlaneStyle.roles`, {name}`PILean.Plane.Item.role`), which keeps a dark
  twin. A fixed color with an alpha ({name}`PILean.Plane.Item.color`) has no dark twin.
* *A mark that announces the next move.* Fade it in during the rest before the move. Fade it out
  in the last part of the move, or during the next rest ({ref "motions-announce"}[A Mark That
  Announces the Next Move]). It does not use keys of its own.
* *A curved arrow.* An arc with an arrowhead is a separate element.
  `Plane.arc c r θ₀ θ₁ |>.withArrow` ({name}`PILean.Plane.Item.withArrow`) ends in an arrowhead
  at `θ₁`. With `θ₁ < θ₀`, it points clockwise. {name}`PILean.Plane.angleMark` draws an angle mark
  with its arrowhead.

# Panels on One Clock
%%%
tag := "motions-panels"
%%%

{name}`PILean.Plane.MotionPanels` puts more than one motion side by side, or one above another,
in one SVG and on one timeline. Step `k` of the picture is step `k` of each panel. Thus what the
panels show at a key is shown at the same time.

All panels have the same number of keys. A step is idle when it is idle in each panel. If not, it
takes the time of the longest kind of move that a panel makes in it. A panel that does not move in
a step waits. The captions, the pacing, the title and the level of checks belong to the picture,
not to the panels. Each panel is a {name}`PILean.Plane.MotionPanel`: a title and a motion with its
own view.

By default, the panels are drawn at one scale (`PanelScale.common`: a unit length has the same
length in each panel). `PanelScale.independent` fits each panel to its part of the picture, for a
panel that zooms in. A picture can set `narrowWidth`. Then it is rendered a second time, with its
panels stacked at that width. That is its *narrow rendition*, which a page shows on small screens.
The narrow rendition has its own ids and its own stills.

```lean
/-- A panel's key: two faint points that fix the frame and the point `X` at
`p`. -/
def panelKey (p : Point) : Plane.Figure :=
  { items := #[Plane.point ⟨-2, -2⟩ |>.faint, Plane.point ⟨2, 2⟩ |>.faint,
      (Plane.point p |>.accent 0).actor "X"] }

/-- A point turned by quarters about the origin. -/
def turner : Motion where
  keys := #[panelKey ⟨1, 0⟩, panelKey ⟨0, 1⟩, panelKey ⟨-1, 0⟩,
    panelKey ⟨-1, 0⟩]
  steps := #[{ moves := #[("X", .turn ⟨0, 0⟩ (1 / 4))] },
    { moves := #[("X", .turn ⟨0, 0⟩ (1 / 4))] }, MotionStep.idle]

/-- A point slid one to the right, then held while the other panel turns. -/
def slider : Motion where
  keys := #[panelKey ⟨-1, 1⟩, panelKey ⟨0, 1⟩, panelKey ⟨0, 1⟩,
    panelKey ⟨0, 1⟩]
  steps := #[{ moves := #[("X", .slide ⟨1, 0⟩)] }, {}, MotionStep.idle]

/-- A turn beside a slide, on one clock, stacked on small screens. -/
@[figure illustration]
def beside : MotionPanels where
  panels := #[{ title := "Turn", motion := turner },
    { title := "Slide", motion := slider }]
  captions := #["The start.",
    "X turns on the left and slides on the right.",
    "X turns again on the left.", "Nothing moves."]
  info :=
    let description := "Left: a point turns by quarters about the origin. \
      Right: a point slides one step to the right."
    { title := "A turn beside a slide", description }
  narrowWidth := some 300
```

:::figure PILeanManual.Motions.beside (alt := "Two panels side by side. In the left panel, titled Turn, a point goes a quarter of the way round the origin, then another quarter. In the right panel, titled Slide, a point slides one step to the right during the first turn, then waits.")
Two motions on one clock.
:::

The picture keeps all checks of the panels, labeled with the panel. It adds its own checks, which
find these problems:

* unequal numbers of keys
* captions that are not one for each key
* panels with one title
* a panel whose content or title does not fit its part of the picture
* a line or a ray in a panel, which goes to the edge of the whole page
* panels on different backgrounds
* problems in the rest check and the writer check of the composed picture.

Each id of panel `i` has the prefix `p{i + 1}-`. Thus two panels can use the same actor ids.

# Captions and Text Alternative
%%%
tag := "motions-captions"
%%%

`captions` holds one caption for each key, written without a counter. A page shows key `k` of
`n` as "Step `k` of `n`: " and the caption. The captions are the text alternative of the stills,
and the contact sheet shows each caption under its still.

The `info` of the motion has a title and a description. The title is the name that a screen
reader gives to the picture. The description of the animated SVG is this description, followed
by the captions. A motion with an empty title, or with no description and no caption, is
reported. This is an error under the default level of checks, and a note at other levels.

# Standing
%%%
tag := "motions-standing"
%%%

A motion is a figure of the build as all figures are, with a standing
({ref "trust-check"}[what the answers establish]). A motion without a linked theorem is marked
as an illustration, `@[figure illustration]`, as `tour` is. `pilean-build --require-standing`
refuses a motion that is not marked.

`figure_links` links a theorem to a motion, and the rule is the same as for all figures. The
theorem is proved from the standard axioms, and its statement names the constant of the motion.
It has no hypothesis, and it states the motion as an unconditional equation
({ref "proofs-link"}[Linking a Theorem to a Picture]).

Such a theorem can state the key figures and the declared moves. These are the actors, the
centers and exact fractions of the turns, and the vectors of the slides. They are also the
captions, the pacing and the level of checks. It cannot state the frames that the browser draws
between the keys, for these reasons:

* The stills are the key figures.
* The arrival check compares the moves with the keys in a tolerance, in floating point.
* What occurs between the keys is the drawing of the browser. It is checked in a browser
  (below), and it is not part of a statement.

The page of a figure tells this in words.

# The Files a Build Writes
%%%
tag := "motions-outputs"
%%%

For a motion `d` with `n` keys, `pilean-build` writes the files below. The stills are those of
the keys that are stills, each named by its key. All keys are stills, unless a key says
`still := false`. A site build writes the same files. For a motion with a dark twin, it also
writes the SVG of each still in the dark theme. These files are `d-key-k-dark.svg`, and
`d-narrow-key-k-dark.svg` for the narrow rendition. A page shows only these files of the dark
motion:

:::table +header
*
  * File
  * What it is
*
  * `d.svg`
  * the animated SVG, with the poster key's still inside it
*
  * `d-poster.png`, `d-poster.pdf`
  * the poster key's still
*
  * `d-keys.svg`, `.png`, `.pdf`
  * the contact sheet: every still in a grid with its caption, for print
*
  * `d-key-k.svg`, `.png`
  * the still of key `k` (from 0), byte for byte the SVG and PNG of the key figure
*
  * `d-narrow.svg`, `d-narrow-key-k.svg`, `.png`
  * the narrow rendition and its stills (a picture of panels with `narrowWidth`)
*
  * `d.png`, `d.gif`
  * the baked frames, only with `MotionFigure.rasters`
:::

Each file records the motion in its source record. The record holds the number of keys, the cycle
in seconds, the captions, the check level and the errors left. When a key is not a still, the record
also lists the keys that are stills. {name}`PILean.Plane.Motion.animation?` gives the baked frames
as an {name}`PILean.Animation`, which can make APNG and GIF. A motion that is stopped writes none of
these files.

# Showing a Motion in a Verso Page
%%%
tag := "motions-page"
%%%

The two Verso adapters show a motion where `:::figure` names one, as this chapter does. The reader
sees the moving picture, inline, in the theme of the page. Below it is the page player:

* *Controls*: play and pause, a scrub bar with a mark at each step, previous and next step, and
  replay.
* *Caption*: the caption of the current step ("Step k of N", which counts the stills). It changes
  while the picture plays. Previous and next stop the picture at the middle of the rest of a
  still. A part of a caption between dollar signs is a formula. The page typesets it as it
  typesets the other formulas of the document.
* *In view*: a picture starts when it comes into view, and it pauses when it leaves. Thus only
  the pictures in view play. A picture that the reader paused stays paused.
* *Mouse and touch*: a click or a tap on the picture plays and pauses it.
* *Keyboard*: when the focus is in the player, the space bar plays and pauses. The left and right
  arrows go to the previous and the next step. On the scrub bar they move the picture a little,
  and Page Up and Page Down go one step. The tab key goes through the controls and out of the
  player.
* *Motion off*: under the switch of the Blueprint (`data-motion="reduce"`) and under the
  `prefers-reduced-motion: reduce` of the reader, the picture waits on its poster. It moves only
  when the reader uses the controls.
* *Print*: the picture and the controls are hidden, and the stills are shown in a grid, each with
  its caption. The grid has as many columns as fit with each column at least three quarters of the
  width of a still. Thus the text in the stills stays legible. A still that is wider than the
  column of the page fills the column.
* *Assistive technology* reads the text alternative of the picture, the controls with their names,
  and then the list of key frames with their captions. It says the caption of a step that the
  reader asks for, with the formulas as words. It says nothing while the picture plays.

One small script of the site, `pilean-player.js`, runs the controls. It uses no network. When it
does not run, there are no controls, and the picture plays on its own clock. Then hover and focus
cover the picture with the still of the poster, and motion off shows the grid of stills. The caption
says so: "Animation; a still replaces it while you point at it or focus it, or after a click or tap
until you click elsewhere." When scripts are off in the browser, the stills are shown below the
picture. (Firefox then also stops the clock of the picture.)

On a small screen (560 px or less), the reader sees the narrow rendition and its stills, when the
motion has one.

The page of a figure has these parts:

* what the animation is, in words
* the table of its steps. Each row gives the keys of the step and its exact duration. It also
  gives each move with its actor, and the window of a fade in a part of the step. There is also a
  row for the rest on a key that has fades or is not a still.
* the stills with their captions, in the same kind of grid
* all files, which include the contact sheet.

The code comes after the animation. It is folded when it is longer than 60 lines.

The picture is hidden by `visibility` or `opacity`, never by `display: none`. Chromium freezes a
picture whose `transform` is animated when it is hidden with `display: none` and shown again,
until the animation repeats.

The stylesheet of a site must not change the pictures. A rule on `.pilean-inline-svg` or its
descendants also matches the moving picture of a motion. Thus such a rule must not set
`display`, `visibility`, `opacity`, `transform` or `animation` there. It must not paint `fill` or
`stroke` again inside a picture, because then the live motion is different from its stills. The
stills are image files, which the rule does not change. A site under a content policy must permit
the `style` element of each inline picture. The README of the adapters lists the markup and the
rules.

# Checking a Site
%%%
tag := "motions-site"
%%%

The scripts in the folder `tools/site/` check a site. They are not necessary to build a site. They
read a published folder (the `html-multi` of the generator) and its figures folder. They use
Python 3. For the browser checks, they also use the `playwright` package with a Chromium that it
can find. Nothing is installed or downloaded. The scripts are:

* `inline_check.py` compares each inline picture, a moving picture also, with its file. It
  compares element for element, with the id prefix of the page removed. It also compares
  these pairs:
  - the still of the poster and the picture;
  - the list of stills and the key files;
  - the times, the marks and the captions of the player, and the cycle and the stills;
  - the record and the manifest (`fail`, no errors left).
* `markup_check.py` makes sure that nothing in a motion is active but the controls of the player,
  which are hidden until its script runs. That is no script, event attribute, link, other form
  control, or embedded content. It also finds no animation that something
  other than the clock starts, and no tab stop other than the tab stop of the picture.
* `page_check.py` compares the page of each figure with the manifest. The files of a motion are
  exactly the files that the adapters write for it. These are the files of the table above, with
  the dark twins of the key stills when the site has a dark theme. For `s` stills, there are:
  * `7 + 6s` files with a narrow rendition and a dark twin
  * `6 + 3s` files with a dark twin only
  * `7 + 4s` files with a narrow rendition only, and `6 + 2s` files with neither.

  The check also makes sure that the sentence and the table of steps are there, and that the
  stills are listed with their captions.
* `player_browser.py SITE --expect DIR` loads each page with a motion and uses the player as a
  reader does, with the mouse, the keyboard and touch. `--engine` selects Chromium, Firefox or
  WebKit. With `--defects`, it also makes sure that defects put into the script are found.
* `motion_browser.py SITE --expect DIR` loads each page with a motion in Chromium, without the
  script of the player. It checks these properties:
  * At the middle of each rest, the picture is where the still of the key has it.
  * Labels and markers stay upright.
  * Motion off shows the stills with their captions. Each still is at three quarters of its
    width or more, or as wide as its column.
  * Hover and focus show the still of the poster in the box of the picture.
  * In print, the moving picture is hidden and a still is shown.
  * After each of these, the picture follows its clock. The check compares two rests of the
    timeline of the motion that certainly draw different pictures, so that a frozen picture
    cannot pass.
  * Each appearance and disappearance has, before, in and after its window, the opacity that the
    plan of the motion has at that time.
  * A still keeps its box when it loads, at all widths.

For each motion that the site shows, `DIR` holds `<decl>.json` (and `<decl>-narrow.json`). Next
to it are the animated SVG, the stills of the keys and the PNG of the poster. These files are
the expectations.

A site writes them with a few lines of its own Lean. The example does this in
{sourceFile}`verso/example/ExampleTest.lean`, with `writeMotion` (a `Plane.Motion`) and
`writePanels` (a `Plane.MotionPanels`). These use `PILeanTest.MotionChecks.expectations`
and `PILeanTest.MotionPanelsChecks.expectations` of the library. They list these values:

* the rests: the part of each rest in which its key is shown still, and if the key is a still
* the turns and the slides. The actor of a slide stays on the straight segment between its keys,
  at the eased fraction.
* the opacity of each fade before, in and after its window.

A writer that calls them gets what they list when it builds again. The files have the version
of their format. Some expectations fail the checks, with a message that says so. These are
expectations written by an older version, and expectations that list turns or slides that the
motion does not declare. A motion
shown without its expectations fails the check. With `--workers N`, the check examines N pages
at a time.

The checks ran in Chromium, Firefox and WebKit. A continuous-integration gate runs them in
Chromium. `--engine firefox` runs them in the Firefox of Playwright, which you must install for
Playwright first. There, the freeze control (a freeze of Chromium) and the PDF print (which
Playwright makes in Chromium only) are reported as not applicable.

On macOS, `tools/webkit/webkit_check.py DIR` checks the positions and the opacities of the fades
in the WebKit of the system, the engine of Safari. It uses a transparent window that lets all
clicks through and never takes the focus. It fails when the clock does not run. It is for a local
run, not for a Linux gate.

A motion with no anchored actor (a morph alone) has no position to read in this check. It also
has none in the free-running reading of the site check. These checks say so. The browser check below
compares such a motion with its stills pixel by pixel.

# The Browser Check
%%%
tag := "motions-browser"
%%%

{sourceFile}`tools/motion-browser-check.py` opens the animated SVG files alone, in headless
Chromium, with the clock paused and set. It reads the position of each actor, and it checks these
properties:

* At the middle of the rest of each key, each actor is where the still of the key has it.
* At a quarter, a half and three quarters of each turn, the actor is on the circle of the turn.
  It is at the eased fraction of the angle of the turn.
* Each appearance and disappearance has, before, in and after its window, the opacity that the
  plan has at that time. A fade that never starts fails the check.
* Labels and markers do not turn.
* Under reduced motion, the still of the poster is shown, and the picture matches its PNG.
* The check sets reduced motion on in the rest of one key. Then it sets it off for a moment in the
  rest of a later key whose picture is different. The picture of the running clock must then
  show. The check fails when the two moments draw the same picture.
* The motion plays when it is not paused.
* For panels, each panel is in phase, and nothing leaves its panel while it moves.

The check compares the pictures with the stills pixel by pixel. Its rule allows for what Chromium
does differently when it draws a shape turned into place and the same shape drawn in place. A
pixel is unexplained only when two conditions are true. First, it is outside the range of the
near pixels of the other picture, made 40 levels wider. Second, after a small blur of the two
pictures, it is different by more than a fifth of the local contrast.

The rule finds a stroke, a label, a dot or a ring that is moved by 2 pixels or more, or that is
missing. It does not find a difference of less than about 40 to 50 levels. An example is a fill at 10
percent opacity that is missing or of a different color. Another example is a line of little
contrast that moved. It also does not find most shapes moved by 1 pixel. The anchor checks, at 0.05 px, are the
precise instrument, and they examine only the anchors of the actors and the upright marks. The
check runs outside `lake test`, because it uses a browser.

The check samples the opacity of each appearance and disappearance from the browser's style
(within 0.02). In the first loop it also measures opacity from pixels it can attribute to the
mark (within 0.03). Where there are no such pixels, it counts a skipped measurement unless
the expected opacity is zero. In that case the picture must match the picture without the mark
to within one level. The test examples include a mark at opacity 0.05 and one at full opacity
in the wrong place. Both must fail the check. Chromium runs with partial raster off. This makes it draw the full picture again. The check compares a paused picture after
the measurements with the same moment on a page that it loads again.

# File Names
%%%
tag := "motions-names"
%%%

The files of a figure have the name of its declaration. Each character other than an ASCII letter,
a digit, `.`, `_` and `-` is written as `_`. Thus declarations that are different only in such
characters, for example `wordLoop₁` and `wordLoop₂`, have the same files, and the build stops
with `two outputs have
the path …`. Name such motions with ASCII digits (`wordLoop1`).
