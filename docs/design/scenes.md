# The scene model: design

This note gives the design of PILean's scene model: one model of animation over the picture core
(`docs/design/picture-core.md`). Its declarations are checked by Lean:
`PILean/Scene/Sketch.lean` holds the signatures, `PILean/Scene/Samples.lean` holds six sample
scenes, and `PILeanTest/SceneSketch.lean` checks both in `lake test`. The library root does not
import these modules, and no animation is written through them. Packages A0 to A13 write the
scene model from this design: they keep the types and replace the function bodies.

In the sketch, the types are written in full. Durations, start times, pause points and the
embedding of a key-frame timeline are the real definitions, because they depend only on the
structure of a clip. `Scene.at` is defined for every act whose picture needs arithmetic only. The
pictures inside a morph, the drawing of a key-frame motion, motion along a path, a camera that
follows an object, the insets and the writers of files are `opaque` or left unchanged.

## 1. A scene in one page

```lean
def movingAround : Scene Rat where
  title := "A square moves around"
  stage := [ rect (.pt (-1, -1)) (.pt (1, 1)) |>.tint |>.named `square ]
  play :=
    [ slide `square (-3, 0),
      paint `square (.accent 1),
      scaleAbout `square (-3, 0) (3 / 10),
      turnAbout `square (-3, 0) (1 / 10) ]
```

| Part | Type | What it is |
|---|---|---|
| Stage | `List (Picture.Elem K)` | The elements of a picture. A named element is an object. |
| Play | `List (Scene.Clip K)` | Clips, one after the other. `together` and `lagged` group clips. |
| Denotation | `Scene.at : Scene K → Rat → Picture K` | The picture at each rational time, in seconds. |
| Outputs | web SVG, GIF and APNG, video, slides | Each is `Scene.at` at some times, drawn by the picture core. |

A scene is a value. It is over the numbers `K` of its pictures, as a picture is. Times are
rational numbers of seconds. A turn is a rational fraction of a full turn. There is no
floating-point number in a scene over the rationals, and none in its denotation.

## 2. Objects with identity

The stage is a list of elements of the picture core. An **object** is an element with a name:
a leaf by the id of its mark, a scope by its name (`petal |>.named `e`), an element inside a
named scope by its full id (`` `e.outline ``). A clip names its object by this id, a `Lean.Name`.
There is no handle to obtain: the name that the picture gives is the handle.

`Scene.at` changes an object with `Picture.modify`. The changes of an object at a time are a
`Scene.Delta`: whether it is on the stage, its shape if a clip replaced it, its pose (a list of
transformation steps), its opacity, the drawn part of its outline, its paints and its layer.
`Delta.apply` writes them into the element: the pose as an unnamed scope around it (this does not
change its id), the others as a change of style.

**Presence.** An object whose first act is an entrance (`create`, `write`, `fadeIn`, `appear`) is
not on the stage before that act starts. An object with no entrance is on the stage from the
start. An object of which nothing is drawn (absent, transparent, or with an empty drawn part) is
written as its own element with opacity 0, whatever its pose is. Its names stay, so an element
that refers to it still resolves, and two states that draw the same thing give equal pictures.

**Parts of a formula** are objects under the formula's name: `part `eq "c^2"` is the id
`` `eq.«c^2» ``, the first part with that source text. LeAnTeX names the parts by an explicit
tag, else by source text and occurrence, else by position in the tree (package L1).

## 3. Clips and combinators

`Clip K` is an inductive type with no hidden state.

| Clip | Written | Duration |
|---|---|---|
| An act on an object | `create n`, `slide n v`, … (section 5) | 1 second; a fade 1/2; `appear`, `vanish`, `become`, `toLayer` 0 |
| A tracked value goes to a value | `set x v` | 1 second |
| A camera move | `cameraTo c h`, `pan v`, `zoom k`, `follow n` | 1 second |
| A wait | `wait`, `wait d` | 1 second, or `d` |
| A pause point | `pause name "caption"` | 0 |
| Sequence | `seq [a, b, c]`, or `a ++ b` | the sum |
| Together | `together [a, b, c]`, or `a ∥ b` | the longest |
| Lagged starts | `lagged r [a, b, c]` | each starts when the one before it has run for the fraction `r` of its duration |
| Repeats | `c.repeated n` | `n` times the duration |
| A key-frame motion | `motion n m`, `motionPanels n P` | the cycle of its timeline with the seam cut |
| A function of time | `custom n d f` | `d` |

The play of a scene is a list, so its clips are a sequence without a word for it. This is
`self.play` of Manim, once for each element of the list.

Modifiers follow a clip, as the modifiers of the picture core follow an element:
`set `x 3 |>.during 4 |>.rate .thereAndBack`.

* `c.during d`: a leaf clip takes `d` seconds; a group is stretched to `d` seconds
  (`Clip.stretch`).
* `c.rate r`: every act, tracked value and camera move of `c` takes the rate `r`.
* `c.repeated n`, `c.inView v` (a camera clip for the inset `v`).

**Times come from the tree.** `Clip.dur` is defined by recursion on the clip. `Clip.cues s c`
gives every leaf clip of `c` with its start when `c` starts at `s`. A rate never changes a start
or an end. A negative duration counts as zero and is reported.

`seq` and `together` are the lagged group with the ratios 1 and 0 (`Clip.cuesLag_one`,
`Clip.cuesLag_zero`). The three are separate constructors because the two common cases then
have short definitions and proofs.

**Loops.** `Scene.loop : Option Anim.Seam` says how the scene repeats: `none` plays it once,
`some .cut` jumps from the end to the start and needs `Scene.Closes` (section 13),
`some (.crossfade d)` fades out and in over `d` seconds and adds `d` to the cycle
(`Scene.cycle`). The seam is the scene's. A key-frame motion inside a scene has its seam cut
(section 12).

## 4. Rates

A `Rate` gives the progress of an act as a function of the fraction of its clip's time. It is a
list of knots `(time, value, piece)`: the times increase strictly and end at 1; the progress
starts at 0 and goes through the values; a piece eases the way from the knot before.

| Piece | Meaning | At a rational time | On the web |
|---|---|---|---|
| `cubic y₁ y₂` | The polynomial with Bernstein coefficients 0, `y₁`, `y₂`, 1 | exact | `keySplines` `1/3 y₁ 2/3 y₂`, native when both are in `[0, 1]` |
| `spline x₁ y₁ x₂ y₂` | `cubic-bezier(x₁, y₁, x₂, y₂)` of CSS | a rational approximation, by 24 halvings | `keySplines`, native |

`Rate.eval` is a rational for both pieces, so the denotation has one type. A rate with a spline
piece is not exact (`Rate.exact`), and a clip under it is an illustration between its ends.

| Rate | Knots | Use |
|---|---|---|
| `Rate.smooth` (the default) | `(1, 1, cubic 0 1)`: smoothstep, `3x² − 2x³` | exact in Lean, native on the web |
| `Rate.linear`, `easeIn`, `easeOut` | one cubic piece: `x`, `x²`, `1 − (1 − x)²` | |
| `Rate.thereAndBack` | `(1/2, 1)`, `(1, 0)` | the act is done at half time and undone at the end |
| `Rate.overshoot by_` | `(7/10, 1 + by_)`, `(1, 1)` | past the end and back |
| `Rate.wiggle` | `(1/4, 1)`, `(3/4, −1)`, `(1, 0)` | to each side and back |
| `Rate.css`, `Rate.standard` | one spline piece | the easings of the existing motions |

An overshoot and a return are knots, not control values outside `[0, 1]`: SMIL clamps a control
value into `[0, 1]`, and a list of values with key times may hold any value. So the timing of an
overshoot is exact: `(Rate.overshoot).eval (7 / 10) = 11 / 10` is a fact that `decide` checks.
The final progress `Rate.final` is where the act ends: 0 for `thereAndBack`, so the object is
back in its state before the clip. Emphasis clips are made this way: `indicate n` is a scaling
and a paint together under `thereAndBack`.

Rates by sine, exponential, circular and elastic functions are not supported: they need the
platform's mathematics library.

## 5. Acts

An `Act K` is data with no function inside. At the progress `p` of its clip, an act is done to
the fraction `p`. "Exact" below means that the picture at every rational time under an exact
rate is a value with rational parameters that a theorem can state.

| Act | Clip | At the progress `p` | Between its ends |
|---|---|---|---|
| Turn | `turnAbout n c q`, `turn n q` | pose step `rotate (q · p) c` | exact about a given point; about the object's own center it is exact where the core gives the center exactly |
| Slide | `slide n v` | `shift (p · v)` | exact |
| Scale | `scaleAbout n c k`, `scale n k` | scaling by `1 + (k − 1) p` about `c` | exact, as the turn |
| Linear map | `applyMatrix n a b c d` | the map `(1 − p) I + p M` | exact |
| Along a path | `along n path` | the point at the fraction `p` of the path's length | illustration (a length), except on a segment |
| Fade | `fadeIn n`, `fadeOut n`, `fade n to` | opacity | exact |
| Trim | `create n`, `uncreate n`, `trim n lo hi` | the drawn fractions of the outline | exact fractions; the end point on a curve is a length |
| Morph | `morph n e`, `replace n m` | the shape between the two outlines after point matching | illustration; both ends are exact pictures |
| Paint | `paint n role` | the mixture of the present ink and the role, at `p` | exact fraction; colors are a choice of the theme |
| Layer | `toLayer n l` | the layer, from the start of the clip | exact |
| Become | `become n e`, `appear n`, `vanish n` | from the start of the clip | exact |
| Write | `write n`, `unwrite n` | glyphs drawn in order with lagged starts, then filled | illustration (glyph strokes); which parts are shown is exact |
| Matching morph | `matchTo n tex keys` | matched parts slide and scale, others morph or fade | the matching is decidable; in-betweens are an illustration |

`morph n e` keeps the object's name: the object is `e` at the end (Manim's `Transform`).
`replace n m` ends with `m` on the stage in place of `n` (Manim's `ReplacementTransform`).

A paint goes only to a `Role` of the theme (`ink`, `faint`, `page`, `highlight`, `accent k`,
`series k`, `named n`). The type has no fixed color, so a scene cannot state one.

There are no warps: no act deforms an object point by point. Manim's `Homotopy`,
`ApplyPointwiseFunction` and grid warps are not supported.

Each act changes one **channel** of its object (`Act.channel`): pose, opacity, trim, shape,
paint, layer or presence. Acts on the pose compose: a turn and a slide together are two steps of
the pose, in the order of their starts. Two acts on another channel of one object at one time are
a problem of the scene (`Problem.overlap`).

## 6. Trackers and dependent elements

A tracker is a named rational with a start value: `trackers := [(`x, -2)]`. The clip `set `x 3`
moves it. `Scene.valueAt x t` is its value: a rational function of time under an exact rate.

A dependent element is a pure function of the tracked values: `derived` is a list of functions
`(Name → Rat) → Elem K`, drawn after the stage.

```lean
  derived :=
    [ fun v => dot (.pt (v `x, height (v `x))) |>.named `P,
      fun _ => node `name "$P$" |>.beside `P .aboveLeft 4 ]
```

This is Manim's `always_redraw`. There is no updater that runs frame by frame, and no order of
updates to think about: the picture at the time `t` is the functions applied to the values at
`t`. A clip can act on a dependent element by its name.

**Following is a reference by name.** The label above is placed beside `P` by the picture core's
`beside`. `Scene.at` resolves the picture again at each time, so the label follows the dot. An
element of the stage that refers to an object follows it in the same way, and needs no entry in
`derived`. This replaces Manim's `add_updater(lambda m: m.next_to(dot))`.

## 7. Camera and insets

The camera is a `Frame`: a center, a height and an aspect ratio, all rational. The default is 16
by 9, eight units high, about the origin. `Scene.at` puts the frame's box into `Picture.view`, so
the camera is one transformation at the root. Strokes scale with the zoom.

| Clip | At the progress `p` |
|---|---|
| `pan v` | the center moves by `p · v` |
| `zoom k` | the height is divided by `1 + (k − 1) p` |
| `cameraTo c h` | the center goes to `c` linearly; the zoom factor `1 / height` goes to `1 / h` linearly |
| `follow n` | for the time of the clip, the center is the center of the object `n` |

The first three are exact, and each is one native animation on the web: a translation and a
scaling whose factor is linear in the progress. `follow` is exact when the center of the object
is; on the web it is sampled.

An `Inset` is a second view of the same stage in a box of the page, with its own frame; a camera
clip with `inView name` moves it. Manim: `ZoomedScene`. The web file holds the inset as a second
use of the stage's group under its own clip path and transformation.

## 8. Pause points and slides

`pause name "caption"` marks a time and takes none. `Scene.pauses` lists the pause points with
their times, and `Scene.slides` gives the picture at each. The slide output is one PDF page, or
one numbered still, for each pause point, with the caption as its text alternative. On a page,
the pause points are the stops of the scrub bar and of the previous and next buttons. Two pause
points of one name are a problem.

The still for reduced motion is the picture at `Scene.poster`, by default at the end.

## 9. The denotation

```lean
def Scene.at (s : Scene K) (t : Rat) : Picture K
```

`Scene.stateAt t` starts from the first state (objects present or absent by the presence rule,
trackers at their start values, the scene's frame) and applies every cue that has started, in the
order of the starts. A cue at the time `t` is at the progress
`rate.eval ((t − start) / dur)`; a cue that has ended is at `rate.final`; a cue of no duration is
at `rate.final` from its start. `Scene.at t` is the stage and the dependent elements at the
tracked values, with the frame as the view, and each object changed by its `Delta`.

The definition is structural: no well-founded recursion and no floating point. So the kernel
evaluates it, and `decide` proves statements about the samples (section 13).

A fade, a trim and a tracked value go from the present value to their target. With no overlap on
the channel, the present value is the value at the start of the clip.

`Scene.problems` reports: an object, a path, a tracker or an inset that the scene does not have;
a negative duration; a rate whose knots are out of order or do not end at 1; two acts on one
channel of one object at one time; two pause points of one name. A scene with a problem is not
written. The pictures have their own problems (`Picture.problems`), checked at the pause points
and the clip boundaries.

## 10. Outputs

Every output is `Scene.at` at some times.

| Output | Times | Writer |
|---|---|---|
| Web: animated SVG | every time, by the browser's interpolation between key times | `Scene.toSvg` (A2) |
| GIF, APNG, PNG sequence | `i / fps` for each frame `i` (`Scene.frameTimes`, `Scene.frame'`) | `Scene.toFrames` (A3) |
| Video with exact frames | the same | `Scene.toMov` (A4), written in Lean |
| Slides | the pause points | `Scene.toSlides` (A8) |

### What the web writer expresses natively

The animated attributes are `transform`, `opacity`, `d` and `stroke-dashoffset`. Every animation
element has the same `dur`, `begin` and `repeatCount`: the cycle of the scene. Each has its own
`keyTimes`, from the start and the end of its clip and the knots of its rate.

| In the scene | In the file |
|---|---|
| Turn, slide, scale | one `animateTransform` on a group of its own for each step of the pose, nested in the order of the steps; the identity before the clip, the final value after it |
| Linear map | `animate` of `d` between the outline and its image: the browser's linear interpolation of the numbers is the map `(1 − p) I + p M` |
| Fade | `opacity` |
| Create, trim | `stroke-dashoffset` with `pathLength="1"`, one stroke element for each subpath; the fill is a second element that fades in |
| Morph | `animate` of `d` after point matching (A5); the baker interpolates the same matched control points |
| Paint | the same drawable in the new role over the old one, the upper copy's `opacity` going to 1, both inside a group that carries the translucency, and the lower copy switched off at the end |
| Layer | two copies at the two places in the document, switched by `opacity` |
| Write, matching morph | `stroke-dashoffset`, `opacity`, `transform` and `d` on the parts |
| Camera pan, zoom, `cameraTo` | two `animateTransform` on the root groups |
| Cubic and spline pieces | `calcMode="spline"` with `keySplines`; a knot is a key time |
| Key-frame motion | the elements that `Motion.planOn` writes today, on the embedded timeline (section 12) |

**Sampled.** Motion along a path, a camera that follows, a dependent element, a custom clip and a
cubic piece with a control value outside `[0, 1]` are sampled for that object only: linear key
frames, with a count chosen so that the error is under 0.05 px; if the element changes its
structure between frames, the frames of that object are switched. The page lists the sampled
objects.

**Light and dark.** A file holds roles, not colors: every drawable carries the class of its role,
and the theme's style rules give the colors for the light and for the dark surface. A paint
animates only `opacity` between two copies that each carry a role class, so one file shows the
change correctly in both.

**Reduced motion.** The file holds the poster and the moving picture with the classes of
`Animation.posterClass` and `Animation.liveClass`, and the rule of
`Animation.reducedMotionStyle` shows the poster under `prefers-reduced-motion`.

**Controls.** Every animation on a page has play and pause, a scrub bar with the pause points as
stops, and previous and next. The SVG file has no script (the inert check stays). The controls
belong to the page: a small script calls `pauseAnimations`, `unpauseAnimations` and
`setCurrentTime` of the SVG element. This works because all animation elements are on one clock.
With scripts off, the controls are not shown and the animation plays by itself. Under reduced
motion with scripts on, the scene starts paused on its poster and plays when the reader asks.

### Baked outputs

Frame `i` is the drawing of `s.at (i / fps)` by the picture core's renderer. The video writer and
the GIF and APNG writers take these frames. The slides are `s.at` at the pause points.

## 11. Writer against baker

The web file is tested against `Scene.at`, never proved. `Anim/SmilEval.lean` evaluates the
written tree at a time, as a browser does (`snapshot : Node → Float → Node`). The check compares
the snapshot with the drawing of `Scene.at t` at every clip boundary, in the middle of every
segment and at fixed fractions: anchors of every object within 0.05 px, and pixels within a
tolerance. Browser checks (Playwright) read the expected anchors as JSON and compare them with
the live page in the light and in the dark theme, with the page controls used to set the time.

## 12. Key-frame motions as a clip

`Clip.motion name P` plays a `Plane.MotionPanels` (or a `Plane.Motion`, with `motion`) as the
object `name`. The motion is not rewritten: its key frames, steps, fades, problems and checks are
those of today.

**The embedding.** `Anim.Timeline.embed tl pre post` is the timeline `tl` with a rest on its
first key for `pre` seconds before it and a rest on its last key for `post` seconds after it. The
scene hands `Motion.planOn` this timeline, with `pre` the start of the clip and `post` the time
from its end to the end of the scene. Every animation element of the motion then has the
duration of the scene.

**What holds unchanged** (verified in the code):

* `Motion.planOn_timeline` is `rfl` for every timeline, so the plan on the embedded timeline has
  that timeline.
* `MotionPlan.anim_eq` and `MotionPanelsReport.panel_anim_eq` speak about the plan's timeline,
  whatever it is: every animation element has the timing of `Smil.smilTiming` of it.
* `Motion.timeline_tiles` and `MotionPanels.timeline_tiles` give the hypothesis of
  `Timeline.embed_tiles`, so the embedded timeline tiles its cycle
  (`PILeanTest.SceneSketch.quarterTurn_embedded_tiles`).
* The key-time theorems of `Anim/SmilProofs.lean` (`times_mono`, `times_strict`, `times_zero`,
  `times_last`) are stated for `Timeline.build`. Their proofs reach `build` through five facts
  only: `build_start_zero`, `build_start_succ`, `build_stop_last`, `build_dur_nonneg` and
  `build_size_pos`. These say that the segments tile the cycle, that none lasts less than zero,
  and that there is one at least. `embed_tiles` and `embed_dur_nonneg` give the same facts for
  the embedded timeline, so package A1 states the four theorems for it with the same proofs.
  The old theorems are not touched.

**The seam belongs to the scene.** `Smil.seamLevels` gives opacity 0 only before a first segment
`seamIn` and after a `seamOut`. On an embedded timeline with a crossfade seam the first segment is
the rest, so the fade in would not run and the motion would fade back in during the rest after
it. So a motion inside a scene is laid out with its seam cut (`motionDur` is the cycle of that
timeline), its entrance and exit are clips of the scene, and the scene's own `loop` gives the
seam of the file.

**The byte-identical gate.** `Scene.ofPanels P` is the scene of `P` alone, with `P`'s seam as its
loop. `embed 0 0` is the identity (`Timeline.embed_zero`), and the timeline of the steps with a
crossfade is the timeline with a cut between a fade in and a fade out, by the definition of
`Timeline.kinds`. So the scene writer reaches the timeline `P.report.timeline` and calls the same
writer. The gate of package A1: for every motion of PILean's gallery and manual and of TDCSG,
`(Scene.ofPanels P).toSvg` is the file of `P.svg?` byte for byte. TDCSG keeps its look.

`Anim.Animation` values (a drawing as a function of a floating-point time) become `custom` clips
once their figures draw through the picture core.

## 13. Statements

Proved in the sketch:

| Statement | Name |
|---|---|
| No clip lasts less than zero | `Clip.dur_nonneg`, `Scene.dur_nonneg` |
| The clips of a sequence tile it: each starts where the one before ends, the last ends at the end | `Clip.spansSeq_tile`, `Scene.steps_tile` |
| In a lagged group of ratio `r` whose clips all last `d`, clip `i` starts `i · (r · d)` after the group | `Clip.lagStarts_uniform` |
| A lagged group of the ratio 1 has the cues and the duration of the sequence; of the ratio 0, those of the clips together | `Clip.cuesLag_one`, `Clip.cuesLag_zero`, `Clip.lagDur_one`, `Clip.lagDur_zero` |
| The progress is 0 at the start of a clip, under every rate | `Rate.eval_zero` |
| The embedding with no rests is the timeline | `Timeline.embed_zero` |
| An embedded timeline tiles its cycle, and no segment lasts less than zero | `Timeline.embed_tiles`, `Timeline.embed_dur_nonneg` |
| The sample `row` ends as it starts | `row_closes` (`decide`) |
| The pose of the square of `movingAround` at 7/2 seconds | `movingAround_pose` (`decide`) |
| The tracked abscissa of `tangent` at four times | `tangent_value` (`decide`) |
| The pause points of `pythagoras` are at 1 and 3 seconds | `pythagoras_pauses` (`decide`) |
| The dots of `row` start a tenth of a second apart | `row_starts` |
| The embedded timeline of the motion `quarterTurn` tiles its cycle, from the motion's own `timeline_tiles` | `quarterTurn_embedded_tiles` |

Within reach for package A0, stated precisely:

1. **Boundaries.** For every cue `q` of `c.cues s`: `s ≤ q.start` and `q.stop ≤ s + c.dur`.
2. **The scene's timeline tiles its duration.** `Scene.boundaries s` is the sorted list, without
   repeats, of 0, `s.dur` and the start and the end of every cue. The spans between consecutive
   boundaries satisfy `Tile 0 _ s.dur`, and for `0 < s.dur` the key times
   `boundaries.map (· / s.dur)` increase strictly from 0 to 1.
3. **Rates.** For a well-formed rate, `r.eval x = r.final` for `1 ≤ x`, and `r.eval k.time =
   k.value` at each knot. `Rate.smooth.eval` is monotone on `[0, 1]` with values in `[0, 1]`.
4. **Rests.** If no cue runs between `a` and `b`, then `s.at t = s.at a` for `a ≤ t ≤ b`.
5. **Exact pose.** If the acts on the pose of `n` do not overlap, then for `t` in the clip
   `turnAbout n c q` from `a` lasting `d` under the rate `r`:
   `s.poseAt n t = ⟨before ++ [.rotate (q * r.eval ((t - a) / d)) c]⟩`, where `before` is the
   pose at `a`. The same holds for a slide, a scaling and a linear map. Under an exact rate the
   parameter is the stated polynomial of `t`. This is a statement for every rational `t`.
6. **Closing.** `s.Closes` is `s.at s.dur = s.at 0`. It is decidable. A loop with a cut is
   accepted only with it; a loop with a crossfade needs nothing.
7. **Frames.** `s.frame' i fps = s.at (i / fps)` holds by definition.
8. **Seam.** `Timeline.build steps { p with seam := .crossfade d }` is the cut timeline between a
   fade in and a fade out of `d / 2` each.

`Closes` is sufficient and not necessary: it compares the two pictures as values, after the
steps that change nothing are dropped (a whole number of turns, a scaling by 1). A figure that a
turn maps onto itself closes for the eye and not for `Closes`; such a loop takes a crossfade, or
ends on an exit as `row` does.

## 14. What "linked" means for a scene

A theorem linked to a scene is a statement about the value: about `s`, `s.at t`, `s.poseAt n t`,
`s.valueAt x t`, `s.pauses`, `s.cues` or `s.Closes`. A page may say "linked" of these:

* the objects of the stage and the declared acts with their exact parameters;
* the start, the end and the rate of every clip, and the captions;
* the still at every pause point, with everything that the picture core can state of a picture;
* the pose, the opacity, the drawn fraction and the tracked values at a stated rational time, or
  at every rational time of a clip, for exact acts under exact rates.

What a file shows between two key times is the browser's interpolation, and what a frame shows is
pixels. Both are tested (section 11) and never proved.

Always an illustration between its ends (`Scene.inexact` lists each clip with its reasons):

| Reason (`Why`) | Clips |
|---|---|
| `spline` | any clip under a rate with a spline piece |
| `center` | a turn or a scaling about the object's own center, where the core measures it |
| `length` | motion along a curve |
| `between` | the shapes inside a morph or a replacement |
| `glyphs` | write, unwrite, matching morph |
| `follow` | a camera that follows |
| `sampled` | a custom clip |
| `keyFrames` | a key-frame motion: exact keys, declared steps, the browser's in-betweens, as today |

**The fifth standing.** A picture that mixes exact and floating parts takes the fifth standing of
the picture core. For a scene it has two sources: a still with floating parts
(`Picture.inexact` of `s.at t`), and a clip in `Scene.inexact`. A scene with neither takes its
standing from its theorem as a picture does. A scene with some takes the fifth standing, and its
page shows the table of clips (package A9): each clip with its object, its times, and "exact" or
its reasons. A scene in which every clip is an illustration and no theorem is linked is an
illustration.

## 15. What the scene model needs from the picture core

The core's sketch already gives names with `Picture.modify`, `StyleDelta.trim` and `opacity`,
`Ink.mix`, layers in the style, `Xform` steps with rational turns, and decidable equality of
pictures. The scene model needs these additions or decisions:

1. **Names across transformations.** A coordinate that refers to an element under a scope's
   transformation gives the transformed position (deferred with the reason `turn` where the field
   does not hold it). The sketch's `Coord.eval` does not apply the transformation. Following by
   name depends on it for objects that an act has moved.
2. **Exact boxes.** `Resolved.box? : Name → Option (Pos K × Pos K)`, exact for nodes and for
   paths without curves, so that a turn about the object's own center is exact there. The
   sketch's `Picture.boundsOf` is floating only.
3. **A scope placed at a coordinate.** A field `Scope.origin : Option (Coord K)`, so that motion
   along a path is the deferred location `Coord.along path p`, and a camera or a label can stand
   at a resolved point.
4. **Roles apart from inks.** `Role` as a type of the core with `Ink.role : Role → Ink`, so that
   a paint cannot name a fixed color. `Ink.mix` drawn as the linear mixture in the space in which
   browsers composite (sRGB), by every writer.
5. **Group opacity.** The opacity of a scope composites the scope as a whole, in the SVG, raster
   and PDF writers. A fade of an object of several elements and the paint cross-fade need it.
6. **Trim.** `StyleDelta.trim` drawn the same by the SVG writer (dash offset with `pathLength`),
   the rasterizer and the PDF writer; by subpath for a path of several; the rule for a path that
   is dashed (trim, then dashes); and a separate `fillOpacity`, so that a fill can fade in as its
   outline is drawn.
7. **Lengths without the platform's mathematics library.** `Picture.pathLength` and
   `Picture.pointAt` by arithmetic and `sqrt` only, with the same bytes on every machine, and by
   subpath.
8. **Outlines as cubic curves.** `Picture.outlineOf : Name → Option (List (List cubic))` in page
   coordinates, for the morph and for `d` on the web.
9. **An element by id.** `Picture.find? : Name → Option (Elem K)`, for a replacement and for the
   source of a morph.
10. **An exact view.** With `Picture.view` given, `Picture.viewTransform` is a rational scaling
    and translation; and an option by which lengths in points scale with the view, so that
    strokes scale with the camera's zoom.
11. **Parts of a formula as elements.** A part of the node `n` has the id `n.part` (section 15 of
    the core's note), and `Picture.modify` reaches it, for the style and the pose of one part.
12. **Ids that do not move.** The id of a named element does not change when the element is put
    in an unnamed scope or its style changes. The sketch has this; the core keeps it.

## 16. Manim concepts and their PILean forms

| Manim | PILean |
|---|---|
| `Scene` | `Scene K`: a value with a stage and a play |
| `Mobject`, `VGroup` | a named element of the stage; a named scope |
| `self.add`, `self.remove` | an element of the stage with no entrance; `appear n`, `vanish n` |
| `self.play(a)`; `self.play(a, b)` | one element of `play`; `together [a, b]` |
| `self.wait(d)` | `wait d` |
| `run_time`, `rate_func` | `.during d`, `.rate r` |
| `Create`, `Uncreate`, `ShowPartial` | `create n`, `uncreate n`, `trim n lo hi` |
| `Write`, `Unwrite` | `write n`, `unwrite n` |
| `FadeIn`, `FadeOut` (with shift or scale) | `fadeIn n`, `fadeOut n` (`together` with `slide` or `scale`) |
| `Transform` | `morph n e` |
| `ReplacementTransform` | `replace n m` |
| `TransformMatchingTex` | `matchTo n tex keys` |
| `MoveAlongPath` | `along n path` |
| `Rotate`, `.animate.rotate` | `turnAbout n c q`, `turn n q` |
| `.animate.shift`, `.scale`, `.set_color`; `ApplyMatrix` | `slide`, `scale`, `paint` (roles only), `applyMatrix` |
| `Indicate`, `Wiggle` | `indicate n`, `wiggle n`: acts under `thereAndBack` and `wiggle` |
| `Circumscribe`, `Flash`, `FocusOn`, `ShowPassingFlash` | a `fit` frame or a mark on the stage with `create` and `fadeOut`; helpers in package A7 |
| `ValueTracker` | `trackers`, `set x v`, `Scene.valueAt` |
| `add_updater` | a reference by name in the picture; no updater |
| `always_redraw` | an entry of `derived` |
| `MovingCameraScene` | `cameraTo`, `pan`, `zoom`, `follow` |
| `ZoomedScene` | `insets`, `.inView` |
| Rate functions | `Rate`: `smooth`, `linear`, `easeIn`, `easeOut`, `thereAndBack`, `overshoot`, `wiggle`, `css`; sine, exponential and elastic rates not supported |
| `LaggedStart`, `LaggedStartMap` | `lagged r cs`, `lagged r (names.map f)` |
| `Succession` | `seq cs` |
| `AnimationGroup` | `together cs` |
| `next_section`; manim-slides | `pause name caption`, `Scene.slides` |
| `Homotopy`, `ApplyPointwiseFunction`, `ApplyComplexFunction`, grid warps | not supported |
| `ThreeDScene` | not supported |
| Sound | not supported |

## 17. The surface, and the alternative that was not taken

The most debatable choice is how a scene is written. The design takes a record with two lists.
The alternative is a `do` block in a builder monad, as the study proposed.

```lean
-- taken
def squareToCircle : Scene Rat where
  stage := [ rect (.pt (-1, -1)) (.pt (1, 1)) |>.named `shape ]
  play :=
    [ create `shape,
      morph `shape (circle (.pt (0, 0)) (.pt (1, 0))),
      fadeOut `shape ]

-- not taken (it compiles: `PILeanTest.SceneSketch.Builder`)
def squareToCircle : Scene Rat := scene do
  add <| rect (.pt (-1, -1)) (.pt (1, 1)) |>.named `shape
  play <| create `shape
  play <| morph `shape (circle (.pt (0, 0)) (.pt (1, 0)))
  play <| fadeOut `shape
```

The `do` block is nearer to Manim's `construct`. It was not taken for these reasons:

* A picture of the core is a list of elements with modifiers. A scene as a list of elements and
  a list of clips reads the same way, and the reader learns one style.
* The block adds a word to every line and a monad to the model, and gives nothing back. A handle
  from `let sq ← add …` would be a generated name, which moves when a line is put before it; a
  name written by the author is stable, and then the `let` is not needed.
* A list is data that functions build: `dots.map fadeIn`, `lagged (1 / 5) (…)`. In a block the
  same needs a `for` loop.
* The value of the scene is in plain sight for a theorem. The stage and the play of the two forms
  above are equal (`Builder.squareToCircle_eq`), but the second must be run to be seen.

Other choices that were tried:

* **Operators.** `a ++ b` (then) and `a ∥ b` (together, scoped to `PILean.Scene`) exist. The
  samples use the lists, because a play of more than two clips reads better one clip to a line.
  `≫` was not taken: Mathlib uses it for composition in a category.
* **Centers.** `turn n q` turns about the object's own center, `turnAbout n c q` about a given
  point, after `Plane.Exact.turnAbout`. An optional argument `(about := some (-3, 0))` was
  tried and reads worse.
* **Handles.** A structure `Obj` around the name was tried and adds only a wrapper: the core
  refers to elements by `Lean.Name` everywhere.

## 18. Where this design departs from the study

1. Authoring is the record with lists; the `SceneM` builder is not taken (section 17).
2. The stage is a list of elements of one picture, not an array of named pictures. An object is a
   named element, so the acts reach scopes and inner elements by id.
3. `Derived.follow` is gone: following is a reference by name, which the core resolves.
   `derived` holds only functions of the tracked values.
4. The denotation has no floating point. A spline piece evaluates to a rational approximation, so
   `Scene.at` has one type, `Rat → Picture K`, for every scene.
5. A lagged start is by the duration of the clip before (Manim's meaning). The study's formula
   `start + i · r · d` is the theorem for clips of one duration.
6. Presence is derived from the first act of an object. There is no list of hidden objects.
7. `Role` is a type apart from `Ink`, so a paint to a fixed color cannot be written.
8. The seam belongs to the scene, and a motion inside a scene has its seam cut. The study's
   embedding of a crossfade timeline would fade wrongly under `Smil.seamLevels` (section 12).
9. A linear map is an act (`applyMatrix`), native on the web through `d`.
10. `cameraTo` interpolates the zoom factor, not the height, so that it is a native scaling.
11. A paint's cross-fade is inside a group that carries the translucency, and the lower copy is
    switched off at the end. A plain overlay is the mixture only for opaque inks.
12. A trim is not an illustration: its fractions are exact. The position of its end on a curve is
    a length.
13. A custom clip gives an element for each time and is an object with a name; a pause point has
    a name as well as a caption; `Clip.times` repeats a clip.
14. `Scene.Closes` is equality of the first and the last picture, which is decidable for every
    field with decidable equality, not only "on exact stages".

The study's claims about the code were checked. `Motion.planOn_timeline`, `anim_eq` and
`panel_anim_eq` hold for an embedded timeline as they are. Two things need change in package A2,
as the study says: `Smil.clockProblem?` compares `keyTimes` and `calcMode` too and must compare
`dur`, `begin` and `repeatCount` only; `Smil.animatedAttributes` gains `stroke-dashoffset`.

## 19. Open questions for the owner

1. **The form of a scene.** A record with a stage list and a play list, or a `do` block
   (section 17). Recommended: the record.
2. **Operators.** Keep `++` and the scoped `∥` beside `seq` and `together`, or lists only.
   Recommended: keep both, and write the guides with lists.
3. **The presence rule.** An object is absent before its first entrance, with no mark on the
   stage; or every object that enters later carries a modifier `|>.hidden`. Recommended: the
   rule; it is what a reader of Manim expects, and `Scene.at 0` shows the result.
4. **Turns about the object's own center.** Allow `turn n q` and list it as an illustration where
   the core measures the center, or allow only `turnAbout`. Recommended: allow both.
5. **A scene that does not loop, on the web with scripts off.** It would play once when the page
   loads, perhaps before the reader sees it. Recommended: every web file repeats; a scene with
   `loop := none` holds its last picture for a second and restarts with a crossfade on the web,
   and plays once in video and GIF. With scripts on, the controls start it when it comes into
   view.
6. **Motion along a path on the web.** Sampled key frames, or the native `animateMotion` element
   (a fifth kind of animation element in the files). Recommended: sampled first; `animateMotion`
   after the browser checks exist.
7. **Spline rates.** Keep `Rate.css` (the look of the existing motions, as an illustration), or
   polynomial rates only. Recommended: keep it; TDCSG's motions keep their easing.
8. **Default times.** Clips 1 second, fades 1/2, waits 1, and no default lag ratio (it is
   written each time). Recommended as stated; the style sheet may change the numbers.
9. **The end of a scene as a slide.** Slides are the pause points only, or the end is always one
   more. Recommended: pause points only, with a warning when a scene with pause points does not
   end on one.
10. **Numbers.** Scenes over any field `K`, as pictures are, or over the rationals only.
    Recommended: any field; a `Scene Float` is an illustration throughout.
11. **Names of the fields.** `stage`, `play`, `derived`, `trackers`. Recommended as they are;
    `derived` could be `redrawn` or `dependent`.

## 20. What packages A0 to A2 will find hard

**A0 (scene core).**

* The state is a fold over the cues. The statements of section 13 need two lemmas first: a cue
  that has ended gives its final progress at every later time, and the insertion sort keeps the
  order of the play among cues of one start.
* "From the present value" (fade, trim, tracked value) is the value at the start of the clip only
  when no other act runs on the channel. A0 either proves the statements under the no-overlap
  check, or records the value at the start in the state.
* Every function and theorem on `Clip` is a mutual structural recursion with its list form
  (the type is nested through `List`). `Clip.times` multiplies the cues.
* `decide` on a scene normalizes many rationals in the kernel. `row_closes` takes seconds; the
  reel's scenes are larger. A0 needs a faster path to `Closes` (a comparison of states before the
  pictures are built).
* The own-center pivot and following by name wait for items 1 and 2 of section 15.

**A1 (motion as a clip).**

* `Motion.planOn` takes the phase at each boundary; the embedded timeline has up to two more
  boundaries, and the phases must be extended with it.
* The seam: the proof of statement 8 of section 13, and a writer path that gives the bytes of
  today for `embed 0 0` with a crossfade.
* The checks of `MotionOutput` (`writerDiff`, the rest tolerance) expect the motion's own
  timeline; they must run on the embedded one.
* `motionElem` needs the plane figures as elements of the core (package R1), and a rule for the
  in-between of a step at a rational time: the easings of motions are floating-point control
  values, written to six decimals; the rational of the written text is the natural choice.

**A2 (web writer).**

* One clock with a `keyTimes` list for each element; key times that coincide (a clip of no
  duration, two clips that meet) need the gap of `Smil.spreadList`.
* Nested transformation groups for a pose whose steps start at different times; ids when an
  element is written twice (paint, layer), with `Animation.prefixIds`.
* Trim on an outline that is dashed, has several subpaths, or has tips; trim with a fill.
* The size of the files for sampled objects, and the choice of the key count for 0.05 px.
* The snapshot evaluator must follow SMIL for nested groups, splines and discrete steps closely
  enough to stand for the browsers; the browser checks decide where it differs.
* The controls are outside the SVG. They need an inline SVG or an accessible document, a script
  that is shared by all pages, and a behavior for reduced motion and for scripts off that the
  manual and the site both follow.
