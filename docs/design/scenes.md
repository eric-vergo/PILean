# The scene model

This note describes PILean's scene model as it is built: one model of animation over the picture
core (`docs/design/picture-core.md`). The modules are `PILean/Scene/Rate.lean` (rates),
`Basic.lean` (the types), `Clip.lean` (times and combinators), `Semantics.lean` (the denotation,
the problems and the table of clips), `Build.lean` (the surface) and `Proofs.lean` (what is
proved of every scene); `import PILean.Scene` gives all of them. The sample scenes and the scenes
of the reel are in `PILeanTest/Scenes.lean`, and their checks and theorems in
`PILeanTest/SceneChecks.lean`.

The writers (web, bake, video, slides), the key-frame motions as clips, the morph, the formulas,
the camera that follows and the insets are later packages (A1 to A9). They read the values that
this note describes and agree with `Scene.at`.

## 1. A scene in one page

```lean
def movingAround : Scene Rat where
  title := "A square moves around"
  stage := [ box (-1, -1) (1, 1) |>.tint |>.named "square" ]
  play :=
    [ slide "square" (-3, 0),
      paint "square" (.accent 1),
      scaleAbout "square" (-3, 0) (3 / 10),
      turnAbout "square" (-3, 0) (1 / 10) ]
```

| Part | Type | What it is |
|---|---|---|
| Stage | `List (Picture.Elem K)` | The elements of a picture. A named element is an object. |
| Play | `List (Scene.Clip K)` | Clips, one after the other. `together` and `lagged` group clips. |
| Denotation | `Scene.at : Scene K → Rat → Picture K` | The picture at each rational time, in seconds. |
| Outputs | web SVG, GIF and APNG, video, slides | Each is `Scene.at` at some times, drawn by the picture core. |

A scene is a value over the numbers `K` of its pictures, as a picture is. Times are rational
numbers of seconds. A turn is a rational fraction of a full turn. A scene over the rationals has
no floating-point number, and neither has its denotation.

Other fields of `Scene`: `trackers` (named rationals with start values), `derived` (elements that
are functions of the tracked values), `insets`, `frame` (the camera at the start: 16 by 9, eight
units high, about the origin), `loop` (`none`, a cut, or a crossfade of `d` seconds), `fps` (of
the baked outputs), `poster` (the time of the still for reduced motion), the `styles`, `shapes`
and `pics` of the pictures, `width`, `title` and `description`.

## 2. Objects

An **object** is a named element of the stage: a leaf by its name, a scope by its name, an
element inside a named scope by its full id (`"group.d2"`). A clip names its object by this id, a
string, as the picture core names elements. There is no handle: the name that the picture gives
is the handle. An element of `derived` with a name is an object too.

`Scene.at` changes each object by its state, a `Delta`: whether it is on the stage, its shape if
a clip replaced it, its pose (a list of exact moves), its place on a path, its opacity, the drawn
part of its outline, its paints and its layer. `Delta.apply` writes them into the element: the
pose as the steps of one transformation of the element (a wrapper for a leaf, the scope's own
steps for a scope; the id does not change), the others as changes of style.

**Presence.** An object whose first act is an entrance (`create`, `write`, `fadeIn`, `appear`) is
not on the stage before that act starts; so is the target of a replacement, and the object of a
key-frame motion or of a custom clip. Every other object is on the stage from the start. An object
of which nothing is drawn (absent, transparent, or with an empty drawn part) stays its own element
at opacity 0, whatever its pose is: its names stay, so an element that refers to it still
resolves, and two states that draw the same thing give equal pictures.

**Parts of a formula** are named under the formula: `part "eq" "c^2"` is the id `"eq.c^2"`.
`Scene.at` reaches a part by `Picture.modifyPart`; a part takes a paint, and another act on a part
is a problem (`partAct`) until package A6 gives the parts their shapes.

## 3. Clips and combinators

`Clip K` is an inductive type with no hidden state.

| Clip | Written | Duration that it takes when none is written |
|---|---|---|
| An act on an object | `create n`, `slide n v`, … (section 5) | 1 second (`clipDur`); a fade 1/2 (`fadeDur`); `appear`, `vanish`, `become`, `toLayer` 0 |
| A tracked value goes to a value | `set x v` | 1 second |
| A camera move | `cameraTo c h`, `pan v`, `zoom k`, `follow n` | 1 second |
| A wait | `wait`, `wait d` | 1 second, or `d` |
| A pause point | `pause name caption` | 0 |
| Sequence | `seq [a, b, c]`, `a ++ b` | the sum |
| Together | `together [a, b, c]`, `a ∥ b` (scoped) | the longest |
| Lagged starts | `lagged r [a, b, c]` | each starts when the one before it has run for the fraction `r` of its duration |
| Repeats | `c.repeated n` | `n` times the duration |
| A key-frame motion | `motion n m` (`Scene.Embedded`) | the duration of the motion |
| A function of time | `custom n d f` | `d` |

The play is a list: its clips are a sequence without a word for it.

Modifiers follow a clip, as the modifiers of the picture core follow an element:

* `c.during d`: a leaf clip takes `d` seconds; a group is stretched to `d` seconds
  (`Clip.stretch`).
* `c.rate r`: every act, tracked value and camera move of `c` takes the rate `r`.
* `c.speed k`: every duration divided by `k`; a speed that is not positive gives an invalid clip.
* `c.repeated n`, `c.reverse`, `c.inView v`.

**Times come from the tree.** `Clip.dur` is defined by recursion on the clip, and `Clip.cues s c`
gives every leaf clip with its start when `c` starts at `s`. A rate never changes a start or an
end (`Clip.rate_dur`). A negative duration counts as zero and is a problem.

**Reverse.** `c.reverse` runs `c` backward: its clips in the opposite order of time, each act
undone by its inverse (`Act.inverse?`) under the reversed rate (`Rate.reversed`). A clip and then
its reverse return every moved object to its place, and an entrance is reversed into its exit. An
act that goes to a value from the present one (a fade to an opacity, a trim, a paint, a morph, a
tracked value, a camera move to a frame) has no reverse: the result is an invalid clip, which is a
problem of the scene.

**Loops.** `Scene.loop : Option Scene.Seam`: `none` plays the scene once, `some .cut` jumps from
the end to the start and needs `Scene.Closes` (else the problem `notClosed`), `some (.crossfade d)`
adds `d` to the cycle (`Scene.cycle`).

## 4. Rates

A `Rate` gives the progress of an act as a function of the fraction of its clip's time. It is a
list of knots `(time, value, piece)`: the times increase strictly and end at 1; the progress
starts at 0 and goes through the values; a piece eases the way from the knot before.

| Piece | Meaning | At a rational time |
|---|---|---|
| `poly ys` | the polynomial with the Bernstein coefficients `0`, `ys`, `1` (`Piece.cubic y₁ y₂` is `poly [y₁, y₂]`) | exact: a rational, by the algorithm of de Casteljau |
| `spline x₁ y₁ x₂ y₂` | `cubic-bezier(x₁, y₁, x₂, y₂)` of CSS | a rational approximation, by 24 halvings; not exact |

`Rate.eval` is a rational for both pieces, so the denotation has one type. A rate with a spline
piece is not exact (`Rate.exact`), and a clip under it is an illustration between its ends.

| Rate | Knots | Manim |
|---|---|---|
| `Rate.smooth` (the default) | smoothstep `3x² − 2x³` | `smoothstep`; stands for `smooth` |
| `linear`, `easeIn`, `easeOut` | `x`, `x²`, `1 − (1 − x)²` | `linear` |
| `smoother`, `smoothest` | degrees 5 and 7 | `smootherstep`, `smoothererstep` |
| `powIn n`, `powOut n` | `xⁿ⁺¹`, `1 − (1 − x)ⁿ⁺¹` | the quad, cubic, quart and quint easings |
| `rushInto`, `rushFrom`, `doubleSmooth` | parts of smoothstep | stand for `rush_into`, `rush_from`, `double_smooth` |
| `thereAndBack`, `thereAndBackWithPause p` | `(1/2, 1)`, `(1, 0)` | `there_and_back` |
| `overshoot by_` | `(7/10, 1 + by_)`, `(1, 1)` | |
| `wiggle` | `(1/4, 1)`, `(3/4, −1)`, `(1, 0)` | |
| `runningStart`, `lingering`, `backIn`, `backOut`, `bounceOut` | polynomial pieces | `running_start`, `lingering`, the back and bounce easings |
| `css x₁ y₁ x₂ y₂`, `standard` | one spline piece; not exact | the easings of the existing motions |
| `r.squish a b`, `r.scaled k`, `r.reversed` | rates made from rates | `squish_rate_func`, `not_quite_there` |

An overshoot and a return are knots, not control values outside `[0, 1]`, so the timing of an
overshoot is exact: `Rate.overshoot.eval (7 / 10) = 11 / 10`. The final progress `Rate.final` is
where the act ends: 0 for `thereAndBack`, so the object is back in its state before the clip.

Rates by sine, exponential, circular and elastic functions are not supported: their values at
rational times are not rational, and they need the platform's mathematics library.

## 5. Acts

An `Act K` is data with no function inside. At the progress `p` of its clip, an act is done to
the fraction `p`. "Exact" means that the state at every rational time under an exact rate is a
value with parameters in the field that a theorem can state.

| Act | Clip | At the progress `p` | Channel | Between its ends |
|---|---|---|---|---|
| Turn | `turnAbout n c q`, `turn n q` | the move `turn (q · p) c` | pose | exact |
| Slide | `slide n v` | `shift (p · v)` | pose | exact |
| Scale | `scaleAbout n c k`, `scale n k` | scaling by `1 + (k − 1) p` about `c` | pose | exact |
| Linear map | `applyMatrix n a b c d` | the map `(1 − p) I + p M` | pose | exact |
| Along a path | `along n path`, `alongPart n path lo hi` | the origin of the object at the fraction `lo + (hi − lo) p` of the length of the path | pose | illustration (`length`) |
| Fade | `fadeIn n`, `fadeOut n`, `fade n to` | the opacity | opacity | exact |
| Trim | `create n`, `uncreate n`, `trim n lo hi` | the drawn fractions of the outline; the fill has the opacity of the drawn fraction | trim | exact |
| Morph | `morph n e`, `replace n m` | the two shapes cross-fade (package A5 matches their points) | shape | illustration (`between`) |
| Paint | `paint n role` | the mixture of the present ink and the role, at `p` | paint | exact |
| Layer | `toLayer n l` | the layer | layer | exact |
| Become, enter, exit | `become n e`, `appear n`, `vanish n` | from the start of the clip | shape, presence | exact |
| Write | `write n`, `unwrite n` | the strokes and the text fade in with the drawn fraction | trim | illustration (`glyphs`) |
| Matching morph | `matchTo n tex keys` | the two formulas cross-fade (package A6 matches the parts) | shape | illustration (`glyphs`) |

A turn or a scaling that names no center (`turn`, `scale`) is about the center of the object's
box, moved by the pose so far. The center is exact when the coordinates of the object give it
(`centerOf?`: nodes, named coordinates, paths of straight lines between points, circles); else
the act is a problem (`noCenter`) and no picture is written.

A paint goes only to a `Role` of the theme (`ink`, `faint`, `page`, `accent k`, `series k`,
`named n`); the type has no fixed color, so a scene cannot state one, and one scene draws in the
light and in the dark theme.

There are no warps: no act deforms an object point by point. Manim's `Homotopy`,
`ApplyPointwiseFunction` and grid warps are not supported.

**Emphasis** is made of acts: `indicate n` is a scaling and a paint to the highlight together
under `thereAndBack`; `wiggle n` is a small turn under `Rate.wiggle`; `pulse n` is a scaling and
`flash n` a paint under `thereAndBack`. Each returns the object to its state. `growFrom n c` and
`shrinkTo n c` are a scaling about a point with a fade.

**Shapes that turn.** `box lo hi` is a rectangle as a polygon through its four corners.
`Picture.rect` with two points as corners turns with its scope too (section 15).

## 6. Trackers and dependent elements

A tracker is a named rational with a start value: `trackers := [("x", -2)]`. The clip `set "x" 3`
moves it from its present value. `Scene.valueAt x t` is its value: a rational function of time
under an exact rate.

A dependent element is a pure function of the tracked values: `derived` is a list of functions
`(String → Rat) → Elem K`, drawn after the stage. This is Manim's `always_redraw`. There is no
updater that runs frame by frame: the picture at `t` is the functions applied to the values at
`t`. A clip can act on a dependent element by its name.

**Following is a reference by name.** A label placed beside an object by `beside` follows it,
because `Scene.at` resolves the picture again at each time. An element of the stage that refers
to an object follows it in the same way (the segment of `linkedDots`).

## 7. Camera and insets

The camera is a `Frame`: a center, a height and an aspect ratio, all rational. `Scene.at` puts the
frame's box into `Picture.view` and sets `Picture.scaleLengths`, so strokes scale with the zoom.

| Clip | At the progress `p` | In the scene core |
|---|---|---|
| `pan v` | the center moves by `p · v` | exact |
| `zoom k` | the height is divided by `1 + (k − 1) p` | exact |
| `cameraTo c h` | the center goes to `c` linearly; the zoom factor `1 / height` goes to `1 / h` linearly | exact |
| `follow n` | the center is the center of the object `n` | declared: an illustration (`follow`); the frame is left as it is until package A7b |
| `c.inView v` | the same moves for the inset `v` | declared: package A7b draws insets |

The sample `tangent` pans with its point under the rate of the tracked value, so the abscissa of
the center of the view is the abscissa of the point at every time of the pan (a check).

## 8. Pause points, slides and the poster

`pause name caption` marks a time and takes none. `Scene.pauses` lists the pause points with
their times; `Scene.slides` gives the picture at each, with its caption. Two pause points of one
name are a problem. The still for reduced motion is the picture at `Scene.poster`, by default at
the end.

## 9. The denotation

```lean
def Scene.at (s : Scene K) (t : Rat) : Picture K
```

1. The cues of the play (`Scene.cues`) are put in the order of their starts (`sortCues`, an
   insertion that keeps the order of the play among cues of one start).
2. `Scene.prepare` makes, once for every time, a track for each object that a cue names (its
   cues, its center on the stage, whether it is on the stage at the start), the cues of each
   tracked value and of the camera, the objects of motions and custom clips that the stage does
   not have, and the parts of formulas that a cue names.
3. At the time `t` (brought into `[0, dur]`), the cues of a track that have started change the
   object's `Delta` in order, each at its progress (`progress`: 0 at the start, the rate's value
   inside, `rate.final` from the end on and for a clip of no duration). Tracked values and the
   frame are made the same way.
4. The picture is the stage and the dependent elements at the tracked values, with the frame as
   its view, and each object changed by its `Delta` in one pass (`Elem.applyAt`). A check states
   that this pass gives the picture that one `Picture.modify` for each object gives.

The definition is structural: no well-founded recursion and no floating point, so the kernel
evaluates it and `decide +kernel` proves statements about the samples. `Scene.atAll` is the same
pictures with the scene prepared once (`Scene.atAll_eq`).

**Overlaps have a defined result.** Moves on the pose compose: two acts on the pose at one time
are two moves, in the order of their starts and then of the play, and moves of one kind about one
center merge (`pushMove`). Two acts on another channel of one object at one time also have a
defined result: each goes from the value that the acts before it leave at that time. The scene
reports them (`overlap`) all the same, because the author rarely means it.

**Problems.** `Scene.problems` reports an object, a tracked value or an inset that the scene does
not have, a negative duration, a rate whose knots are out of order or do not end at 1, two acts
on one channel of one object at one time, two pause points of one name, an invalid clip (a
reverse that does not exist, a speed that is not positive), a turn or a scaling about a center
that the field does not give, and an act other than a paint on a part of a formula.
`Scene.check` adds `notClosed` for a loop with a cut that does not close. A scene with a problem
is not written. The pictures have their own problems (`Picture.problems`), which the checks read
at every boundary of every sample.

## 10. Outputs

Every output is `Scene.at` at some times.

| Output | Times | Writer |
|---|---|---|
| Web: animated SVG | every time, by the browser's interpolation between key times | `Scene/Web.lean` (A2) |
| GIF, APNG, PNG sequence | `i / fps` for each frame `i` (`Scene.frameTimes`, `Scene.frame'`) | A3 |
| Video with exact frames | the same | A4, written in Lean |
| Slides | the pause points (`Scene.slides`) | A8 |

The boundaries of a scene (`Scene.boundaries`: 0, the duration, and the start and the end of every
cue) are the key times that a web writer needs: between two neighbors no clip starts or ends
(`Scene.segments_tile`, `Scene.mem_boundaries`). The rest of the design of the outputs (the
animated attributes, the cross-fade of a paint in a group, the sampled objects, the light and
dark classes, the controls of a page) is the input of package A2 and is not repeated here.

## 11. Key-frame motions as a clip

`Clip.motion name m` plays the slot `m : Scene.Embedded K` as the object `name`: a duration, the
times of its key frames, and the element at each time. The object enters on the first key and
stays on the last. Package A1 fills the slot from `Plane.Motion` and `Plane.MotionPanels` with
their key frames, steps and proofs unchanged, by the embedding of their timeline
(`Anim.Timeline.embed`), and with the gate that the motion files of PILean and TDCSG stay the same
byte for byte. A motion is exact at its key frames and an illustration between them (`keyFrames`).

## 12. Statements

Every statement below is proved in `PILean/Scene/Proofs.lean` with the standard axioms; none has a
hypothesis that no scene meets, and `PILeanTest/SceneChecks.lean` uses each on a scene.

| Statement | Name |
|---|---|
| No clip lasts less than zero | `Clip.dur_nonneg`, `Scene.dur_nonneg` |
| The clips of a sequence tile it | `Clip.spansSeq_tile`, `Scene.steps_tile` |
| Every cue of a clip starts and ends inside the clip | `Clip.cues_bounds` |
| In a lagged group of clips of one duration `d`, clip `i` starts `i · (r · d)` after the group | `Clip.lagStarts_uniform` |
| Ratio 1 is the sequence, ratio 0 the clips together | `Clip.cuesLag_one`, `Clip.cuesLag_zero`, `Clip.lagDur_one`, `Clip.lagDur_zero` |
| A rate, and the reverse, keep the duration | `Clip.rate_dur`, `Clip.reverse_dur` |
| The boundaries increase strictly from 0 to the duration; the segments tile the scene | `Scene.boundaries_pairwise`, `boundaries_head`, `boundaries_last`, `segments_tile` |
| The start and the end of every cue are boundaries | `Scene.mem_boundaries` |
| The cues are sorted by start, none is lost, and cues of one start keep the order of the play | `sortCues_sorted`, `mem_sortCues`, `sortCues_filter` |
| The progress is 0 at the start, the final progress from the end | `Rate.eval_zero`, `Rate.eval_of_one_le`, `progress_start`, `progress_of_stop_le` |
| At each knot, a rate of polynomial pieces has the knot's value | `Rate.eval_knot` |
| Smoothstep and the linear rate as polynomials; smoothstep is monotone in `[0, 1]` | `Rate.smooth_eval`, `Rate.linear_eval`, `Rate.smooth_mono`, `Rate.smooth_mem` |
| A cue not started changes nothing; an ended cue has its final effect | `Cue.applyTo_of_lt`, `Cue.applyTo_of_stop_le` |
| The pose while a clip runs is the clip's move after the final moves of the clips before | `Track.at_split`, `Scene.poseAt_split`, `Act.step_pose_turn`, `_slide`, `_scale`, `_apply` |
| Where no clip runs, the picture does not change | `Scene.at_rest` |
| Before the start the first picture, after the end the last | `Scene.at_of_le_zero`, `Scene.at_of_dur_le` |
| Frames and the baker's pictures are `Scene.at` | `Scene.frame'_eq`, `Scene.atAll_eq` |
| Free paths under exact moves have no floating part at any rational time | `Scene.at_inexact_nil` |
| While an illustration runs, the scene does not claim an exact picture | `Scene.standingAt_of_floating` |

Statements about the samples (`PILeanTest/SceneChecks.lean`): `row_closes`,
`spinningLine_closes`, `linkedDots_closes` (`decide +kernel`); `movingAround_pose` at one time and
`movingAround_turn` at every rational time of its last clip; `exactClock_minute` and
`exactClock_hour` at every rational time; `tangent_value`; `pythagoras_pauses`; `row_starts`;
`row_segments_tile`; `tour_exact`; `groupToTarget_arrives`; `underHyperbola_area`;
`minimumSeeker_arrives`, `minimumSeeker_rest`; `bounceOut_knots`;
`squareToCircle_morph_not_exact`.

`Scene.Closes` is `s.at s.dur = s.at 0`, decidable for every field with decidable equality. It
is sufficient and not necessary: a figure that a turn maps onto itself closes for the eye and not
for `Closes`; such a loop takes a crossfade. `Scene.closes_of_stateAt_eq` gives it from the states.

## 13. What a scene can claim

A theorem linked to a scene is a statement about the value: about `s`, `s.at t`, `s.poseAt n t`,
`s.valueAt x t`, `s.frameAt t`, `s.pauses`, `s.cues` or `s.Closes`. A page may say "linked" of:

* the objects of the stage and the declared acts with their exact parameters;
* the start, the end and the rate of every clip, and the captions;
* the still at every pause point, with everything that the picture core can state of a picture;
* the pose, the opacity, the drawn fraction and the tracked values at a stated rational time, or
  at every rational time of a clip, for exact acts under exact rates.

What a web file shows between two key times is the browser's interpolation, and what a frame shows
is pixels. Both are tested by the writers' packages and never proved.

**The table of clips.** `Scene.table` has a row for each leaf clip: its times, its object, its
kind, and the reasons that it is an illustration between its ends (`Why`): `spline`, `length`,
`between`, `glyphs`, `follow`, `sampled`, `keyFrames`. `Scene.inexact` lists the rows with a
reason. A clip is exact at its start and at its end (`Row.not_floatingAt_start`,
`Row.not_floatingAt_stop`), and a key-frame motion at its key frames.

**The standing at a time.** `Scene.standingAt s t` has the floating parts that the picture core
finds in `s.at t` (`Picture.inexact`; a turn that the field does not hold is one) and the clips
that are illustrations at `t`. The scene claims an exact picture at `t` only when both are empty;
a clip that is an illustration cannot be hidden by an exact picture
(`Scene.standingAt_of_floating`). A scene with neither takes its standing from its theorem as a
picture does; a scene with some takes the fifth standing, and its page shows the table of clips
(package A9).

**What a scene-level statement cannot say.** The statements are about values, not about what a
reader sees. A picture with exact marks can still be drawn so that a mark is not seen; the picture
core lists these routes (`docs/design/picture-core.md`, section 12), and a scene reaches several
of them by its acts, at any time:

1. a fade to opacity 0, or an object that has exited, is drawn at opacity 0 and keeps its marks;
2. a trim to an empty part, `uncreate`, and `unwrite` leave the marks with nothing drawn;
3. a paint to the role `page` draws a mark in the color of the page;
4. an object that moves over another, or a change of layer, covers marks under it;
5. a camera move (`pan`, `zoom`, `cameraTo`) can leave marks outside the view, and a zoom can
   make the picture small;
6. a morph, a replacement and `become` change the shape that the marks describe;
7. the dependent elements and a custom clip draw what their functions give.

So "the pose of `n` at `t` is `m`" can be true while `n` is invisible at `t`. Nothing in the scene
core refuses these routes. The trust package (A9) is to refuse them for a clip that is linked: in
the times of a linked statement, the object is to be present, not transparent, not trimmed to
nothing, not in the color of the page, not covered, and inside the view. The core gives what such
a rule reads: `Scene.deltaAt`, `Delta.visible`, `Scene.frameAt`, the table of clips, and the
picture at each boundary.

## 14. Cost

`PILeanTest.SceneChecks.printCost` measures a scene of 300 squares and 1,500 cues (each square
enters, slides, turns as it is painted, and exits, with lagged starts), on the machine of the
author (Apple M2 Ultra):

| Step | Time |
|---|---|
| `Scene.prepare` (sorting 1,500 cues, making 300 tracks) | about 27 ms |
| `Scene.at` with the scene prepared once (`Scene.atAll`), each picture | about 2.3 ms |
| `Scene.at` called alone (it prepares the scene each time), each picture | about 28 ms |
| `Picture.plan` of one picture (for comparison) | about 45 ms |
| `Picture.drawing` of one picture (for comparison) | about 22 ms |

A baker calls `Scene.atAll`, so the state of a scene costs a few percent of the drawing of its
picture. Incremental evaluation can come later in three steps, each justified by a proved
statement: (1) keep, for each track, the state that its ended cues leave (`Track.at_split`: the
cues that have ended act only through their final effects), so a frame folds only the cues that
run; (2) between two boundaries no clip starts or ends (`Scene.segments_tile`,
`Scene.mem_boundaries`), so the running cues change only at boundaries, and where none runs the
picture is the same (`Scene.at_rest`); (3) an object whose `Delta` did not change keeps its
element, so the picture core can resolve and draw only what changed (package A3). The sort of the
cues is an insertion, quadratic in the number of cues; a stable merge sort can replace it if
scenes become much larger.

## 15. What the scene core uses of the picture core

* `Picture.modify` and one pass over the elements by id (`Elem.applyAt`); the ids do not change
  when an element is put in an unnamed scope or its style changes.
* Exact transformations: `Xform.Step` with rational turns; a pose is a list of steps of one scope.
* `Xform.Step.origin (.along path t)` for the place of an object on a path, as the last step of
  the object's own scope.
* The style fields `opacity`, `trim`, `fillOpacity`, `textOpacity`, `layer`, and `Ink.mix` of two
  roles; the scope's opacity for a group.
* `Picture.view` and `Picture.scaleLengths` for the camera.
* `Picture.modifyPart` for the parts of a formula.
* `Picture.inexact`, `Picture.problems` and the drawing's errors.

Two defects of the picture core were found with the samples and fixed here, each with a check
that compares the drawing over ℚ with the exact plan over ℚ(√2), where eighth turns are exact
(`PILeanTest.PictureRender.exactPlanChecks`):

1. `Picture.rect` took its two other corners in the coordinates of the picture, so a rectangle
   under a turn by an eighth became a line. With two points as corners, the corners are now in
   the coordinates of the scope.
2. A scope placed at a name (an `origin` step) inside a wrapper with steps was drawn at the
   unmoved name, while the plan moves the name with the wrapper. Such a scope is now the problem
   `misused`, and the scene core puts the place last in the object's own scope, where the plan
   and the drawing agree.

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
| `GrowFromPoint`, `GrowFromCenter`, `ShrinkToCenter` | `growFrom n c`, `shrinkTo n c` |
| `Transform`, `ReplacementTransform` | `morph n e`, `replace n m` |
| `TransformMatchingTex` | `matchTo n tex keys` |
| `MoveAlongPath` | `along n path`, `alongPart n path lo hi` |
| `Rotate`, `.animate.rotate` | `turnAbout n c q`, `turn n q` |
| `.animate.shift`, `.scale`, `.set_color`; `ApplyMatrix` | `slide`, `scale`, `scaleAbout`, `paint` (roles only), `applyMatrix` |
| `Indicate`, `Wiggle`, `Flash` | `indicate n`, `wiggle n`, `pulse n`, `flash n` |
| `ValueTracker` | `trackers`, `set x v`, `Scene.valueAt` |
| `add_updater`, `always_redraw` | a reference by name; an entry of `derived` |
| `MovingCameraScene` | `cameraTo`, `pan`, `zoom`; `follow` (package A7b) |
| `ZoomedScene` | `insets`, `.inView` (package A7b) |
| Rate functions | `Rate`; sine, exponential and elastic rates not supported |
| `LaggedStart`, `LaggedStartMap` | `lagged r cs`, `lagged r (names.map f)` |
| `Succession`, `AnimationGroup` | `seq cs`, `together cs` |
| `next_section`; manim-slides | `pause name caption`, `Scene.slides` |
| `Homotopy`, `ApplyPointwiseFunction`, grid warps | not supported |
| `ThreeDScene`, sound | not supported |

## 17. Choices of the surface

The owner approved the form of a scene on 2026-12-11: a record with a stage list and a play list,
with names as strings. These choices were then taken as the design recommended:

* `++` (then) and the scoped `∥` (together) exist beside `seq` and `together`; the samples use
  the lists.
* The presence rule: an object is absent before its first entrance; there is no `hidden` list.
* Both `turn n q` (about the object's own center, exact where its coordinates give the center,
  else a problem) and `turnAbout n c q`.
* Spline rates (`Rate.css`) are kept, as illustrations.
* Default times: clips 1 second, fades 1/2, waits 1; no default lag ratio.
* Slides are the pause points only.
* Scenes over any field `K`; a `Scene Float` is an illustration throughout.
* The field names `stage`, `play`, `trackers`, `derived`.

Choices that the build made where the design left room are listed for the owner in the report of
package A0: the camera of the sample `tangent` (a pan in place of `follow`), the parameters of the
emphasis helpers, the rule for a scope placed at a name under a moving wrapper, and the rectangle
that turns with its scope.
