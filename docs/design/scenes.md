# The scene model

This note describes PILean's scene model as it is built: one model of animation over the picture
core (`docs/design/picture-core.md`). The modules are `PILean/Scene/Rate.lean` (rates),
`Basic.lean` (the types), `Clip.lean` (times and combinators), `Near.lean` (rational values near
numbers that the field does not hold), `Effect.lean` (the drawing of effects), `Semantics.lean`
(the denotation, the problems and the table of clips), `Number.lean` (displayed numbers),
`Build.lean` (the surface) and `Proofs.lean` (what is proved of every scene); `import PILean.Scene`
gives all of them but the proofs. The sample scenes and the scenes of the reel are in
`PILeanTest/Scenes.lean`, their checks in `PILeanTest/SceneChecks.lean` (which does not import the
proofs) and their theorems in `PILeanTest/SceneTheorems.lean`; the scenes with a camera that
follows, insets, trails, numbers and effects are in `PILeanTest/SceneCamera.lean`, with
`SceneCameraChecks.lean` and `SceneCameraTheorems.lean`.

The shapes between the ends of a morph, the writing of a formula and the parts of a formula are in
`PILean/Path/Morph.lean` (the matcher) and `PILean/Path/Tween.lean` (section 5), with their checks
in `PILeanTest/Morphs.lean`.

The writers of GIF, animated PNG, PNG files, video and slides are `PILean/Scene/Bake.lean`,
`Video.lean` and `Slides.lean`; the writer of one animated SVG file for a page is
`PILean/Scene/Web.lean`, with `Track.lean` and `Drawn.lean`. No function makes a clip from a
key-frame motion yet (section 11). All of them read the values that this note describes and agree with `Scene.at`.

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
are functions of the tracked values), `insets`, `trails` (section 6), `frame` (the camera at the start: 16 by 9, eight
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
pose and the place as the steps of one transformation of the element (a wrapper for a leaf, the
scope's own steps for a scope; the id does not change), the others as changes of style.

**Presence.** An object whose first act is an entrance (`create`, `write`, `fadeIn`, `appear`) is
not on the stage before that act starts; so is the target of a replacement, and the object of a
key-frame motion or of a custom clip. Every other object is on the stage from the start.

**Objects that are not drawn.** An object of which nothing is drawn (absent, transparent, with an
empty drawn part, or not yet written) stays its own element at opacity 0, with its shape, its
pose and its place. Its names stay where the object is, so an element that refers to it does not
move when the object exits: a segment between two dots stays where the first dot was when that
dot fades out.

**Parts of a formula** are named under the formula: `part "eq" "c^2"` is the id `"eq.c^2"`. A part
is what the typesetter sets as one: a symbol, a number, a group, a command with its arguments, or
one of these with its scripts. Spaces do not count. `part "eq" "3"` is every `3` of the formula, and
`part "eq" "3" 2` (the name `3#2`) is the second one in the order of reading. A run of terms
(`7 - 3`) is no part, unless the formula tags it: `\htmlId{rest}{7 - 3}` is the part `#rest`.
`Picture.hasPart` reads this from the source text.

A part takes a paint, a fade, a turn, a slide, a scaling, an entrance, an exit, `write` and
`unwrite`, and so `indicate`; another act on a part (a morph, a place on a path, a layer) is the
problem `partAct`. An act on a part is on the text that the formula has when the act starts: a part
or an occurrence that this text does not have is `unknownObject`, and when the formula gets another
text, the states of the parts of the text before do not pass to it (`PartTrack`). A
name can have a dot: `eq.0.5` is the part `0.5` of `eq`. A paint and an opacity are changes of
style of the part (`Elem.part`), and are exact. The place of a part is the typesetter's, so a move
or a scaling of a part is an illustration (`glyphs`). `fit "k" [part "eq" "c^2"]` is a box around a
part, and `morph "k" (fit "" [part "eq" "b^2"])` takes it to another. The built-in lettering has no
parts: it draws the whole text, and an act on a part is then in the picture but not in the
drawing.

## 3. Clips and combinators

`Clip K` is an inductive type with no hidden state.

| Clip | Written | Duration that it takes when none is written |
|---|---|---|
| An act on an object | `create n`, `slide n v`, … (section 5) | 1 second (`clipDur`); a fade 1/2 (`fadeDur`); `appear`, `vanish`, `become`, `toLayer` 0 |
| A tracked value goes to a value | `set x v` | 1 second |
| A camera move | `cameraTo c h`, `pan v`, `zoom k` | 1 second |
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
* `c.repeated n`, `c.reverse`.

**Times come from the tree.** `Clip.dur` is defined by recursion on the clip, and `Clip.cues s c`
gives every leaf clip with its start when `c` starts at `s`. A rate never changes a start or an
end (`Clip.rate_dur`). A negative duration counts as zero and is a problem.

**Reverse.** `c.reverse` runs `c` backward: its clips in the opposite order of time, each act
undone by its inverse (`Act.inverse?`) under the reversed rate (`Rate.reversed`).

* A move (a turn, a slide, a scaling, a linear map) is undone for every rate, also one that does
  not end at 1: a clip and then its reverse return the object to its place.
* An act that sets a value from its progress alone (a move along a path, an entrance, an exit) is
  undone only when its rate ends at 1; under another rate its reverse is an invalid clip.
* An act with no transition (`appear`, `vanish`) is undone at the end of its reversed clip, the
  time at which it was done, seen backward.
* An act that goes to a value from the present one (a fade to an opacity, a trim, a paint, a
  morph, a change of layer, a tracked value, a camera move to a frame) has no reverse: an invalid
  clip, which is a problem of the scene.
* Clips together, or with lagged starts that overlap, of which two move one object have no
  reverse either: the moves of a pose compose in the order of their starts, and the inverse
  moves, which start in the opposite order of the ends, would not undo them (a slide and a
  scaling that run together, reversed, leave the object displaced). Clips in sequence, and
  clips together that move other objects, have a reverse.

**Loops.** `Scene.loop : Option Scene.Seam`: `none` plays the scene once, `some .cut` jumps from
the end to the start and needs `Scene.Closes` (else the problem `notClosed`), `some (.crossfade d)`
adds `d`, which must be above 0 (else the problem `badValue`), to the cycle (`Scene.cycle`). A time
inside the seam of a crossfade gives the last picture from `Scene.at`; the writers fade the last
picture out there and then the first one in, half of `d` each, so the scene does not claim an exact
picture in the seam (`Why.seam`).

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
| `r.squish a b`, `r.scaled k`, `r.reversed` | rates made from rates; `squish` brings `a` and `b` into `[0, 1]` | `squish_rate_func`, `not_quite_there` |

An overshoot and a return are knots, not control values outside `[0, 1]`, so the timing of an
overshoot is exact: `Rate.overshoot.eval (7 / 10) = 11 / 10`. The final progress `Rate.final` is
where the act ends: 0 for `thereAndBack`, so the object is back in its state before the clip.

Rates by sine, exponential, circular and elastic functions are not supported: their values at
rational times are not rational, and they need the platform's mathematics library.

## 5. Acts

An `Act K` is data with no function inside. At the progress `p` of its clip, an act is done to
the fraction `p`. "Exact" means that the state at every rational time under an exact rate is a
value with parameters in the field that a theorem can state; whether the picture core places
the marks of that state exactly is its own question (`Picture.inexact`, section 13).

| Act | Clip | At the progress `p` | Channel | Between its ends |
|---|---|---|---|---|
| Turn | `turnAbout n c q`, `turn n q` | the move `turn (q · p) c` | pose | exact |
| Slide | `slide n v` | `shift (p · v)` | pose | exact |
| Scale | `scaleAbout n c k`, `scale n k` | scaling by `1 + (k − 1) p` about `c` | pose | exact |
| Linear map | `applyMatrix n a b c d` | the map `(1 − p) I + p M` | pose | exact |
| Along a path | `along n path`, `alongPart n path lo hi` | the origin of the object at the fraction `lo + (hi − lo) p` of the length of the path; the object keeps its direction | place | exact on a path of straight segments whose lengths the field holds; else `length` |
| Fade | `fadeIn n`, `fadeOut n`, `fade n to` | the opacity | opacity | exact |
| Trim | `create n`, `uncreate n`, `trim n lo hi` | the drawn fractions of the outline; the fill has the opacity of the drawn fraction | trim | exact on an outline of straight segments whose lengths the field holds; else `length` |
| Morph | `morph n e`, `replace n m`, `copyTo n m` | the outlines go to each other, point to matching point | shape; `replace` also takes the first object off the stage | illustration (`between`) |
| Paint | `paint n role` | the mixture of the ink that the object shows (its own, or that of the scopes around it as they are painted) and the role, at `p`, for the line, the flat fill and the text | paint | exact |
| Layer | `toLayer n l` | the layer | layer | exact |
| Become, enter, exit | `become n e`, `appear n`, `vanish n` | from the start of the clip | shape, presence | exact |
| Border, then fill | `borderThenFill n`, its reverse | the outline is drawn in the first half with no fill; the fill fades in during the second | trim | as a trim |
| Effect | `circumscribe n`, `focusOn n`, `passingFlash n`, `wave n`, `broadcast n` | what the effect draws (below); the state of the object does not change | effect | illustration (`effect`) |
| Write | `write n`, `unwrite n` | the outline of each shape or glyph is drawn, then filled, one after another | trim | illustration (`glyphs`) |
| Matching morph | `matchTo n tex keys` | the parts that both formulas have travel, the others fade in place; ends as `tex` is written | shape | illustration (`glyphs`) |

**Lengths.** The end of the drawn part of an outline and a place on a path are at a fraction of
a length, measured where the outline is drawn. They are exact when the outline is one path of
straight segments between points whose lengths the field holds (`Elem.lengthsHeld`), every step
of the scopes and the wrappers around it in the stage keeps the ratios of lengths by a factor
that the field holds (`keepsRatios`: a translation, a turn, a reflection, a scaling by one factor,
a similarity such as `(3 −4; 4 3)`), and no clip that starts before the end of the act changes its
shape or applies a linear map to it or to a scope around it (`Scene.lengthsHeld`). A square of
side 2 is drawn exactly. A right triangle with a side of length √2, a circle, and a path of held
lengths under a shear, under a scaling by two factors or under `(1 −1; 1 1)` (a similarity of
factor √2) are not: there the drawn end is not a point of the field. The moves of the scene
(turns, slides, scalings by one factor) and the camera keep the ratios of lengths. The table and
the standing read the same rule, so they agree.

**Centers.** A turn or a scaling that names no center (`turn`, `scale`) is about the center of the
object's box, moved by the pose so far: the box of the element's points as it is drawn at that
time, that is of the element that a `become` put in, or of a dependent element at the tracked
values of that time (`Track.ctr`, `centerOf?`). The center is exact when the coordinates give it:
nodes placed by their center, named coordinates, paths of straight lines between points,
circles. A node placed by another anchor (its center depends on the measure of its text), a
center that the field does not give, and a turn or a scaling about the center while another turn
of the object runs (the center then turns by a turn that the field does not hold between the
ends) are the problem `noCenter`, and the scene is not written.

A paint goes only to a `Role` of the theme (`ink`, `faint`, `page`, `accent k`, `series k`,
`named n`; `Role.highlight` is the second accent); the type has no fixed color, so a scene cannot
state one, and one scene draws in the light and in the dark theme.

A paint of a scope is the style that its elements inherit: an element with an ink of its own, from
the stage or from a paint of the element, keeps it.

There are no warps: no act deforms an object point by point. Manim's `Homotopy`,
`ApplyPointwiseFunction` and grid warps are not supported.

**Emphasis** is made of acts: `indicate n` is a scaling by 6/5 and a paint to the highlight
together under `thereAndBack`; `wiggle n` is a turn by 1/100 of a turn under `Rate.wiggle`;
`pulse n` is a scaling by 6/5 and `flash n` a paint under `thereAndBack`. Each returns the object
to its state. Over the rationals, the turn of `wiggle` is not held between its ends, so the
pictures there have the floating reason `turn` (`Picture.inexact`). `growFrom n c` and
`shrinkTo n c` are a scaling about a point with a fade; `spinIn n c` adds a turn, and ends in the
object's own pose; the fraction of its size from which an object grows is positive, else the clip
is `invalid`. `spiralIn parts c` brings objects in on spirals about `c`, by a slide and a
turn. `blink n` is `vanish` and `appear` in turn. `growArrow n` is `create`: a tip is
placed at the end of the drawn part, so it rides on the growing end. The defaults are tuned on the
style sheet (package S1).

**Effects** (`Scene.Effect`) draw attention to an object and leave it as it is
(`Act.step_effect_ends`). What an effect shows is a function of the progress like any act, and an
illustration: the clip has the reason `effect` between its ends, and the marks that it adds, or the
shape that a wave gives the object, are declared illustrations in the picture.

| Effect | What it draws at the progress `p` |
|---|---|
| `circumscribe n role round sep` | a rectangle (or an ellipse) `sep` points outside the box of the object: drawn in the first half, undone from its start in the second |
| `focusOn n role radius` | a translucent disk about the center of the box, of the radius `radius · (1 − p)`, whose opacity grows |
| `passingFlash n role share` | a part of the outline, `share` of its length, in the ink of the role, that runs from the start to the end |
| `wave n v share` | the object with each point of its outline displaced along `v` by the pulse `(1 − s²)²` as it passes from left to right |
| `broadcast n role count radius` | circles that grow from the center of the box to `radius` and fade, one after the other |

The overlay is a scope named `n-effectk` beside the object, which takes the box from a copy of the
object at opacity 0 under the same moves: so the box is that of the drawn object, with the measured
size of a text and the outline of a turned circle. The names inside the overlay are names that the
object neither has nor uses (`freshName`). A wave cuts a straight segment into 24 parts and replaces
a curve by a line through points of it. A node rides on the pulse as a whole, with its text, and a
curve given by names of other elements keeps its shape. Effects are on a channel of their own, so
two of them run together on one object. An effect has no reverse. Numbers out of range are the
problem `badValue`.

**Shapes that turn.** `box lo hi` is a rectangle as a polygon through its four corners, and
`Picture.rect` with two points as corners turns with its scope too (section 15).

**The look at the ends of a morph.** A morph and a `matchTo` start with the object exactly as it
stands: with the paints, the opacity and the drawn part that acts have given it. They end with the
new shape as it is written: what acts that ended before the change did to the look is gone, for the
object and for the parts of a formula. An act that runs with the change, or starts later, is on the
new shape too, whatever the order of the play is. The pose, the place and the layer say where the
object is, and stay. An object of which nothing is drawn stays so (`Track.settled`,
`Delta.next`). `become`, a motion and a custom clip change the shape and keep the look.

**Shapes between two ends.** At its two ends a morph is exactly the one picture and the other: the
state has no morph there. Between them the element is a scope that leaves and a scope that enters
(`Scope.change`), declared an illustration, and the renderer draws the shapes between
(`Morph.tweens`). The rules are these.

* *Points.* `Morph.match? : Region → Region → Option Pair` gives two outlines with the same
  commands that draw what the two regions draw. Lines and curves are cut at equal parts of the
  length. A closed contour takes the start, and an open one the direction, that moves its points
  least about the centers of the two shapes; the outer contours of filled regions go
  counterclockwise and their holes clockwise, so the area does not turn over. An outer contour
  takes its holes with it. A hole with no partner opens at a point or closes to one, and a shape
  that goes to several is copied. A shape goes to a point where the other outline is that point.
  Several contours that are open are closed for a fill. A fill that the non-zero rule cannot keep
  (contours of opposite directions that overlap or lie on each other) goes by the even-odd rule, or
  is made simple first; its line is then matched by itself.
* *Dashes.* The dashes of a line start where the line starts at the end that they belong to
  (`Pair.startedAs`). Two dashed lines whose starts do not go to each other cross-fade.
* *Cost.* The outlines of a morph are matched once: `Drawing.matchings` has the matchings of a
  picture and `DrawOptions.matchings` gives them to the next one (`Picture.drawings`). An object
  that also moves or is scaled during its morph has other outlines at each time, and is matched
  again.
* *Drawings.* The scopes and the leaves of the two elements are paired by name, then in order; the
  leaves of a longer list start on, or end at, a leaf of the shorter one and fade. Flat colors go
  along sRGB, as in a browser; a pattern and a shading cross-fade inside the moving outline.
* *Turns.* `c.turning q` puts the points on arcs of `q` of a full turn, counterclockwise when
  positive. In a formula each glyph goes on an arc and stays upright.
* *Fades.* `c.fading` stretches the one drawing to the box of the other as they cross-fade;
  `c.fadingPieces` does this for each leaf.
* *Formulas.* `matchTo` pairs first the parts that a key names (`("x^2", "x")`, `("3#2", "y")`),
  then the most symbols that keep their order of reading, then the terms that change their place,
  the largest first and each with the nearest equal one. A sign does not cross a relation sign. A
  pair travels; the rest fades where it is. So in `x + 3 - 3 = 7 - 3` to `x = 7 - 3` the canceled
  terms fade, and nothing crosses the equals sign. The new formula ends as it is written.
* *Writing.* The outlines are drawn one after another, each starting before the one before it is
  done, and each is filled when its outline is closed.

The names of the elements inside the new shape are kept apart from the names of the picture while
both shapes are drawn (`freshEnd`). `Drawing.tweens` has the pairs of a picture in a change, for a
writer that animates the outlines itself.

## 6. Trackers, dependent elements and functions of time

A tracker is a named rational with a start value: `trackers := [("x", -2)]`. The clip `set "x" 3`
moves it from its present value. `Scene.valueAt x t` is its value: a rational function of time
under an exact rate.

A dependent element is a pure function of the tracked values: `derived` is a list of functions
`(String → Rat) → Elem K`, drawn after the stage. This is Manim's `always_redraw`. There is no
updater that runs frame by frame: the picture at `t` is the functions applied to the values at
`t`. A clip can act on a dependent element by its name.

**A function of time is exact as the value that it gives.** A dependent element, a custom clip
(`custom n d f`: the object is `f t`) and a key-frame motion (`Scene.Embedded`: the object is
`draw t`) give at each rational time the element that their function gives, with no
approximation by the scene core: a theorem can state it from the function. The three forms are
one rule, and a picture is classified the same way through each of them. What the function
draws is judged by the picture core (`Picture.inexact`). A key-frame motion that is drawn between
its key frames by an easing that is not exact gives its reasons in `Embedded.between` (package A1
gives `keyFrames`); then it is exact at its key frames only. Reasons only take exactness away, so
key times claim nothing that the drawing does not give.

**Displayed numbers** are dependent elements. `readout name x at_ places pre post` is a node that
shows the tracked value `x`, and `number name at_ q places pre post` one that shows any rational
`q`, such as a function of the tracked values. The rule is one: `roundTo places q`, to the nearest
with `places` decimals, a half away from zero. The shown value is within half a unit of the last
place of `q` (`abs_sub_roundTo_le`), at every rational time. The left end of the text is at the
given place, so the numeral does not move as its digits change. A dependent element that reads a
value that the scene does not track (a `readout` of a misspelled name) is `badValue` in
`Scene.check`.

**Fixed to the page.** `pinned := ["n"]` lists objects that keep their place and their size on the
page while the camera moves, such as a displayed number in a corner. They are drawn as in the view
at the start, over the other marks (`Picture.pinned`), and the insets do not show them.

**Trails.** `trails := [trail "p"]` gives the path that the center of `p` has traced, as an object
named `p-trail`; `trailOf n q` is the trail of the point `q` of the coordinates of `n`. The fields
of `Trail` are the times between which it is made, its style, and `fade`. The trail is a function of
the time, made again for each picture from the cues that move the point: there is no memory from
frame to frame.

| Between two starts or ends of clips, the point | Part of the trail |
|---|---|
| does not move | none |
| is in one slide, scaling or linear map | a segment |
| is in one turn, under a rate that goes one way between two knots | an arc by the exact turn (`arcBy`), also when the field does not hold the turn |
| goes along a path that nothing moves | the part of the path between two fractions of its length; on a path of several subpaths, the subpaths in order |
| moves in another way (clips that overlap, a tracked value, a function of time, a place that other elements give, a path inside a scope that moves) | a line through its places at `samples` times a second (30 when none is given) |

A trail with a sampled part is declared an illustration (`trailWhy`); each sampled place is exact
when the field holds it, and else a coordinate under the same moves as the object, which the
renderer places as it places the object, or a rational point near it when the place needs that of
another element. The names of these coordinates are names that the scene does not have. A trail has
no line where its point jumps: a move with no duration starts a new part at the new place, and so
does a clip along a path that puts the point at another place than the one it has just before the
clip, whether the parts around it are sampled or not. A trail is drawn before the element of the
stage that holds its object, so the object is on its end, and a clip can fade or paint it by its
name.

The ends of a trail are round when its style names no cap, so parts that meet have no gap. Its joins
are round when its style names none (`Trail.line`): with a pointed join, the whole point of a corner
would come at the moment at which the trail leaves the corner.

`(trail n).fading d` keeps the last `d` seconds: the trail is drawn in `steps` parts of equal times
(12), each of one opacity, so the fade goes in steps. The parts have flat ends, unless the style
names a cap, since round ends would lie over each other.

**A point under a sequence of turns.** `turnsAbout n turns` is the clip that makes the turns, each a
center and a turn; `turnsPath p turns` is the path that the point `p` traces, an arc for each turn,
exact as data for every rational turn; `turnsDots p turns` is a dot at each place. The trail of the
clip is the path (`fifths_trail`).

**Following is a reference by name.** A label placed beside an object by `beside` follows it,
because `Scene.at` resolves the picture again at each time. An element of the stage that refers
to an object follows it in the same way (the segment of `linkedDots`).

## 7. Camera and insets

The camera is a `Frame`: a center, a height and an aspect ratio, all rational. `Scene.at` puts the
frame's box into `Picture.view` and sets `Picture.scaleLengths`, so strokes scale with the zoom.

| Clip | At the progress `p` | In the scene core |
|---|---|---|
| `pan v` | the center moves by `p · v` | exact |
| `zoom k` | the height is divided by `1 + (k − 1) p` | exact; `k` must be positive |
| `cameraTo c h` | the center goes to `c` linearly; the zoom factor `1 / height` goes to `1 / h` linearly | exact; `h` must be positive |
| `follow n` | the center is the center of the object `n` as it is drawn at that time; the height stays | exact when the field holds the center; else a rational point near it, with the reason `follow` |
| `c.inView v` | the same moves for the camera of the inset `v` | as the move |

A height, a zoom, or a frame height or aspect that is not positive is the problem `badValue`.

**A camera that follows.** `follow n` puts the center of the view at the center of `n` at every time
of its clip; after the clip the camera stays where the clip ended. When the clip starts, the camera
goes to the object at once, so a `cameraTo` before it brings it there smoothly; it runs beside the
clips that move the object: `together [turnAbout "p" c q, follow "p"]`. The place of the object is
made from its state, the scopes around it and the path that it is on (`Prepared.carry`,
`Scene.centerAt`).

**The place of an object** is the center of the box of its coordinates (of a circle, its center; of
a node placed by its center, that point). The coordinates can be of every kind whose place the
scene core can compute (`Prepared.place`), with the names of moving elements among them:

| Coordinate | Its place |
|---|---|
| a point; beside, between or at the corner of others; a foot; the point where two lines meet; a named coordinate; a node by the anchor at which it is placed | exact |
| `polar` | exact when the field holds the direction, else near |
| `meet` | exact when the field holds the meeting points (`Path.meets?`), else near: by the same rules on rational approximations, and for curves by Newton's method on their steps |
| `along` | exact when the field holds the lengths (`Path.pointAt?`), else near |

The same holds for the ends of the path on which an object moves. A place at a fraction of a length
goes through all subpaths of a path in order, for the drawing, the camera and the trail alike. No
place is computed for what depends on the size of a text or on an outline: the end of a line at the
border of a node, another anchor of a node, a nudged point, the outline of a Boolean operation, and
an object of open curved paths. Two curves that touch and do not cross can be missed.

The camera at a time is a `Camera` (`Scene.cameraAt t view`): a rational `Frame`, and the rest of
the center in the field when the center is not rational. So a center in ℚ(√2) is the center of the
view with no loss: `Scene.cameraAt_follow` states, for every rational time of the clip and every
lawful field, that the center of the view is the center of the object. When the field does not hold
the center (an object under a turn by a fifth of a turn, a place on a curve by its length), the
center is a rational point near it, computed with rational arithmetic only (`PILean.Scene.Near`):
the checks find it within 10⁻⁹ units of the drawn object for turns and within 1/1000 for meeting
points (the renderer draws a circle by cubic curves); for a place by length on a curve it is as good
as the length by 32 chords, within 1/50 of a unit on the paths of the checks. Then
`Camera.near` is true, the row of the clip has the reason `follow`, and `Scene.floatingAt` lists the
view, also after the clip while the camera stays there. Only the view is near; the marks of the
picture are as exact as they are without the camera. A row can have the reason although the field
holds the center (`steadyIn` reads the clips, not the numbers), never the other way.

An object without a place is the problem `noCenter`; when the object is on a path that has none, the
problem names the path. Two camera moves of one view that run together and set what the other one
changes (`follow` with `pan`, `cameraTo` or another `follow`; `cameraTo` with any move) are the
problem `invalid`, and so is `inView` on a clip without a camera move. `follow` with `zoom`, and
pans and zooms together, compose.

**Insets.** `inset name center height lo hi` is a second view of the stage: the region about
`center`, drawn in the box of the page from `lo` to `hi` (fractions of the page). It has its own
camera, which starts at the region; `c.inView name` gives it the camera moves of `c`, `follow` too.
In the picture it is a `Picture.Lens`: the renderer draws the page's color, then the marks of the
picture again under a second map, inside the box, then its border. The border of the region is drawn
in the main view unless `region` is `none`. The geometry is magnified and the marks are not: line
widths, dots, tips, dashes and texts keep the lengths on the page that they have in the scene's view
at the start, whatever the two cameras do. `i.magnifyMarks` magnifies them with the region, and
`marks := some k` gives them `k` times these lengths. The aspect of the region is that of the box
(`Inset.boxAspect`, which `inset` computes from the aspect of the page; 16/9 when none is given);
another one, a name that is taken, or a box outside the page is `badValue`. A picture with a second
view uses the route `lens` of `Picture.hidden`: the inset covers what is under it.

An inset is an object with its name. It is on the page from the start unless a clip brings it in, and
it can enter (`fadeIn`, `appear`), fade, have its borders painted and leave (`fadeOut`, `vanish`).
Other acts on it are `invalid`: its box on the page has one place and one size.

The sample `tangent` pans with its point under the rate of the tracked value, so the abscissa of
the center of the view is the abscissa of the point at every time of the pan (a check).

## 8. Pause points, slides and the poster

`pause name "caption"` marks a time and takes none. `Scene.pauses` lists the pause points with
their times; `Scene.slides` gives the picture at each, with its caption. Two pause points of one
name are a problem. The still for reduced motion is the picture at `Scene.poster`, by default at
the end (in the web file, at the last boundary whose picture is not empty).

## 9. The denotation

```lean
def Scene.at (s : Scene K) (t : Rat) : Picture K
```

1. The cues of the play (`Scene.cues`) are put in the order of their starts (`sortCues`, an
   insertion that keeps the order of the play among cues of one start).
2. `Scene.prepare` makes, once for every time, a track for each object that a cue names (its
   cues, the center of its element: once for an element of the stage, at the tracked values for
   a dependent element, and whether it is on the stage at the start), the cues of each tracked
   value and of the camera, the objects of motions and custom clips that the stage does not
   have, and the parts of formulas that a cue names.
3. At the time `t` (brought into `[0, dur]`), the tracked values are made first; then the cues of
   a track that have started change the object's `Delta` in order, each at its progress
   (`progress`: 0 at the start, the rate's value inside, `rate.final` from the end on and for a
   clip of no duration). The camera and those of the insets are made the same way (`cameraOf`).
4. Each trail is made from the cues that can move its point (section 6).
5. The picture is the stage and the dependent elements at the tracked values, with each trail
   before the element of its object, the region of the camera as its view, a second view for each
   inset, and each object changed by its `Delta` in one pass (`Elem.applyAt`). A check states
   that this pass gives the picture that one `Picture.modify` for each object gives.

The definition is structural: no well-founded recursion and no floating point, so the kernel
evaluates it and `decide +kernel` proves statements about the samples. `Scene.atAll` is the same
pictures with the scene prepared once (`Scene.atAll_eq`).

**Overlaps have a defined result.** Moves on the pose compose: two acts on the pose at one time
are two moves, in the order of their starts and then of the play, and moves of one kind about one
center merge (`pushMove`). Two acts on another channel at one time also have a defined result:
each goes from the value that the acts before it leave at that time. The scene reports them
(`overlap`) all the same, because the author rarely means it. Two clips run at one time when
their times share more than a point, or when one takes no time and is inside the other or at the
same instant as another of no time; clips that only touch do not. The channels are those of the
acts (`Act.channel`), and a replacement also changes the opacity of the object that enters. A
paint, a trim, a layer or a shape of a scope reaches the elements inside it, so such an act on a
scope and one on an element in it at one time overlap. Two moves along paths at one time are on
the channel `place` and overlap.

**Problems.** `Scene.problems` reports:

* an object, a tracked value or an inset that the scene does not have;
* a negative duration, and a rate whose knots are out of order or do not end at 1;
* two acts on one channel at one time (above), and two pause points of one name;
* an invalid clip (a reverse that does not exist, a speed that is not positive);
* a turn or a scaling about a center that is not exact, a camera that follows an object without a
  place, and a trail of one (`noCenter`, sections 5 to 7);
* two moves of one camera that do not go together (section 7);
* an act on a part of a formula that a part does not take, and an act on a part that the formula
  does not have at that time;
* a matching morph of an object that is not a formula, and a key of one that names no part (an error
  of the drawing when only the typesetter can tell, or when two keys name one part);
* a value outside its range (`badValue`): an opacity outside `[0, 1]`, a drawn part that is not
  `0 ≤ lo ≤ hi ≤ 1`, a fraction of a path outside `[0, 1]`, a key time of a motion outside the
  motion, a height of the camera, a zoom, a frame or the length of a crossfade that is not
  positive, the numbers of an effect, an inset or a trail (sections 5 to 7).

`Problem.notBuilt` says that something is not drawn. The scene core reports none; a writer that does
not write a clip can report it.

`Scene.check` adds `notClosed` for a loop with a cut that does not close, and `badValue` for a
dependent element that reads a value that is not tracked. A scene with a problem
is not written. The pictures have their own problems (`Picture.problems`), which the checks read
at every boundary of every sample.

## 10. Outputs

Every output is `Scene.at` at some times.

| Output | Times | Writer |
|---|---|---|
| Web: animated SVG | every time, by the browser's interpolation between key times | `Scene/Web.lean` (A2) |
| GIF, APNG, PNG sequence | `i / fps` for each frame `i` (`Scene.frameTimes`, `Scene.frame'`): those before the end of the cycle and, for a scene without a loop, one more, which is the last picture; a scene of no duration has one frame | `Scene.toGif`, `toApng`, `writePngs` |
| Video: QuickTime with exact frames, and MP4 | the same | `Scene.toMov`, `toMp4` |
| Slides | the pause points (`Scene.slides`) | `Scene.toSlides`, `writeSlides` |

The bounds and the draw of the frames are in `docs/DESIGN.md`, "Files of a scene".

The boundaries of a scene (`Scene.boundaries`: 0, the duration, and the start and the end of every
cue) are the key times that a web writer needs: between two neighbors no clip starts or ends
(`Scene.segments_tile`, `Scene.mem_boundaries`).

### The web file

`Scene.web (s) (opts)` gives a `WebData`, or the reasons that there is none: a problem of
`Scene.check`, an error of a picture at any time at which the writer looked, a change that it cannot
follow. Its `svg` is one file with SMIL animations on one clock that starts at 0 s and with no
script. The writer reads `Scene.at` alone, at many exact times (`Scene/Drawn.lean`): it matches the
shapes of the drawings by object and place, and gives each property of each shape few key frames
whose interpolation is the drawing at all tested times: held, linear, with the easing of an active
rate as cubic Bézier curves (exact for polynomial rates up to the third degree), and else sampled,
with the cubic easing that fits best where one is near enough (`fit` in `Scene/Track.lean`). One span goes as far as one form does, across the starts and ends of
the clips of other objects (`Course.whole?`), so a slide among many staggered ones has the two key
frames of its clip.

| Change | In the file |
|---|---|
| slide, turn | `animateTransform` in a group of its own; shapes that move alike share it; a text turns back about its own center |
| scaling, linear map, change of an outline | path data; widths of lines and texts keep their size |
| line drawn in part | the whole line with a dash that moves; a line with a dash pattern has its path data |
| fade | opacity, for a scope of the group as a whole |
| change of paint | the new color over the old one; no color is animated, so one file has both themes |
| stops of a gradient | their places are animated; their colors change as a paint does |
| change of layer, a shape that comes or goes | two places in the file, one of which is seen |
| camera | a scaling and a translation around everything but the insets and what is fixed to the page, so lines get wider with the zoom |
| inset | a group over the page with a clip to its box and a second copy of the shapes that come into it (below) |
| fixed to the page | drawn after the insets, outside of what the camera moves |
| trail | its line at the end, of which a dash shows the part that is traced (below) |
| number that changes | its glyphs: a shape for each glyph that a place of the text has over time, shown in turn |
| effect | the shapes that it adds, as lines drawn in part, fades and outlines; a wave is sampled |
| place on a curve, dependent element, function of time, a move that is no turn about one center | sampled within `WebOptions.tolerance` (0.01 pixel for a track); `WebData.sampled` lists the objects |

**What can only be sampled.** A dependent element and a custom clip are functions that the writer can
call and not read. While one runs, the writer looks at the scene at times at most `eventTime` = 1/32
second apart (1/16 second for clips that follow their rate). What a function shows for at least that
time in one stretch is in the file; what it shows for less may be missing. The steps between the
times are unequal, so that a periodic change does not look like rest. The speed of a turn is measured
at each look, and the angle between two looks is what the speeds give (`Course.headings`): the number
and the direction of the turns are right however far apart the looks are, up to 32768 turns a
second. A direction that jumps (a hand that ticks, an arrow whose tip passes its tail) has one speed
before the jump and one after it, and is written as a jump. An arrow that shrinks to nothing in the
middle of a clip and grows to the other side can have a wrong tip or direction in the file for up to
about 13 milliseconds beside that moment, less than a frame of a screen. A turn whose speed changes too fast to
follow is a reason that there is no file; the message names the object, the time and a remedy.

**What the lists say.** `WebData.sampled` lists each object with a sampled property (place, outline,
opacity, color, width, dash, clip), or of which a shape comes or goes at a time that no clip gives:
an element without a name by the id of its mark, the camera as `(camera)`. `WebData.functions` lists
the objects that a function draws, each with the longest time between two looks at it: dependent
elements while a tracked value runs, custom clips, key-frame motions, places on a path, and objects
that change without a clip of their own, such as an arrow between two others. Something shorter than
that time may be missing there; so an empty `sampled` does not say that nothing is.

**Numbers that run.** Each value of a running number has shapes of its own. The time of each change is
found to 1/16384 second, up to about sixty changes a second. Where they come faster, the writer takes
the drawing at sixty times a second (`frameTime`) and holds each until the next one: it shows what a
screen of sixty pictures a second can. What moves steadily beside the number keeps the key frames of
its clips. A file has at most 8192 intervals between such changes (at least two minutes of them);
beyond that there is no file, and the message names the object.

**Insets.** The writer draws the scene a second time for each inset, at the unit of the inset and in
coordinates that do not move with its camera (`Pane` in `Scene/Drawn.lean`).

| Camera of the inset | Marks keep their lengths | Marks magnified (`magnifyMarks`) |
|---|---|---|
| at rest | a still copy | a still copy, scaled |
| moves at one height | a translation | a translation in a scaling |
| changes its height | the outlines change, sampled, since the zoom is one over the height; widths, dots and texts do not grow | a scaling and a translation, exact for `cameraTo` and `zoom`; sampled when the camera follows or several moves run together |

What is sampled in an inset whose camera moves is listed as `(NAME camera)`. The border of its
region in the main view is an outline that is sampled while that camera moves; it is listed under
the name of the inset. The copy has the shapes
that come into the box and no others. It repeats their outlines: a file has no element that draws
another one again, because the check of the files (`PILean.Svg.Inert`) does not accept `use`.

**Trails.** A trail in a plain line is written as the line that it is at its end, with a dash that
follows the length traced so far (`TrailPlan`). Where the parts of the trail are segments and arcs of
one clip, the length runs with the rate of the clip and nothing is sampled. Where the trail goes
through samples, the pieces come at the times of the samples, and when the point leaves the straight
pieces by more than a fiftieth of a pixel the last piece is a line of its own, two lines in turn. A
trail that fades has one such line for each of its parts, with a dash that has two ends; when it goes
through samples, the parts are outlines that change.

A trail that fades is exact only under a linear rate: the times between which a part was traced are
not where the clip starts and ends, and the length between them does not run with a piece of another
rate. With the rate that clips have by default (`smooth`) it is sampled and listed, and its file is
about ten times as large. A trail that fades and goes through samples is larger still, since each of
its parts is an outline that changes at every key frame, once more in each inset: a point under two
moves for two seconds, with 12 parts, takes about a megabyte. `WebOptions.trailBytes` (2 000 000) is
the most that these outlines may take. A scene that passes it is refused with a message that names
the trail; fewer `steps`, a shorter `fade` or a linear rate make it smaller.

A browser paints the whole joint of a corner when a dash ends at it or a hair after it (`Breaks`).
So a part of a trail that ends at a corner is written in one of three ways. When the ends and the
joins are round, the joint is under the round end. On a line of straight pieces the dash stops up to
a five-hundredth of a pixel before the corner. Browsers measure curves less well, so a line with a
curve and a corner is cut into the stretches between its corners, each with its own dash, and each
corner has a joint, a line of a pixel that is shown while the corner is inside of the part. When
the point starts slowly from a corner, the joint comes a few millionths of a second after the start
of the clip. The file then rests at the start (`restAt`), so that the joint is not seen at the start
itself.

A trail with a dash pattern, tips or a decoration, one with pointed joins whose point is followed
piece by piece, one with round or square ends and pointed joins on a line with curves and corners,
and one that a clip changes in more than its color, its opacity and its layer, is written as any
other element: its outline changes, and it is in the list of what is sampled.

**Numbers.** The times at which a text changes are found from the texts alone, 1/64 second apart and
then by halving (`numberCuts`), at most 5000 of them.

**Jumps.** Where a clip starts with a jump (a tip that comes with the first bit of a line, a color
that the scene changes at once), the file shows the picture at the start of the clip for a little more
than a millisecond, so that a player that stands there shows `Scene.at` there. Each jump is written
0.6 milliseconds before its time (`jumpLead`, a little more in a long cycle), because Firefox rounds
the time to which its clock is set to whole milliseconds, and Chromium cuts it to whole microseconds
and keeps a key time with 24 bits; the rest at the start of a clip is always twice as long. Only the
jump is early: the movement before it is cut there, and the one after it starts at its own time.

**Cost.** The writer draws the whole scene at each look, so its time grows with the number of objects
times the number of clips that start or end at different times. 60 disks that slide, fade in and
change their color, each starting a twelfth of a second after the one before, take 182 kB and about
5 seconds of processor time; the same clips together take 150 kB and less than 1 second. Other
scenes, with the tolerance of 0.01 pixel (sizes before compression, times of one processor core):

| Scene | Size | Time |
|---|---|---|
| a number from 0 to 100 in 5 s | 177 kB | 3 s |
| a number from 0 to 1000 in 20 s | 2.2 MB | 10 s |
| a number from 0 to 1000 in 1 s (frames) | 145 kB | under 1 s |
| a number from 0.00 to 10.00 in 3 s (frames) | 464 kB | under 1 s |
| a slide with a turn of the same box | 2 kB | under 1 s |
| a circle with a spoke that rolls | 2 kB | under 1 s |
| a line that swings 12 times | 16 kB | under 1 s |
| the same with a text that stays upright | 158 kB | 10 s |
| a box that turns 5 times in a scope that turns 6 times, with a word beside it | 206 kB | 30 s |

A number costs about 2 kB for each value that it shows. What turns inside something that turns, or
stays upright on something that swings, runs on a curve that no easing gives: its cost grows with the
number of turns. With 23 turns in 3 s and 54 back in 1 s, each inside the other, the last row takes
1.3 MB and 7 minutes; at such speeds (77 turns a second) the shortest step between two key frames,
1/8192 second, leaves the box up to 0.1 pixel off its place. The writer holds at most
400000 items of its drawings at once (`maxHeld`) and draws again what it dropped.

`WebOptions.tolerance` trades the size and the time of what is sampled for its distance from the
scene: on such a curve the number of key frames goes with the square root of its inverse. With 0.05
instead of 0.01 pixel the last row takes 95 kB, with 0.2 pixel 53 kB. A slide, a turn, a fade and a
number do not depend on it.

A scene without a loop plays once and stays on its last picture; a page with a player offers to play
it again. A crossfade fades through the empty page in its seam; a cut starts again at once. Under
reduced motion the file is the poster: the picture at `Scene.poster`, by default the last one that is
not empty. The dark colors apply by `prefers-color-scheme` and by `data-theme` on the root of the
page; `WebData.svg .light` and `.dark` give files of one theme.

For a page with a player, `WebData.live` is the file without the poster and its rule: the player
moves the clock from 0 to `dur`, and `loops` says whether to start again there. `pauses` has the
name, the time, the caption and the still of each pause point, `poster` the still of the poster; a
still is a `Sheet` (`Sheet.toSvg`).

### A scene in a page

A scene marked `@[figure]` is a figure (`PILean/Trust/SceneFigure.lean`): its files are the animated
file, the picture for a page (`-live`, `InlineSvg.ofSheet`), the poster and the still of each pause
point, each still in light and dark. `:::figure` shows it with the page player, and
`PILeanVerso.scenePage` writes a plain HTML page with the same markup
(`verso/manual/PILeanVersoManual/Plain.lean`). Both read one `Film`, `Film.ofWeb`:

| Web output | Film of the player |
|---|---|
| start of the file | `first` = 0 |
| `dur` | `last`, the end of the bar; at a loop that cuts it is the end of the cycle |
| `cycle` | `duration`, after which the clock of a loop starts again |
| `loops` | `loops`: without a loop the film is played once and stays on its last picture; replay is offered |
| `pauses` | `steps`: the name, the time, the caption and the still `key-k`; the caption of a step is shown from the pause point before it |
| `posterTime`, `poster` | `poster`, `posterStill` = `poster` |

The picture of a scene can jump at a pause point, and is then the new one, so a page must not have a
time before it. The page has the times of a scene with six decimals, rounded up to a hundredth of a
millisecond, which is less than the time (`startRest`) for which the file shows the picture of a
pause point after which a clip starts with a jump. A browser whose clock is coarser is asked for the
next whole millisecond. The formulas of the captions are typeset as the page typesets its
mathematics, and in a plain page set as outlines; where they are read aloud or nothing typesets them
they are words (`formulaWords`: `2√2`). A scene without pause points has a player without steps, and
its page lists the poster as its one still.

`verso/manual/SceneChecks.lean` has one check for each line of the table and planted defects for
each; `tools/site/scene_page_browser.py` compares the screen at each step, on the poster, at the end,
in print and without scripts with the pictures of the scene.

The tests (`PILeanTest/SceneWeb.lean`) evaluate the written file without a browser and compare it
with the picture of the scene drawn directly, in both themes: every point within 0.05 pixel, the
colors, widths, dashes, caps, joins, opacities, clips and the order of the shapes, at every boundary,
just before and after it, and inside every clip at times that the writer does not test. The style
sheet must give one set of dark colors by both ways and show the poster under reduced motion. A list
of planted defects (`defects`) must be reported, each one. `tools/scene-browser-check.cjs` compares
the screen of a browser with the same pictures, in the box of the scene, also when the clock goes
back from the end of the file; where a number or the list of shapes changes faster than the
frames of a screen, at the times of the frames of the file (`shownAt`). It plants differences of its
own, and each must be reported.

## 11. Key-frame motions as a clip

`Clip.motion name m` plays the slot `m : Scene.Embedded K` as the object `name`: a duration, the
times of its key frames, the element at each time, and the reasons that its drawing between its
key frames is an illustration. The object enters on the first key and stays on the last. The slot is
in the scene model, and nothing fills it yet. The plan is to fill it from `Plane.Motion` and
`Plane.MotionPanels` with their key frames, steps and proofs unchanged, by an embedding of their
timeline, and to keep the files of these motions the same byte for byte.

## 12. Statements

Every statement of `PILean/Scene/Proofs.lean` is proved with the standard axioms; none has a
hypothesis that no scene meets.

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
| The center of an object matters only to a turn or a scaling about it | `Cue.applyTo_center`, `foldl_applyTo_center` |
| The pose while a clip runs is the clip's move after the final moves of the clips before | `Track.at_split`, `Scene.poseAt_split`, `Act.step_pose_turn`, `_slide`, `_scale`, `_apply` |
| Where no clip runs, the picture does not change, unless a trail fades | `Scene.at_rest`, `cameraOf_rest`, `Prepared.trailAt_rest` |
| While a camera follows an object, the center of its view is the center of the object, in the field; it is marked near exactly when the place of the object is | `Scene.cameraAt_follow`, `cameraOf_follow`, `Camera.look_center` |
| A camera that follows no object is the fold of its moves of the frame | `cameraOf_eq_frameOf`, `Scene.frameAt_eq` |
| An effect leaves the state of its object at its ends | `Act.step_effect_ends` |
| A displayed number is within half a unit of its last place | `abs_sub_roundTo_le`, `roundTo_of_nat_div` |
| Before the start the first picture, after the end the last | `Scene.at_of_le_zero`, `Scene.at_of_dur_le` |
| Frames and the baker's pictures are `Scene.at` | `Scene.frame'_eq`, `Scene.atAll_eq` |
| Free paths under exact moves have no floating part at a time at which the field holds every turn of every pose | `Scene.at_inexact_nil`, `Scene.turnsHeldAt_of_noTurn` |
| While an illustration runs, the scene does not claim an exact picture | `Scene.standingAt_of_floating` |

Statements about the samples (`PILeanTest/SceneTheorems.lean`), by what they are about:

* about every rational time of a clip, through the general statements: `movingAround_turn`,
  `exactClock_minute`, `exactClock_hour`, `tour_exact`, `minimumSeeker_rest`;
* about the resolved pictures at stated times (`decide +kernel`): `spinningLine_exact` (no
  floating part at its quarter times), `exactClock_minute_exact` (the minute hand is not a
  floating part at the quarter times; the hour hand and the ticks between the quarters are),
  `groupToTarget_arrives`,
  `rectangleUnderHyperbola_area` (at each second, the corner dot is on `x y = 2` and the
  rectangle is the rectangle from the origin to it), `minimumSeeker_on_graph` (at each half
  second, the dot is the point of the drawn curve of the graph at its parameter);
* about the scenes of `PILeanTest/SceneCamera.lean` (`PILeanTest/SceneCameraTheorems.lean`):
  `fifths_follow` (at every rational time of its turns, the center of the view is that of the
  point), `slidingTangent_follow` (at stated times, the centers of the view and of the inset and the
  drawn point are one point of the parabola), `fifths_trail` (the trail is the path of six arcs),
  `dotWithTrail_rest`, `cycloid_resolves`, `slope_shown`;
* about the scenes as values (`decide +kernel`): `row_not_closes`, `row_ends_undrawn`,
  `spinningLine_closes`, `linkedDots_closes`, `movingAround_pose`, `tangent_value`,
  `minimumSeeker_value`, `pythagoras_pauses`, `row_starts`, `row_segments_tile`,
  `squareToCircle_morph_not_exact`, `bounceOut_knots`.

The statements of `PILean/Scene/Proofs.lean` that no theorem about a sample uses are lemmas of
the ones above. The checks of `PILeanTest/SceneChecks.lean` test the rules again on the scenes,
without the proofs, and the table of changes in its docstring says which change each check and
each theorem catches.

`Scene.Closes` is `s.at s.dur = s.at 0`, decidable for every field with decidable equality. It
is sufficient and not necessary: a figure that a turn maps onto itself closes for the eye and not
for `Closes`, and so does a scene whose objects end turned but are not drawn at either end (the
sample `row`); such a loop takes a crossfade. `Scene.closes_of_stateAt_eq` gives `Closes` from
the states.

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
`between`, `glyphs`, `follow`, `effect`, `keyFrames`; and `seam` for a time in the seam of a crossfade.
`Scene.inexact` lists the rows with a reason. A clip is exact at its start and at its end
(`Row.not_floatingAt_start`, `Row.not_floatingAt_stop`), and a key-frame motion with reasons at
its key frames.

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
5. a camera move (`pan`, `zoom`, `cameraTo`, `follow`) can leave marks outside the view, and a zoom can
   make the picture small;
6. a morph, a replacement and `become` change the shape that the marks describe;
7. the dependent elements, a custom clip and a motion draw what their functions give;
8. an inset covers a part of the page and draws marks a second time at another place;
9. an effect draws over its object, and a wave changes its shape while it runs.

So "the pose of `n` at `t` is `m`" can be true while `n` is invisible at `t`. Nothing in the scene
core refuses these routes. The trust package (A9) is to refuse them for a clip that is linked: in
the times of a linked statement, the object is to be present, not transparent, not trimmed to
nothing, not in the color of the page, not covered, and inside the view. The core gives what such
a rule reads: `Scene.deltaAt`, `Delta.visible`, `Scene.frameAt`, the table of clips, and the
picture at each boundary.

## 14. Cost

`PILeanTest.SceneChecks.printCost` measures a scene of 300 squares and 1,500 cues (each square
enters, slides, turns as it is painted, and exits, with lagged starts), on an Apple M2 Ultra. The
column of 1,000 squares and 5,000 cues is the same scene, measured by the same steps. The rows
"drawn in and out" are of the same scene with each square drawn in (`create`) and out
(`uncreate`) in place of the fades (`crowd n (drawn := true)`): its table reads the lengths of
each square.

| Step | 300 objects | 1,000 objects |
|---|---|---|
| `Scene.prepare` (sorting the cues, making the tracks) | 26 ms | 270 ms |
| `Scene.at` with the scene prepared once (`Scene.atAll`), each picture | 1.9 ms | 18 ms |
| `Scene.at` called alone (it prepares the scene each time), each picture | 26 ms | 270 ms |
| `Scene.boundaries` | 19 ms | 194 ms |
| `Scene.problems` | 34 ms | 337 ms |
| `Scene.standingAt`, one time | 38 ms | 314 ms |
| `Scene.table`, drawn in and out | 6 ms | 23 ms |
| `Scene.standingAt`, one time, drawn in and out | 43 ms | 329 ms |
| For comparison: `Picture.plan` of one picture | 47 ms | |
| For comparison: `Picture.drawing` of one picture | 23 ms | |

`Scene.boundaries` and `Scene.standingAt` compute the duration of the scene once. The center of
an object of the stage is computed once, when the scene is prepared. The table reads the stage and
the cues for the lengths once (`Scene.lengths`), not once for each clip; the standing at a time
is then mostly the picture at that time.

A baker calls `Scene.atAll`, so the state of a scene costs a few percent of the drawing of its
picture. The writers of frames do not evaluate the state incrementally: they draw again only what changed
in the drawing (`Raster.Redraw`, `docs/DESIGN.md`). Incremental evaluation of the state can come
in two steps, each justified by a proved statement: (1) keep, for each track, the state that its
ended cues leave (`Track.at_split`: the cues that have ended act only through their final
effects), so a frame folds only the cues that run; (2) between two boundaries no clip starts or
ends (`Scene.segments_tile`, `Scene.mem_boundaries`), so the running cues change only at
boundaries, and where none runs the picture is the same (`Scene.at_rest`). The sort of the cues
is an insertion, quadratic in the number of cues; a stable merge sort can replace it if scenes
become much larger.

## 15. What the scene core uses of the picture core

* `Picture.modify` and one pass over the elements by id (`Elem.applyAt`); the ids do not change
  when an element is put in an unnamed scope or its style changes.
* Exact transformations: `Xform.Step` with rational turns; a pose is a list of steps of one scope.
* `Xform.Step.origin (.along path t)` for the place of an object on a path, as the last step of
  the object's own scope, after its pose.
* `Path.lengths?` and `Path.pointAt?` for the lengths of outlines and places on paths.
* The style fields `opacity`, `trim`, `fillOpacity`, `textOpacity`, `textInk`, `layer`, and
  `Ink.mix` of two roles; the scope's opacity for a group; `Role` and `Role.highlight`.
* `Picture.view` and `Picture.scaleLengths` for the camera, `Picture.lenses` for the insets, and
  `Picture.pinned` for objects fixed to the page.
* The arc by a turn (`arcBy`) for trails, and boxes that fit around elements for effects.
* `Picture.modifyPart` for the parts of a formula.
* `Picture.inexact`, `Picture.problems` and the drawing's errors.

Three rules of the picture core keep the plan and the drawing the same where a scene moves
elements; checks compare the drawing over ℚ with the exact plan over ℚ(√2), where turns by eighths
are exact (`PILeanTest.PictureRender.exactPlanChecks`):

1. `Picture.rect` with two points as corners takes its other corners in the coordinates of its
   scope, so it turns with the scope.
2. A corner (`Coord.corner`, the corners of `Picture.rect` given by names) of a location given by
   a name, under a map that is not diagonal (a turn, a quarter turn, a swap of the axes, a shear),
   or that the field does not hold, is the problem `misused`: the corner in the coordinates of the
   picture is not the corner of the transformed element. Under a slanted map a rectangle through
   it collapses; under a quarter turn or a swap the corner is the opposite one and the rectangle
   is traced the other way.
3. A scope placed at a name (an `origin` step) inside a wrapper with steps is the problem
   `misused`: the renderer places it at the name as the name gives it. Every origin step of a
   scope is checked, and its coordinate's problems are reported.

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
| `MovingCameraScene` | `cameraTo`, `pan`, `zoom`, `follow n` |
| `ZoomedScene` | `insets := [inset …]`, `c.inView name` |
| `TracedPath` | `trails := [trail n]`, `(trail n).fading d` |
| `DecimalNumber`, `Variable` | `number`, `readout` in `derived` |
| `Circumscribe`, `FocusOn`, `ShowPassingFlash`, `ApplyWave`, `Blink`, `Broadcast` | `circumscribe n`, `focusOn n`, `passingFlash n`, `wave n`, `blink n`, `broadcast n` |
| `DrawBorderThenFill`, `GrowArrow`, `SpinInFromNothing` | `borderThenFill n`, `growArrow n`, `spinIn n c` |
| `SpiralIn` | `spiralIn parts c` |
| Rate functions | `Rate`; sine, exponential and elastic rates not supported |
| `LaggedStart`, `LaggedStartMap` | `lagged r cs`, `lagged r (names.map f)` |
| `Succession`, `AnimationGroup` | `seq cs`, `together cs` |
| `next_section`; manim-slides | `pause name caption`, `Scene.slides` |
| `Homotopy`, `ApplyPointwiseFunction`, grid warps | not supported |
| `ThreeDScene`, sound | not supported |

## 17. The surface

A scene is a record with a stage list and a play list, with names as strings; the samples, the
manual and the guides use the lists. These are the rules of the surface:

* `++` (then) and the scoped `∥` (together) exist beside `seq` and `together`.
* The presence rule (section 2); there is no `hidden` list.
* Both `turn n q` (about the object's own center, section 5) and `turnAbout n c q`.
* Spline rates (`Rate.css`) exist, as illustrations.
* Default times: clips 1 second, fades 1/2, waits 1; no default lag ratio.
* Slides are the pause points only.
* Scenes over any field `K`; a `Scene Float` has floating parts in every picture.
* The field names `stage`, `play`, `trackers`, `derived`, `insets`, `trails`.
