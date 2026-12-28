/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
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

#doc (Manual) "Scenes" =>
%%%
tag := "scenes"
%%%

```lean -show
namespace PILeanManual.Scenes
```

A scene is an animation as a value. It has a stage and a play. The stage is a list of elements of
a {ref "pictures"}[picture]. The play is a list of clips. {name}`PILean.Scene.at` gives the
picture of the scene at each rational time, in seconds. Each output of a scene is this picture at
some times.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
```

```lean
open PILean PILean.Picture PILean.Scene
```

The second import is for `@[figure]`, which records a figure
({ref "trust-build"}[Builds, Fingerprints and Checks]). The third import is for the last example
only, which writes a page. It is in the optional package `pilean-verso-manual`
({ref "packages"}[Optional Packages]). You do not need these two for a scene alone.

All times of a scene are rational numbers. A turn is a rational fraction of a full turn.

# A Scene
%%%
tag := "scenes-first"
%%%

This scene moves a square to the left, changes its color, makes it smaller and turns it.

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

Give each scene a title, a description, or both. They tell a reader who cannot see the scene what it
shows. An HTML page that PILean writes refuses a scene that has neither
({ref "scenes-page"}[A Scene on a Page]).

Each clip of the play starts when the clip before it ends. Each clip of this scene takes one
second. Thus the scene takes four seconds.

```lean (name := scenesFirst)
#eval movingAround.dur
#eval movingAround.spans
#eval movingAround.poseAt "square" (7 / 2)
```

```leanResult scenesFirst
```

The pose at 7/2 seconds has three moves: the slide, the scaling, and half of the turn. The
default rate is exact, so each move has rational parameters.

# Objects
%%%
tag := "scenes-objects"
%%%

An object is an element of the stage that has a name. A clip names its object by that name. For
an element in a named scope, use the full id, for example `"group.d2"`.

These rules apply to objects:

* If the first act on an object is an entrance (`create`, `fadeIn`, `appear`, `write`,
  `borderThenFill`, `growFrom`, `spinIn`), the object is not on the stage before that act starts.
  If several clips on the object start together at that time, one entrance among them is enough.
  Then the object is not on the stage before them, in any order of the clips.
* An exit takes the object from what it shows to nothing. The next entrance brings it back as it was
  before the exit: with its opacity, its drawn part and its size. The two need not be of one kind.
  For example, `create` brings back what `fadeOut` took away.
* The object that a replacement brings in, and the object of a key-frame motion or of a custom
  clip, are not on the stage before their clip starts.
* All other objects are on the stage from the start.
* An object that is not drawn stays in the picture at opacity 0, with its shape, its pose and its
  place. Thus its name stays where the object is, and an element that refers to it does not move
  when the object exits.
* An element that refers to an object by its name follows the object. For example, a segment
  between two named dots follows the dots. Such an object must stay an element of the same kind. If
  a morph makes a dot into a path, a segment from this dot has no end, and `check` reports it.

# Clips
%%%
tag := "scenes-clips"
%%%

Each function below gives a clip. A clip that does not name a duration takes one second, with these
exceptions. `fadeIn`, `fadeOut` and `fade` take half a second. `borderThenFill`, `circumscribe`,
`wave` and `broadcast` take two seconds. `appear`, `vanish`, `become`, `toLayer` and `pause` take no
time.

* Entrances and exits: `create`, `uncreate`, `fadeIn`, `fadeOut`, `appear`, `vanish`, `write`,
  `unwrite`, `borderThenFill`, `growArrow`, `growFrom`, `shrinkTo`, `spinIn`, `spiralIn`.
* Moves: `slide`, `turn`, `turnAbout`, `scale`, `scaleAbout`, `applyMatrix`, `along`,
  `alongPart`.
* Changes: `fade`, `trim`, `paint`, `toLayer`, `become`, `morph`, `replace`, `copyTo`, `matchTo`.
* Emphasis: `indicate`, `wiggle`, `pulse`, `flash`, `blink`, `circumscribe`, `focusOn`,
  `passingFlash`, `wave`, `broadcast`. Each returns the object to its state. The last five are
  effects: what an effect draws between its ends is an illustration.
* Values, camera and time: `set`, `cameraTo`, `pan`, `zoom`, `follow`, `wait`, `pause`.
* Groups: `seq`, `together`, `lagged`.

A modifier follows a clip:

* `c.during d`: the clip takes `d` seconds. A group of clips is stretched to `d` seconds.
* `c.rate r`: each act, each tracked value and each camera move of the clip takes the rate `r`.
* `c.speed k`: each duration is divided by `k`.
* `c.repeated n`: the clip `n` times.
* `c.reverse`: the clip backward in time. A clip and then its reverse leave the object as it was
  before the clip. A move has a reverse under each rate. A move along a path, an entrance and an
  exit have a reverse only when the rate ends at 1. The reverse of `zoom` needs a rate that ends at
  0 or 1, or that stays between 0 and its end. A clip that goes to a value from the present value,
  for example a fade to an opacity, has no reverse. Clips together that move one object have no
  reverse. A clip that has no reverse is a problem of the scene.

* `c.turning q`: the points of a morph go on arcs of `q` of a full turn.
* `c.fading`, `c.fadingPieces`: a morph is a fade from the one drawing to the other, as a whole or
  for each part.

A paint goes to a role of the theme (for example `.accent 1`), never to a fixed color. Thus one
scene draws in the light theme and in the dark theme.

```lean (name := scenesClips)
def row : Scene Rat where
  title := "Three dots come in, turn and go out"
  stage := ["a", "b", "c"].zipIdx.map fun (n, i) =>
    dot (.pt ((i : Rat) - 1, 0)) |>.named n
  play :=
    [ lagged (1 / 2) (["a", "b", "c"].map fadeIn),
      together (["a", "b", "c"].map (turnAbout · (0, 0) 1)),
      lagged (1 / 2) (["a", "b", "c"].map fadeOut) ]
  loop := some .cut

#eval row.cues.map (·.start)
#eval row.dur
#eval decide row.Closes
```

```leanResult scenesClips
```

In a lagged group, each clip starts when the clip before it has run for the given fraction of its
duration. A scene that loops with a cut must end as it starts ({name}`PILean.Scene.Closes`). Here
the dots turn by a full turn, so they end where they start. An object that is not drawn keeps its
pose: if the dots turned by half a turn, the scene would not close, though no dot is drawn at the
end. Such a scene loops with a crossfade.

# Morphs and Parts of Formulas
%%%
tag := "scenes-morphs"
%%%

`morph n e` changes the shape of the object `n` to the shape of the element `e`. `replace n m`
changes the object `n` to the object `m` of the stage. `copyTo n m` does the same and keeps `n`. The
two elements can have different numbers of corners, holes and parts. Between the two ends each
outline goes to its matching outline. A morph starts with the object as it is at that time, with its
paint and its opacity, and ends with `e` as you wrote it. To paint the new shape, paint it during
the morph or after it. The object stays where earlier clips moved it.

A part of a formula has the name `part "eq" "b^2"`. A part takes a paint, a fade, a move, a
scaling, `indicate`, `write` and `unwrite`. A part is a symbol, a number, a group in braces, a
command with its arguments, or one of these with its scripts. Spaces do not count. `part "eq" "3"`
is every `3` in the formula. `part "eq" "3" 2` is the second one, counted from 1 in the order of
reading. A run of terms such as `7 - 3` is not a part. To name it, write `\htmlId{rest}{7 - 3}` in
the formula and use the name `part "eq" "#rest"`.

`matchTo` changes the formula to another one. The parts that both formulas have go to their new
places, and the other parts fade. Equal parts are paired in the order of reading, so that most of
them stay in order. In a change from `x + 3 - 3 = 7 - 3` to `x = 7 - 3`, the canceled terms fade
and the right side stays. A key, for example `("x^2", "x")`, pairs two parts with different names,
and `("3#2", "y")` pairs the second `3` with `y`. `problems` reports a key that is not a part, a
number that is too large, and a matching morph of an object that is not a formula.

After `matchTo`, the formula is as you wrote it. A paint, a fade or a move of a part of the old
formula goes away during the change. To paint a part of the new formula, paint it after the change.

`write` draws the outline of each glyph and then fills it. `unwrite` is the same clip backward.

A page is 960 units wide by default, and a text keeps its size on it. A formula that is alone in
its scene needs large letters. `textSize` sets their size.

```lean (name := scenesParts)
@[figure illustration]
def solve : Scene Rat where
  title := "An equation is solved for a square"
  stage := [ formula "eq" "a^2 + b^2 = c^2" |>.textSize 60 ]
  play :=
    [ write "eq",
      indicate (part "eq" "b^2"),
      paint (part "eq" "b^2") (.accent 1),
      matchTo "eq" "a^2 = c^2 - b^2" ]

#eval solve.problems
#eval (solve.standingAt (1 / 2)).exact
#eval (solve.standingAt solve.dur).exact
```

```leanResult scenesParts
```

:::figure PILeanManual.Scenes.solve (alt := "The formula a² + b² = c² is written from left to right. The part b² grows for a moment and becomes orange. Then the formula changes to a² = c² - b².")
The formula is written, `b²` is emphasized and painted, and the formula changes to the second one.
:::

# Rates
%%%
tag := "scenes-rates"
%%%

A rate gives the progress of a clip as a function of the fraction of its time.
{name}`PILean.Scene.Rate.smooth` is the default rate. It is the polynomial `3 x² − 2 x³`.

A rate is a list of knots. Each knot has a time, a value and a piece. A piece is a polynomial,
or a cubic Bézier curve of CSS. A polynomial piece gives an exact rational value at each rational
time. A CSS piece gives an approximate value, and a clip under it is an illustration.

```lean (name := scenesRates)
#eval Rate.smooth.eval (1 / 4)
#eval Rate.overshoot.eval (7 / 10)
#eval Rate.thereAndBack.final
#eval (Rate.smooth.exact, Rate.standard.exact)
```

```leanResult scenesRates
```

PILean has no rates by sine, exponential or elastic functions. Their values at rational times are
not rational numbers.

# Tracked Values and Dependent Elements
%%%
tag := "scenes-trackers"
%%%

A tracked value is a named rational number. The clip `set x v` moves it to `v`. A dependent
element is a function of the tracked values. The picture at a time applies the functions to the
values at that time.

```lean (name := scenesTrackers)
def seeker : Scene Rat where
  title := "A dot goes down a parabola"
  trackers := [("x", 3)]
  stage := [ draw (Path.start at(-4, 3) |>.quadTo at(0, -5) at(4, 3))
    |>.named "graph" ]
  derived := [ fun v =>
    dot (.pt (v "x", v "x" * v "x" / 4 - 1)) |>.named "P" ]
  play := [ set "x" 0 |>.during 2 |>.rate .linear ]

#eval (seeker.valueAt "x" 0, seeker.valueAt "x" 1, seeker.valueAt "x" 2)
```

```leanResult scenesTrackers
```

A displayed number is a dependent element. `readout name x p places` shows the tracked value `x`
at the point `p`, rounded to the given number of decimals. `number` shows a value that you
calculate.

# Trails
%%%
tag := "scenes-trails"
%%%

A trail is the path that a point made until the present time. Put it in the field `trails`.
`trail n` is the trail of the center of the object `n`. Its name is the name of the object with
`-trail` at the end. `(trail n).fading d` keeps only the last `d` seconds.

The trail of a turn is an arc by the exact turn, and the trail of a slide is a segment. If moves
overlap, or if a tracked value or another element moves the point, the trail goes through samples of
the path. Such a trail is an illustration, and the picture says so.

# The Camera
%%%
tag := "scenes-camera"
%%%

The camera is a frame: a center, a height and a ratio of width to height. The default frame is
eight units high, about the origin, with the ratio 16 to 9. The clips `pan`, `zoom` and `cameraTo`
move the frame exactly. Lines scale with the zoom of the camera.

The clip `follow n` keeps the center of the object `n` at the center of the view. The camera goes
to the object immediately when the clip starts. For a smooth start, put a `cameraTo` before it. The
center of the view is exact if the numbers of the scene hold the center of the object. If not, the
center of the view is a rational point near it, and the clip is an illustration.

The object can be a point in polar form, a point where two lines or two paths meet, or a point on a
path. The camera and the trail compute its place at each time.

An inset is a second view of the stage in a box of the page. It has its own camera. The modifier
`c.inView v` gives the camera moves of `c` to the inset `v`. The height, the zoom and the ratio of
a frame must be more than 0. An inset magnifies the geometry. The lines, the dots and the texts keep
their size on the page. To magnify them too, write `(inset …).magnifyMarks`.

An inset is an object. `fadeIn` and `fadeOut` with its name bring it in and take it away. Its box on
the page does not move and does not change its size.

The field `pinned` lists objects that stay at their place on the page when the camera moves, for
example a displayed number: `pinned := ["count"]`.

The main view shows the region of an inset as a rectangle. An inset magnifies only if its box on the
page is larger than this rectangle.

In this scene, a point turns by fifths of a turn about two centers. The camera follows it, and an
inset magnifies the region around the two centers. The inset is at the left, where the centers do
not come.

```lean (name := scenesFollow)
@[figure illustration]
def fifths : Scene Rat where
  title := "A point turns by fifths of a turn about two centers"
  stage := [ dot at(-1, 0) |>.named "a", dot at(1, 0) |>.named "b",
    dot at(1/5, 1/2) |>.named "p" ]
  trails := [ trail "p" ]
  insets := [ inset "near" (0, 0) (3/2) (1/40, 1/20) (7/20, 3/8) ]
  play :=
    [ cameraTo (1/5, 1/2) 7,
      together [
        turnsAbout "p" [((-1, 0), 1/5), ((1, 0), 1/5)] |>.during 4,
        follow "p" |>.during 4 ],
      zoom (6 / 5) |>.inView "near" ]

#eval fifths.problems.length
#eval fifths.inexact.map (·.2)
#eval (fifths.frameAt 0, fifths.frameAt 1)
```

```leanResult scenesFollow
```

```lean -show
-- at each twentieth of a second the inset shows the two centers, it is 3/2 times as large as the
-- rectangle of its region or larger, and its box is to the left of the rectangle
#guard fifths.insets.length == 1 && fifths.insets.all fun i =>
  (List.range 121).all fun k =>
    let t : Rat := fifths.dur * (k : Rat) / 120
    let page := (fifths.cameraAt t).frame
    let f := (fifths.cameraAt t "near").frame
    let left := 1 / 2 +
      (f.center.1 - f.height * f.aspect / 2 - page.center.1) / (page.height * page.aspect)
    f.center == (0, 0) && 2 < f.height * f.aspect && i.hi.1 < left &&
      3 / 2 * (f.height / page.height) ≤ i.hi.2 - i.lo.2
```

:::figure PILeanManual.Scenes.fifths (alt := "Two dots are at rest, and a third dot turns by a fifth of a turn about the left one and then by a fifth of a turn about the right one. It leaves its path as two arcs, and the view moves with it. A thin rectangle marks the region around the two dots at rest, and a larger box at the lower left shows this region magnified. At the end, the rectangle becomes smaller, and the box shows the two dots farther apart.")
A dot turns about two other dots, one after the other, and leaves its path. The view follows it. The
thin rectangle around the two dots at rest marks the region that the box at the lower left shows
magnified. At the end, the rectangle becomes smaller, and the box magnifies more.
:::

# Problems
%%%
tag := "scenes-problems"
%%%

{name}`PILean.Scene.problems` gives the problems of a scene. Do not write a scene that has a
problem. These are problems:

* a clip that names an object or a tracked value that the scene does not have
* a negative duration, wait or lag, or a rate whose knots are not in order
* two clips that change one property of one object at the same time (two moves are permitted;
  two clips that only touch are permitted), or that change one tracked value
* an entrance and an exit of one object at the same time
* two pause points, or two tracked values, with the same name
* a paint, `create` or `write` of a raster image, which has no outline, no color and no text
* the reverse of a clip that has no reverse
* a turn or a scaling about the center of an object whose center is not exact: a node placed by
  an anchor that is not its center, or an object that another turn turns at the same time
* a value out of its range, for example an opacity more than 1 or a frame height of 0
* a camera that follows an object, or a trail of an object, if the place of the object depends on
  the size of a text or on an outline: for example, a node placed by an anchor that is not its
  center, or a point at the border of a node. The same is true for an object that moves along a path
  with rounded corners
* two moves of one camera at the same time, if one sets what the other one changes: for example,
  `follow` and `pan`
* `inView` on a clip that does not move a camera
* an inset whose region does not have the ratio of its box, or whose box is not on the page.

{name}`PILean.Scene.check` gives these problems and four more. The functions that write files use
it.

* a dependent element that reads a value that the scene does not track
* a scene that loops with a cut and does not end as it starts
* a picture that has a problem of its own, for example a segment to a dot that a morph has made into
  a path. `check` looks at the pictures at the start, at the end, and at the start, the quarters and
  the end of each clip that changes a shape or moves an object along a path. In a scene with
  dependent elements it also looks at each 24th of a clip that changes a tracked value. A problem
  that comes and goes between two of these times is not seen
* an element that draws nothing at any time, for example a line between two dots that are always at
  one place. A thing that moves can have no length at a moment, and this is not a problem. The
  functions that write files also refuse an arrow between two nodes that overlap all the time. A
  round cap on a closed path is a problem in the same way: only if no clip draws a part of the path.

{name}`PILean.Scene.Problem.text` says a problem in a sentence.

```lean (name := scenesProblems)
#eval ({ stage := [box (-1, -1) (1, 1) |>.named "sq"],
         play := [fadeIn "sq", fadeOut "circle"] } : Scene Rat).problems
```

```leanResult scenesProblems
```

# The Scene at a Time
%%%
tag := "scenes-at-a-time"
%%%

You can calculate the values of a scene at a rational time: the pose of an object, its opacity, the
tracked values and the frame. The picture does not change where no clip runs.

```lean (name := scenesPose)
#eval (movingAround.poseAt "square" (7 / 2)).length
```

```leanResult scenesPose
```

Some clips are illustrations between their ends: a clip under a CSS rate, a morph, writing, and
a part of an outline or a move along a path when the field does not hold the lengths where the
path is drawn. Examples are a circle, and a path under a shear or under a scaling by two
factors. A path with rounded corners is an example too: PILean draws the curves of its corners, and
the drawn part and the moving object are on them. The same rule holds after the clip. A picture that
shows a part of an outline, or an object on a path, is exact only if the field holds the lengths. A
custom clip, a dependent element and a key-frame motion are functions of time: the
picture at a time is the value of the function. The table shows such a clip as exact. The
picture at a time is exact when the picture core finds no floating part in the value, for
example no turn that the field does not hold. A key-frame motion that gives a reason for its
pictures between its key frames is exact at its key frames only.
{name}`PILean.Scene.table` lists each clip with its times and its reasons.
{name}`PILean.Scene.standingAt` tells if the picture at a time is exact. While an illustration runs,
the picture is not exact.

```lean (name := scenesExact)
@[figure illustration]
def squareToCircle : Scene Rat where
  title := "A square becomes a circle"
  stage := [ box (-1, -1) (1, 1) |>.named "shape" ]
  play :=
    [ create "shape",
      morph "shape" (circle at(0, 0) at(1, 0)),
      fadeOut "shape" ]
  loop := some (.crossfade (1 / 2))

#eval squareToCircle.inexact
#eval (squareToCircle.standingAt (3 / 2)).exact
#eval (squareToCircle.standingAt 2).exact
```

```leanResult scenesExact
```

:::figure PILeanManual.Scenes.squareToCircle (alt := "The outline of a square is drawn from one point around to that point. The square changes to a circle, and the circle fades out. Then the scene starts again.")
The outline of a square is drawn, changes to a circle and fades out.
:::

The pose of an object does not tell if a reader sees it. An object can be at opacity 0, in the color
of the page, under another object or outside the view. Look at the frames of your scene.

# Outputs
%%%
tag := "scenes-outputs"
%%%

These functions write a scene to files. Each of them reads the picture of the scene at some times.
A scene that has a problem gives no file.

* {name}`PILean.Scene.web` gives one animated SVG file for a web page, with its pause points and
  its stills. It has a light picture and a dark picture.
* {name}`PILean.Scene.toGif` and {name}`PILean.Scene.toApng` give one animated image.
* {name}`PILean.Scene.writePngs` writes one PNG file for each frame.
* {name}`PILean.Scene.toMov` gives a QuickTime movie with exact frames. {name}`PILean.Scene.toMp4`
  gives an MP4 file for players. A movie file does not store that a scene repeats: the player
  decides.
* {name}`PILean.Scene.toSlides` gives a PDF file with one page for each pause point.

The times of the pictures are exact:

* Frame `i` at `fps` frames per second is the picture at `i / fps`
  ({name}`PILean.Scene.frame'`).
* A slide is the picture at a pause point ({name}`PILean.Scene.slides`). It shows what the clips
  before the pause in the play have made. If the clip after the pause changes the picture
  immediately, for example `appear` or `become`, the slide does not have this change. The animated
  file has it at the time of the pause. To let the film rest on the picture of the slide, put a
  `wait` after the pause.
* {name}`PILean.Scene.atAll` gives the pictures at many times and prepares the scene only once.

These functions also write a scene that has no title and no description. Then the file does not tell
what it shows.

## A Compiled Program
%%%
tag := "scenes-compiled"
%%%

Write a scene from a compiled program. `#eval` and `lean --run` do not compile your code or PILean:
they interpret it, and this is slow. A film has hundreds of pictures, so a scene that a compiled
program writes in a short time can stop an editor for a long time. In `#eval`, look only at data of
the scene, for example `problems`, `dur` and `poseAt`. The same is true for panels, plots and all
other pictures that you draw many times.

This program is a whole file. Write it as `Film.lean` into the folder of a project that has PILean
({ref "install"}[Adding PILean to a Project]):

```leanText
import PILean
open PILean PILean.Picture PILean.Scene

def movingAround : Scene Rat where
  title := "A square moves around"
  stage := [ box (-1, -1) (1, 1) |>.tint |>.named "square" ]
  play :=
    [ slide "square" (-3, 0),
      paint "square" (.accent 1),
      scaleAbout "square" (-3, 0) (3 / 10),
      turnAbout "square" (-3, 0) (1 / 10) ]

def main : IO UInt32 := do
  match movingAround.web with
  | .ok film => IO.FS.writeFile "square.svg" film.svg; return 0
  | .error why => IO.eprintln why; return 1
```

Add an executable to the project. Its root is the name of the file. The name `Main` is not free in a
project that `lake new` made: the executable of the project has it. In a `lakefile.lean`, add these
lines at the end of the file:

```leanText
lean_exe film where
  root := `Film
```

In a `lakefile.toml`, add these lines at the end:

```tomlText
[[lean_exe]]
name = "film"
root = "Film"
```

Then `lake exe film` compiles the program, runs it, and writes `square.svg` in the present folder.
Lake compiles PILean one time. After a change of the scene, it compiles only your file.

## The Web File
%%%
tag := "scenes-web"
%%%

{name}`PILean.Scene.web` writes the web file: one animated SVG picture, without scripts.

* An inset is a second view in the file, with its own animated camera. The shapes that it shows are
  written a second time, without those that its region never meets.
* A trail is one line of which a growing part is drawn. A trail that fades is one such line for each
  of its steps. It is small when its point goes along segments and arcs under a linear rate
  (`.rate .linear`). Under another rate, or with moves that overlap, each step is followed by
  itself, and a few seconds can take a megabyte. Above the limit
  {name}`PILean.Scene.WebOptions.trailBytes` there is no file. Fewer `steps` or a shorter time make
  it smaller.
* A number that changes shows its glyphs in turn. The number of glyphs that a file holds grows with
  the number of different texts, so show fewer decimals when a value runs fast.
* A mark that is fixed to the page stays outside of the camera.
* Motion that an animated attribute cannot give exactly is written at many times, within a twentieth
  of a pixel. {name}`PILean.Scene.WebData.sampled` lists the objects for which this was done, and
  `(camera)` or `(name camera)` for a camera.
* A scene that cannot be written gives an error with the reason, and no file.

# A Scene on a Page
%%%
tag := "scenes-page"
%%%

A scene that is marked `@[figure]` is a figure. `:::figure` shows it in a Verso page, with the
controls that a {ref "motions-page"}[motion] has. Each pause point is a step. The directive takes
the full name of the scene.

```lean
@[figure illustration]
def squareSlides : Scene Rat where
  title := "A square moves"
  stage := [ box (-1, -1) (1, 1) |>.tint |>.named "square" ]
  play :=
    [ pause "start" "The square starts at the origin.",
      slide "square" (3, 0),
      pause "end" "The square moves to $(3, 0)$." ]
```

```
:::figure PILeanManual.Scenes.squareSlides
  (alt := "A square moves three units to the right.")
A square moves.
:::
```

:::figure PILeanManual.Scenes.squareSlides (alt := "A square moves three units to the right.")
A square moves.
:::

* *Caption*: the text of a pause point. A formula is between dollar signs. `\\$` is a dollar sign.
* *End*: a scene with a `loop` starts again. A scene without one plays once and stays on its last
  picture, and a button plays it again.
* *Poster*: the picture that waits when the reader does not want motion. `poster` of the scene
  gives its time.
* *Stills*: print, and a page without scripts, show the picture of each pause point with its
  caption. They show the poster when the scene has no pause point.

The page shows the caption of a step while the scene moves to the pause point of that step.

{name}`PILean.Scene.web` has these limits:

* It can give an error and no file if a shape turns and the speed of the turn changes very quickly.
  The message contains the words "too fast to follow". `toGif`, `toApng` and `toMov` do not have this
  limit. A jump of the angle, as of a clock hand that ticks, is not an error.
* If a number or a text changes more than sixty times in a second, the file shows sixty pictures in
  each second of that clip.

An HTML page that is not a Verso document shows the same. {name}`PILeanVerso.scenePage` gives the
text of a page, in one file. {name}`PILeanVerso.sceneFigure` and {name}`PILeanVerso.sceneHead` give
its parts, for a page of your own. {name}`PILeanVerso.pageScene` prepares a scene for such a page: it
computes the film.

```lean
def squarePage : Except String String := do
  let square ← PILeanVerso.pageScene squareSlides "square"
    (caption := "A square moves.")
  PILeanVerso.scenePage "A scene" #[square]
```

*Each scene on a page needs a text for a reader who cannot see it.* `:::figure` takes it from `alt`,
and refuses a figure without it. {name}`PILeanVerso.pageScene` takes it from the description of the
scene, or from its title. It refuses a scene that has neither, before it computes the film. Thus you
do not wait for a film that the page cannot use.

```lean -show
end PILeanManual.Scenes
```
