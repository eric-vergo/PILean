/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Scene.Number

/-!
# The surface of a scene

What an author writes. A scene is a record with a stage and a play:

```
def movingAround : Scene Rat where
  stage := [ box (-1, -1) (1, 1) |>.tint |>.named "square" ]
  play :=
    [ slide "square" (-3, 0),
      paint "square" (.accent 1),
      scaleAbout "square" (-3, 0) (3 / 10),
      turnAbout "square" (-3, 0) (1 / 10) ]
```

The stage is a list of elements of the picture core, with its builders and modifiers; a named
element is an object. The play is a list of clips, one after the other. Each function of this
module gives a clip: an act on an object by its name (`create`, `fadeIn`, `slide`, `turnAbout`,
`paint`, …), a change of a tracked value (`set`), a camera move (`cameraTo`, `pan`, `zoom`,
`follow`), a wait, a pause point, or a group of clips (`seq`, `together`, `lagged`). A modifier
follows a clip, as a modifier of the picture core follows an element:
`slide "a" (1, 0) |>.during 2 |>.rate .linear`, `c.repeated 3`, `c.reverse`, `c.speed 2`.

A clip that names no duration takes `clipDur` (1 second); a fade takes `fadeDur` (1/2); `appear`,
`vanish`, `become` and `toLayer` take none. The rate of a clip that names none is `Rate.smooth`.

## Main definitions

* Entrances and exits: `create`, `uncreate`, `fadeIn`, `fadeOut`, `appear`, `vanish`, `write`,
  `unwrite`, `growFrom`, `shrinkTo`, `borderThenFill`, `growArrow`, `spinIn`,
  `spiralIn`.
* Moves: `slide`, `turn`, `turnAbout`, `scale`, `scaleAbout`, `applyMatrix`, `along`,
  `alongPart`.
* Changes: `fade`, `trim`, `paint`, `toLayer`, `become`, `morph`, `replace`, `matchTo`.
* Emphasis: `indicate`, `wiggle`, `pulse`, `flash`, `blink`, `circumscribe`, `focusOn`,
  `passingFlash`, `wave`, `broadcast`.
* Values, camera, time: `set`, `cameraTo`, `pan`, `zoom`, `follow`, `Clip.inView`, `wait`,
  `pause`, `inset`.
* Trails: `trail`, `trailOf`, `Trail.fading`; a point under turns: `turnsAbout`, `turnsPath`,
  `turnsDots`.
* Groups: `seq`, `together`, `lagged`.
* Slots: `motion`, `custom`.
* Ways of a change: `copyTo`, `Clip.turning`, `Clip.fading`, `Clip.fadingPieces`.
* `box`: a rectangle that turns.
* `formula`, `part`: a formula as a node, and the id of one of its parts.
-/

namespace PILean.Scene

open Picture Vec

variable {K : Type}

/-- The duration of a clip that names none, in seconds. -/
def clipDur : Rat := 1

/-- The duration of a fade that names none, in seconds. -/
def fadeDur : Rat := 1 / 2

/-! ### Entrances and exits -/

/-- The object's outline is drawn, and its fill comes with it (an entrance). Manim: `Create`. -/
def create (n : String) : Clip K := .act n .create clipDur .smooth

/-- The object's outline is undone (an exit). Manim: `Uncreate`. -/
def uncreate (n : String) : Clip K := .act n .uncreate clipDur .smooth

/-- The object fades in (an entrance). Manim: `FadeIn`. -/
def fadeIn (n : String) : Clip K := .act n .fadeIn fadeDur .smooth

/-- The object fades out (an exit). Manim: `FadeOut`. -/
def fadeOut (n : String) : Clip K := .act n .fadeOut fadeDur .smooth

/-- The object enters with no transition. Manim: `Scene.add`. -/
def appear (n : String) : Clip K := .act n .appear 0 .smooth

/-- The object exits with no transition. Manim: `Scene.remove`. -/
def vanish (n : String) : Clip K := .act n .vanish 0 .smooth

/-- The formula, or a part of one, is written (an entrance): the border of each glyph is drawn
and then filled, one glyph after the other. Manim: `Write`. -/
def write (n : String) : Clip K := .act n .write clipDur .smooth

/-- The formula is unwritten (an exit). Manim: `Unwrite`. -/
def unwrite (n : String) : Clip K := .act n .unwrite clipDur .smooth

/-! ### Moves -/

/-- The object slides along the world vector `v`. Manim: `.animate.shift`. -/
def slide (n : String) (v : K × K) : Clip K := .act n (.slide v) clipDur .smooth

/-- The object turns by `by_` of a full turn about its center. Manim: `Rotate`. -/
def turn (n : String) (by_ : Turn) : Clip K := .act n (.turn by_ none) clipDur .smooth

/-- The object turns by `by_` of a full turn about the point `c` of its coordinates: a world
point, or, while the object is on a path, a point relative to its place there. Manim: `Rotate`
with `about_point`. -/
def turnAbout (n : String) (c : K × K) (by_ : Turn) : Clip K :=
  .act n (.turn by_ (some c)) clipDur .smooth

/-- The object is scaled by `k` about its center. Manim: `.animate.scale`, `ScaleInPlace`. -/
def scale (n : String) (k : Rat) : Clip K := .act n (.scale k none) clipDur .smooth

/-- The object is scaled by `k` about the point `c` of its coordinates: a world point, or, while
the object is on a path, a point relative to its place there. Manim: `.animate.scale` with
`about_point`. -/
def scaleAbout (n : String) (c : K × K) (k : Rat) : Clip K :=
  .act n (.scale k (some c)) clipDur .smooth

/-- The object goes to its image under the matrix `(a c; b d)`. Manim: `ApplyMatrix`. -/
def applyMatrix (n : String) (a b c d : K) : Clip K := .act n (.apply a b c d) clipDur .smooth

/-- The origin of the object moves along the named path, from its start to its end by its
length. While an object is on a path, its other moves are about its origin there. Manim:
`MoveAlongPath`. -/
def along (n path : String) : Clip K := .act n (.along path) clipDur .smooth

/-- The origin of the object moves along the named path from the fraction `lo` to the fraction
`hi` of its length. -/
def alongPart (n path : String) (lo hi : Rat) : Clip K :=
  .act n (.along path lo hi) clipDur .smooth

/-! ### Changes -/

/-- The object's opacity goes to `to`. -/
def fade (n : String) (to : Rat) : Clip K := .act n (.fade to) fadeDur .smooth

/-- The drawn part of the object's outline goes to the fractions from `lo` to `hi` of its length.
Manim: `ShowPartial`. -/
def trim (n : String) (lo hi : Rat) : Clip K := .act n (.trim lo hi) clipDur .smooth

/-- The object changes color to the role `role` of the theme. Manim: `FadeToColor`,
`.animate.set_color`. -/
def paint (n : String) (role : Role) : Clip K := .act n (.paint role) clipDur .smooth

/-- The object goes to the layer `layer`. Manim: `set_z_index`. -/
def toLayer (n : String) (layer : Layer) : Clip K := .act n (.setZ layer) 0 .smooth

/-- The object becomes the element `e`. Manim: `Mobject.become`. -/
def become (n : String) (e : Elem K) : Clip K := .act n (.become e) 0 .smooth

/-- The object changes shape into `to` and keeps its name: the points of its outlines go to
matching points of the outlines of `to` (`PILean.Morph.match?`). It starts as it stands, with
its paint and its opacity, and ends as `to` is written, where the object is then; an act that runs
with the morph or comes later is on the new shape. The shapes between the two ends are an
illustration. Manim: `Transform`. -/
def morph (n : String) (to : Elem K) : Clip K := .act n (.morph to) clipDur .smooth

/-- The object changes into the object `by_`, which takes its place. Manim:
`ReplacementTransform`. -/
def replace (n by_ : String) : Clip K := .act n (.replace by_) clipDur .smooth

/-- A copy of the object changes into the object `by_`, and the object stays. Manim:
`TransformFromCopy`. -/
def copyTo (n by_ : String) : Clip K := .act n (.replace by_ { copy := true }) clipDur .smooth

/-- The clip with another way of its morphs and replacements. -/
def Clip.morphing (c : Clip K) (f : Morphing → Morphing) : Clip K :=
  c.mapLeaves fun
    | .act n (.morph to how) d r => .act n (.morph to (f how)) d r
    | .act n (.replace b how) d r => .act n (.replace b (f how)) d r
    | l => l

/-- The clip with the points of its morphs, replacements and matching morphs on arcs of `q` of a
full turn, counterclockwise. Manim: `path_arc`, `ClockwiseTransform`, `CounterclockwiseTransform`
(a turn of `-1 / 2` and of `1 / 2`). -/
def Clip.turning (c : Clip K) (q : Turn) : Clip K :=
  (c.morphing fun h => { h with turn := q }).mapLeaves fun
    | .act n (.matchTo tex keys _) d r => .act n (.matchTo tex keys q) d r
    | l => l

/-- The clip with its morphs and replacements as fades: the first drawing is stretched to the box
of the second and fades out, and the second comes from the box of the first and fades in. Manim:
`FadeTransform`. -/
def Clip.fading (c : Clip K) : Clip K := c.morphing fun h => { h with kind := .fade }

/-- The clip with its morphs and replacements as fades of each part by itself. Manim:
`FadeTransformPieces`. -/
def Clip.fadingPieces (c : Clip K) : Clip K := c.morphing fun h => { h with kind := .pieces }

/-- The formula changes into the formula `tex`, part by part, and ends as `tex` is written. The
symbols of both formulas are paired in the order of reading, so that as much as possible stays in
order; a term that changes its place goes to the nearest term that is equal to it; the rest fades.
A pair in `keys` sends the part of the first name in the formula to the part of the second name in
`tex`. The names are those of `part` (`"3#2"` is the second `3`), and a key that names no part is
reported.

What was done to the parts of the formula before the change (a paint, a fade, a move) blends away
during the change. An act on a part that starts after the change names a part of `tex`. Manim:
`TransformMatchingTex`. -/
def matchTo (n : String) (tex : String) (keys : List (String × String) := []) : Clip K :=
  .act n (.matchTo tex keys) clipDur .smooth

/-! ### Values, camera, time -/

/-- The tracked value `x` goes to `to`. Manim: `ValueTracker.animate.set_value`. -/
def set (x : String) (to : Rat) : Clip K := .set x to clipDur .smooth

/-- Nothing changes for `d` seconds. Manim: `Scene.wait`. -/
def wait (d : Rat := 1) : Clip K := .wait d

/-- A pause point with a caption: a slide. Manim: `Scene.next_section`. -/
def pause (name : String) (caption : String := "") : Clip K := .pause name caption

/-- The camera moves to the frame about `center` of the height `height`. Manim:
`camera.frame.animate.move_to`, `.set(height := …)`. -/
def cameraTo (center : Rat × Rat) (height : Rat) : Clip K :=
  .camera "" (.to center height) clipDur .smooth

/-- The camera moves along `v`. -/
def pan (v : Rat × Rat) : Clip K := .camera "" (.pan v) clipDur .smooth

/-- The camera zooms by `k`. Manim: `camera.frame.animate.scale (1 / k)`. -/
def zoom (k : Rat) : Clip K := .camera "" (.zoom k) clipDur .smooth

/-- For the time of the clip, the camera's center is the center of the object `n` as it is drawn;
after the clip the camera stays where it is. The camera goes to the object at once when the clip
starts: a `cameraTo` before it brings the camera there smoothly. Manim: an updater on
`camera.frame`. -/
def follow (n : String) : Clip K := .camera "" (.follow n) clipDur .linear

/-- Why `Clip.inView` cannot make a clip. -/
def noCameraMove : String := "a clip without a camera move has no view (`Clip.inView`)"

/-- The clip for the camera of the inset `view`: each camera move of the clip moves the region that
the inset shows. A clip without a camera move is a problem of the scene (`Clip.invalid`). Manim:
moves of `zoomed_camera.frame`. -/
def Clip.inView (c : Clip K) (view : String) : Clip K :=
  let moves := (c.cues 0).any fun c =>
    match c.clip with
    | .camera .. => true
    | _ => false
  if moves then
    c.mapLeaves fun
      | .camera _ a d r => .camera view a d r
      | l => l
  else .invalid noCameraMove c

/-- An inset named `name` in the box of the page from `lo` to `hi` (fractions of the page, from its
lower left corner): it shows the region about `center` of the height `height`. `page` is the aspect
of the scene's frame. Manim: `ZoomedScene`. -/
def inset (name : String) (center : Rat × Rat) (height : Rat) (lo hi : Rat × Rat)
    (page : Rat := 16 / 9) (border : StyleDelta := {}) (region : Option StyleDelta := some {}) :
    Inset :=
  let i : Inset := { name, source := { center, height }, lo, hi, border, region }
  { i with source := { i.source with aspect := i.boxAspect page } }

/-- The inset with its marks magnified as its geometry is: line widths, dots and texts grow with the
region, as under a magnifying glass. -/
def Inset.magnifyMarks (i : Inset) : Inset := { i with marks := none }

/-- The trail of the center of the object `n`, from the start of the scene, in the style `style`.
Manim: `TracedPath`. -/
def trail (n : String) (style : StyleDelta := {}) : Trail K := { of := n, style }

/-- The trail of the point `p` of the object `n`, in the coordinates of the object before its
moves. -/
def trailOf (n : String) (p : K × K) (style : StyleDelta := {}) : Trail K :=
  { of := n, point := some p, style }

/-- The trail, with each part gone `d` seconds after it was traced. Manim: `dissipating_time`. In a
web file (`Scene.web`) such a trail is small when its point goes along segments and arcs under a
linear rate. Under another rate, or where the point is sampled, each of the `steps` parts is
followed by itself: a few seconds can take a megabyte, and a scene above `WebOptions.trailBytes` is
refused. -/
def Trail.fading (tr : Trail K) (d : Rat) : Trail K := { tr with fade := some d }

/-! ### A point under a sequence of turns -/

/-- The object `n` makes the turns one after the other: each is a center and a turn about it. -/
def turnsAbout (n : String) (turns : List ((K × K) × Turn)) : Clip K :=
  .seq (turns.map fun (c, q) => turnAbout n c q)

/-- The path that the point `p` traces under the turns, one after the other: an arc for each. It is
exact as data for every turn, also for one that the field does not hold. -/
def turnsPath (p : K × K) (turns : List ((K × K) × Turn)) : Picture.Path (Coord K) :=
  .segs (.move (.pt p) :: turns.map fun (c, q) => .arcBy (.pt c) q)

/-- A dot at the point `p` and at each place where a turn takes it: `turns.length + 1` dots. Each
is the first dot under the turns so far. -/
def turnsDots [Scalar K] (p : K × K) (turns : List ((K × K) × Turn)) : List (Elem K) :=
  (List.range (turns.length + 1)).map fun k =>
    (turns.take k).foldl (fun e (c, q) => e.rotate q c) (dot (.pt p))

/-! ### Groups -/

/-- The clips one after the other. Manim: `Succession`. -/
def seq (cs : List (Clip K)) : Clip K := .seq cs

/-- The clips together. Manim: `AnimationGroup`, several animations in one `play`. -/
def together (cs : List (Clip K)) : Clip K := .par cs

/-- The clips with lagged starts: each starts when the one before it has run for the fraction
`ratio` of its duration. Manim: `LaggedStart`. -/
def lagged (ratio : Rat) (cs : List (Clip K)) : Clip K := .lag ratio cs

/-! ### Slots -/

/-- A key-frame motion as the object `n` (`Scene.Embedded`). -/
def motion (n : String) (m : Embedded K) : Clip K := .motion n m

/-- The object is `f t` at `t` seconds into the clip: the way out of the model. A function of
time is exact as the value that it gives: the table lists it as exact, and the picture core lists
the floating parts of the element `f t` at each time. -/
def custom (n : String) (d : Rat) (f : Rat → Elem K) : Clip K := .custom n d f

/-! ### Emphasis and entrances made of acts -/

/-- The object grows and takes the highlight color, then returns. Manim: `Indicate`. -/
def indicate (n : String) (k : Rat := 6 / 5) : Clip K :=
  (Clip.par [scale n k, paint n .highlight]).rate .thereAndBack

/-- The object turns a little to each side and returns. Manim: `Wiggle`. Over the rationals, the
turn by `1 / 100` of a turn is not held between the ends, so the pictures there have the floating
reason `turn`. -/
def wiggle (n : String) (by_ : Turn := 1 / 100) : Clip K := (turn n by_).rate .wiggle

/-- The object grows by `k` and returns, with no change of color. -/
def pulse (n : String) (k : Rat := 6 / 5) : Clip K := (scale n k).rate .thereAndBack

/-- The object takes the color of the role and returns. Manim: `Flash` on the object itself. -/
def flash (n : String) (role : Role := .highlight) : Clip K :=
  (paint n role).rate .thereAndBack

/-- Why `growFrom` and `spinIn` cannot make a clip. -/
def noSize : String :=
  "an object grows from a positive fraction of its size (from nothing it would stay nothing)"

/-- The clip `c` of an object that grows from the fraction `from_` of its size, or the problem
`noSize`. -/
def growing (from_ : Rat) (c : Clip K) : Clip K := if 0 < from_ then c else .invalid noSize c

/-- The object grows from the point `c` as it fades in (an entrance): it starts at the fraction
`from_` of its size, which is positive (else the clip is a problem of the scene). Manim:
`GrowFromPoint`, `GrowFromCenter`. -/
def growFrom [Scalar K] (n : String) (c : K × K) (from_ : Rat := 1 / 100) : Clip K :=
  growing from_ <| .par [.act n .fadeIn clipDur .smooth, .act n (.scale from_ (some c)) 0 .smooth,
    .act n (.scale (1 / from_) (some c)) clipDur .smooth]

/-- The object shrinks to the point `c` as it fades out (an exit): it ends at the fraction `to`
of its size, and the next entrance brings it back in the size that it had. Manim:
`ShrinkToCenter`. -/
def shrinkTo (n : String) (c : K × K) (to : Rat := 1 / 100) : Clip K :=
  .par [.act n (.shrink to c) clipDur .smooth, .act n .fadeOut clipDur .smooth]

/-- The outline of the object is drawn, then its fill fades in (an entrance). Its reverse takes the
fill away, then the outline. Manim: `DrawBorderThenFill`. -/
def borderThenFill (n : String) : Clip K := .act n .borderThenFill (2 * clipDur) .smooth

/-- The object, an arrow or a line with a tip, grows from its start to its end (an entrance): the
tip is at the growing end at every time. Manim: `GrowArrow`. -/
def growArrow (n : String) : Clip K := create n

/-- The object spins in at the point `c` (an entrance): it grows from the fraction `from_` of its
size, which is positive, as it fades in and makes the turn `by_`, and ends in its own pose. Manim:
`SpinInFromNothing`. -/
def spinIn [Scalar K] (n : String) (c : K × K) (by_ : Turn := 1 / 2) (from_ : Rat := 1 / 100) :
    Clip K :=
  growing from_ <| .par [.act n .fadeIn clipDur .smooth, .act n (.turn (-by_) (some c)) 0 .smooth,
    .act n (.scale from_ (some c)) 0 .smooth, .act n (.scale (1 / from_) (some c)) clipDur .smooth,
    .act n (.turn by_ (some c)) clipDur .smooth]

/-- The objects come in on spirals about the point `c` (an entrance). Each is given with its center:
it starts `far` times as far from `c` in addition, and slides to its place while it turns about `c`
by `by_` and fades in; it ends in its own pose. Manim: `SpiralIn`. -/
def spiralIn [Scalar K] (parts : List (String × (K × K))) (c : K × K) (by_ : Turn := 1)
    (far : Rat := 8) : Clip K :=
  .par (parts.map fun (n, m) =>
    let v := vsmul (Scalar.ofRat far) (vsub m c)
    .par [.act n .fadeIn clipDur .smooth, .act n (.slide v) 0 .smooth,
      .act n (.slide (vneg v)) clipDur .smooth, .act n (.turn (-by_) (some c)) 0 .smooth,
      .act n (.turn by_ (some c)) clipDur .smooth])

/-- The object vanishes and appears `times` times in the time of the clip. Manim: `Blink`. -/
def blink (n : String) (times : Nat := 2) : Clip K :=
  let d := clipDur / (2 * (max times 1 : Nat) : Rat)
  .times times (.seq [vanish n, .wait d, appear n, .wait d])

/-! ### Effects

Each effect leaves the object as it was, and is an illustration while it runs. -/

/-- A line is drawn around the object and undone: a rectangle, or an ellipse when `round`. Manim:
`Circumscribe`. -/
def circumscribe (n : String) (role : Role := .highlight) (round : Bool := false) (sep : Rat := 6) :
    Clip K :=
  .act n (.effect (.circumscribe role round sep)) (2 * clipDur) .smooth

/-- A translucent disk shrinks onto the object from the radius `radius`. Manim: `FocusOn`. -/
def focusOn (n : String) (role : Role := .highlight) (radius : Rat := 4) : Clip K :=
  .act n (.effect (.focus role radius)) clipDur .smooth

/-- A bright part of the outline, the fraction `share` of its length, runs along the object. Manim:
`ShowPassingFlash`. -/
def passingFlash (n : String) (role : Role := .highlight) (share : Rat := 1 / 4) : Clip K :=
  .act n (.effect (.passingFlash role share)) clipDur .linear

/-- A pulse along `v` runs through the object from its left to its right. Manim: `ApplyWave`. -/
def wave (n : String) (v : Rat × Rat := (0, 1 / 4)) (share : Rat := 1 / 2) : Clip K :=
  .act n (.effect (.wave v share)) (2 * clipDur) .linear

/-- `count` circles start at the center of the object, grow to the radius `radius` and fade. Manim:
`Broadcast`. -/
def broadcast (n : String) (role : Role := .highlight) (count : Nat := 4) (radius : Rat := 2) :
    Clip K :=
  .act n (.effect (.broadcast role count radius)) (2 * clipDur) .linear

/-! ### Shapes -/

/-- The rectangle with the opposite corners `lo` and `hi`, as a polygon through its four corners:
under a turn it stays a rectangle, as `Picture.rect` with two points as corners does. -/
def box (lo hi : K × K) : Elem K :=
  polygon [.pt lo, .pt (hi.1, lo.2), .pt hi, .pt (lo.1, hi.2)]

/-! ### Formulas -/

/-- A formula as a node with the name `n`: the LaTeX source `tex` in mathematics mode. -/
def formula [Scalar K] (n : String) (tex : String) : Elem K := node n ("$" ++ tex ++ "$")

/-- The id of a part of the formula `f`, by its source text `src`: every occurrence of `src`, or
with a number `k` the occurrence `k`, counted from 1 in the order of reading. A number that is too
large is reported.

A part is what the typesetter sets as one: a symbol, a number, a group in braces, a command with
its arguments, or one of these with its scripts (`3`, `\pi`, `b^2`, `\frac{a}{b}`). Spaces in `src`
do not count. A run of terms such as `7 - 3` is no part; write it as `\htmlId{rest}{7 - 3}` in the
formula, and `#rest` names it. The acts `paint`, `flash`, `indicate`, `wiggle`, `pulse`, `turn`,
`scale`, `slide`, `fade`, `fadeIn`, `fadeOut`, `appear`, `vanish`, `write`, `unwrite`, `create` and
`uncreate` take a part, and so does a box that fits around elements (`Picture.fit`). -/
def part (f : String) (src : String) (k : Nat := 0) : String :=
  if k = 0 then f ++ "." ++ src else f ++ "." ++ src ++ "#" ++ toString k

end PILean.Scene
