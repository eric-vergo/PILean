/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Build
import PILean.Scene.Rate

/-!
# The scene: its data

A scene is one model of animation over the picture core (`PILean.Picture`). It has a stage and a
play.

* The **stage** is a list of elements of a picture. An object of the scene is a named element. A
  clip names its object by the element's id, a string.
* The **play** is a list of clips, played in order. A clip is an act on an object for a time
  under a rate, a change of a tracked value, a move of the camera, a wait, a pause point, a
  key-frame motion, a function of time, or clips in sequence, together, or with lagged starts.
* The **denotation** is `Scene.at` (`PILean.Scene.Semantics`): the picture at each rational time.

Times are rational numbers of seconds. A turn is a rational fraction of a full turn. This module
holds the types; nothing here computes.

## Main definitions

* `Scene.Act`, `Scene.Channel`, `Scene.Why`: what an object does in a clip, the property that it
  changes, and why a clip is an illustration between its ends.
* `Scene.Effect`: effects that draw attention to an object.
* `Scene.Frame`, `Scene.CameraAct`, `Scene.Inset`: the camera.
* `Scene.Trail`: the path that a point of an object has traced.
* `Scene.Embedded`: what a scene needs of a key-frame motion (the slot that the motions of
  `PILean.Anim` and `PILean.Plane` fill).
* `Scene.Clip`, `Scene.Seam`, `PILean.Scene`.
-/

namespace PILean

namespace Scene

open Picture

/-! ### Effects -/

/-- An effect that draws attention to an object for the time of a clip and leaves the object as it
is. An effect is data: the drawing that it adds at a progress is `Effect.overlay`, and the shape
that `wave` gives the object is `Elem.wave` (`PILean.Scene.Effect`). What an effect shows is an
illustration (`Why.effect`). Lengths named `sep` are in points of the page, and the others in
units of the coordinates around the object. -/
inductive Effect where
  /-- A line in the ink `role` is drawn around the object, `sep` points outside its box, in the
  first half of the clip, and undone from its start in the second half: a rectangle, or an ellipse
  when `round`. -/
  | circumscribe (role : Role := .highlight) (round : Bool := false) (sep : Rat := 6)
  /-- A translucent disk in the ink `role` about the center of the box of the object shrinks from
  the radius `radius` to nothing while its opacity goes from 0 to `depth`. -/
  | focus (role : Role := .highlight) (radius : Rat := 4) (depth : Rat := 1 / 4)
  /-- A bright part of the outline of the object, the fraction `share` of its length, runs along
  it from its start to its end. -/
  | passingFlash (role : Role := .highlight) (share : Rat := 1 / 4)
  /-- A pulse runs through the object from its left to its right: each point of its outline is
  displaced along the vector `v` as the pulse passes it. The pulse reaches the fraction `share` of
  the width of the object to each side of its middle. -/
  | wave (v : Rat × Rat := (0, 1 / 4)) (share : Rat := 1 / 2)
  /-- `count` circles in the ink `role` start one after the other at the center of the box of the
  object, grow to the radius `radius` and fade. -/
  | broadcast (role : Role := .highlight) (count : Nat := 4) (radius : Rat := 2)
  deriving DecidableEq, Repr

/-- The name of the kind of an effect, for the table of clips. -/
def Effect.kind : Effect → String
  | .circumscribe .. => "circumscribe" | .focus .. => "focus" | .passingFlash .. => "passing flash"
  | .wave .. => "wave" | .broadcast .. => "broadcast"

/-- What is out of range in the numbers of the effect, when something is. -/
def Effect.problem? : Effect → Option String
  | .circumscribe _ _ sep => if 0 ≤ sep then none else some "the room of a circumscribed line"
  | .focus _ r d => if 0 < r && 0 < d && d ≤ 1 then none else some "the disk of a focus"
  | .passingFlash _ w => if 0 < w && w ≤ 1 then none else some "the share of a passing flash"
  | .wave _ w => if 0 < w then none else some "the share of a wave"
  | .broadcast _ n r => if 0 < n && 0 < r then none else some "the circles of a broadcast"

/-! ### Acts -/

/-- What an object does in a clip. An act is data with no function inside, so a writer can
compile it. At the progress `p` of its clip, an act is done to the
fraction `p`. -/
inductive Act (K : Type) where
  /-- A turn by `by_` of a full turn about `about`, counterclockwise. `none` is the center of the
  object (`Scene.centerOf?`). -/
  | turn (by_ : Turn) (about : Option (K × K) := none)
  /-- A slide along the world vector `v`. -/
  | slide (v : K × K)
  /-- A scaling by `k` about `about` (`none`: the center of the object): at the progress `p`, by
  `1 + (k - 1) p`. -/
  | scale (k : Rat) (about : Option (K × K) := none)
  /-- The linear map with the matrix `(a c; b d)`: at the progress `p`, the map
  `(1 - p) I + p M`. -/
  | apply (a b c d : K)
  /-- A move along the named path of the stage: at the progress `p`, the origin of the object is
  at the fraction `lo + (hi - lo) p` of the length of the path. The object keeps its direction.
  `back` is true for the reverse of a move along the path from `hi` to `lo`, which `offPath`
  follows. -/
  | along (path : String) (lo : Rat := 0) (hi : Rat := 1) (back : Bool := false)
  /-- The end of the reverse of a move along the named path from the fraction `lo` to the fraction
  `hi` of its length: the object is where it was before that move, at the start of the clip. When
  another move along a path came after that one, the object stays where it is. -/
  | offPath (path : String) (lo hi : Rat)
  /-- The scaling of an exit: at the progress `p`, by `1 + (k - 1) p` about `about`. The next
  entrance brings the object back in the size that it had. -/
  | shrink (k : Rat) (about : K × K)
  /-- `shrink` undone: at the progress `p`, a scaling by `k + (1 - k) p` about `about` of the object
  in the size that it had before. -/
  | grow (k : Rat) (about : K × K)
  /-- A change of the opacity to `to`. -/
  | fade (to : Rat)
  /-- An entrance: the opacity goes from 0 to the one that the object has. -/
  | fadeIn
  /-- An exit: the opacity goes to 0. -/
  | fadeOut
  /-- A change of the part of the outline that is drawn, to the fractions from `lo` to `hi` of
  its length. -/
  | trim (lo hi : Rat)
  /-- An entrance: the part of the outline that the object shows (all of it, when no act set a
  part) is drawn from its start to its end. -/
  | create
  /-- An exit: the outline is undone from its end to its start. -/
  | uncreate
  /-- An entrance in two halves: the outline is drawn from its start to its end with no fill, then
  the fill fades in. -/
  | borderThenFill
  /-- An exit: `borderThenFill` undone. The fill fades out, then the outline is undone. -/
  | fillThenBorder
  /-- An effect that draws attention to the object and leaves it as it is. -/
  | effect (e : Effect)
  /-- A change of shape into the element `to`. At the end the object is `to`, under its own
  name. The shapes between the two ends are an illustration, made as `how` says. -/
  | morph (to : Elem K) (how : Morphing := {})
  /-- A change into the object `by_` of the stage, which enters as this object exits. The shapes
  between the two are an illustration, made as `how` says; with `how.copy`, this object stays and
  a copy of it changes. -/
  | replace (by_ : String) (how : Morphing := {})
  /-- A change of color to a role of the theme, never to a fixed color. -/
  | paint (role : Role)
  /-- A change of layer, at the start of the clip. -/
  | setZ (layer : Layer)
  /-- A replacement by the element `e`, at the start of the clip. -/
  | become (e : Elem K)
  /-- An entrance at the start of the clip, with no transition. -/
  | appear
  /-- An exit at the start of the clip, with no transition. -/
  | vanish
  /-- An entrance of a formula: it is written. -/
  | write
  /-- An exit of a formula: `write` undone. -/
  | unwrite
  /-- A change of a formula into the formula `tex`. A part goes to an equal part of `tex`, or to
  the part that `keys` pairs it with, on an arc of `turn` of a full turn; the other parts fade. At
  the end the formula is as `tex` is written. -/
  | matchTo (tex : String) (keys : List (String × String) := []) (turn : Turn := 0)
  deriving DecidableEq, Repr

/-- True if the act is an entrance. An object whose first act is an entrance is not on the stage
before that act starts. -/
def Act.enters {K : Type} : Act K → Bool
  | .fadeIn | .create | .borderThenFill | .appear | .write => true
  | _ => false

/-- True if the act is an exit. What an exit takes from an object (its opacity, its drawn part, its
writing, its size) the next entrance gives back, whatever the kinds of the two are. -/
def Act.exits {K : Type} : Act K → Bool
  | .fadeOut | .uncreate | .fillThenBorder | .vanish | .unwrite => true
  | .replace _ how => !how.copy
  | _ => false

/-- The property of an object that an act changes. Two acts on one property of one object at one
time are a problem of the scene, except on the pose, where they compose, and for effects. -/
inductive Channel where
  /-- The transformation of the object. -/
  | pose
  /-- The place of the object on a path. -/
  | place
  /-- The opacity. -/
  | opacity
  /-- The drawn part of the outline. -/
  | trim
  /-- The shape. -/
  | shape
  /-- The color. -/
  | paint
  /-- The layer. -/
  | layer
  /-- Whether the object is on the stage. -/
  | presence
  /-- The effects on the object. Each is drawn on its own, so two at one time are no problem. -/
  | effect
  deriving DecidableEq, Repr, Inhabited

/-- The property that the act changes. -/
def Act.channel {K : Type} : Act K → Channel
  | .turn .. | .slide _ | .scale .. | .apply .. | .shrink .. | .grow .. => .pose
  | .along .. | .offPath .. => .place
  | .fade _ | .fadeIn | .fadeOut => .opacity
  | .trim .. | .create | .uncreate | .borderThenFill | .fillThenBorder | .write | .unwrite => .trim
  | .effect _ => .effect
  | .morph .. | .become _ | .matchTo .. => .shape
  | .replace .. => .opacity
  | .paint _ => .paint
  | .setZ _ => .layer
  | .appear | .vanish => .presence

/-- The name of the kind of an act, for the table of clips. -/
def Act.kind {K : Type} : Act K → String
  | .turn .. => "turn" | .slide _ => "slide" | .scale .. => "scale" | .apply .. => "linear map"
  | .along .. => "along a path" | .offPath .. => "off a path" | .shrink .. => "shrink"
  | .grow .. => "grow" | .fade _ => "fade" | .fadeIn => "fade in"
  | .fadeOut => "fade out" | .trim .. => "trim" | .create => "create" | .uncreate => "uncreate"
  | .borderThenFill => "border then fill" | .fillThenBorder => "fill then border"
  | .effect e => e.kind
  | .morph .. => "morph" | .replace .. => "replace" | .paint _ => "paint" | .setZ _ => "layer"
  | .become _ => "become" | .appear => "appear" | .vanish => "vanish" | .write => "write"
  | .unwrite => "unwrite" | .matchTo .. => "matching morph"

/-- Why a clip is an illustration: the picture between its start and its end is not an exact
value of the parameters of the clip. -/
inductive Why where
  /-- A rate with a spline piece: the progress is a rational approximation. -/
  | spline
  /-- A position by the length of a path or of an outline whose lengths the field does not hold:
  the end of the drawn part of a curve, a place on a curve. -/
  | length
  /-- The shapes between the two ends of a morph or a replacement. -/
  | between
  /-- The strokes of glyphs. -/
  | glyphs
  /-- A camera that follows an object whose center the field does not hold: the center of the view
  is a rational point near it. -/
  | follow
  /-- An effect that draws attention to an object: what it shows is a convention. -/
  | effect
  /-- A key-frame motion whose pictures between its key frames are its own illustration: its key
  frames are exact. -/
  | keyFrames
  /-- The seam of a loop with a crossfade: the writers fade the last picture out and then the
  first one in. -/
  | seam
  deriving DecidableEq, Repr, Inhabited

/-- The reasons that the act is an illustration between its start and its end, whatever its
object is. The table of a scene (`Scene.table`) adds `length` to the acts that draw a part of an
outline whose lengths the field does not hold, and takes it from a move along a path whose
lengths it holds. -/
def Act.whys {K : Type} : Act K → List Why
  | .morph .. | .replace .. => [.between]
  | .write | .unwrite | .matchTo .. => [.glyphs]
  | .effect _ => [.effect]
  | _ => []

/-! ### The camera -/

/-- The part of the world that a view shows: a box about `center` of the height `height` and the
width `aspect * height`. -/
structure Frame where
  /-- The center. -/
  center : Rat × Rat := (0, 0)
  /-- The height, in world units. -/
  height : Rat := 8
  /-- The width divided by the height. -/
  aspect : Rat := 16 / 9
  deriving DecidableEq, Repr, Inhabited

/-- The corners of the frame: the lower left and the upper right. -/
def Frame.box (f : Frame) : (Rat × Rat) × (Rat × Rat) :=
  let w := f.aspect * f.height
  ((f.center.1 - w / 2, f.center.2 - f.height / 2), (f.center.1 + w / 2, f.center.2 + f.height / 2))

/-- What a camera does in a clip. Strokes scale with the zoom. -/
inductive CameraAct where
  /-- A move to the frame about `center` of the height `height`: the center goes there linearly,
  and so does the zoom factor, `1 / height`. -/
  | to (center : Rat × Rat) (height : Rat)
  /-- A move along the world vector `v`. -/
  | pan (v : Rat × Rat)
  /-- A zoom by `k` about the center of the frame: at the progress `p`, the height is divided by
  `1 + (k - 1) p`. -/
  | zoom (k : Rat)
  /-- At every time of the clip, the center of the frame is the center of the object `obj` as it is
  drawn then; after the clip it stays where the clip ended. The height does not change, and the
  rate of the clip has no effect. -/
  | follow (obj : String)
  deriving DecidableEq, Repr, Inhabited

/-- An inset: a second view of the stage, drawn in a box of the page with its own camera. It is an
object of the scene with the name `name`: clips can bring it in, fade it, paint its borders and take
it away, and the clips of its camera change its view.

The geometry is magnified, and the marks are not: line widths, dots, tips, dashes and texts have the
lengths on the page that they have in the scene's own view at the start, however near the inset or
the scene's camera goes. So a strong inset separates what is too near to be told apart. `marks`
changes that (`Inset.magnifyMarks`). -/
structure Inset where
  /-- The name: a camera clip with this name moves the inset's camera. -/
  name : String
  /-- The part of the world that the inset shows at the start. Its aspect is that of the box on
  the page (`Inset.boxAspect`; the builder `inset` sets it). -/
  source : Frame
  /-- The lower left corner of the inset's box, as fractions of the page's width and height. -/
  lo : Rat × Rat
  /-- The upper right corner of the inset's box. -/
  hi : Rat × Rat
  /-- The style of the border of the box. -/
  border : StyleDelta := {}
  /-- The style of the border of the region that the inset shows, drawn in the main view; `none`
  draws none. -/
  region : Option StyleDelta := some {}
  /-- The lengths of the marks in the inset, as a factor of their lengths on the page in the scene's
  own view at the start. `none` magnifies them with the geometry. -/
  marks : Option Rat := some 1
  deriving DecidableEq, Repr, Inhabited

/-- The aspect of the box of the inset on a page of the aspect `page`. -/
def Inset.boxAspect (i : Inset) (page : Rat) : Rat :=
  (i.hi.1 - i.lo.1) * page / (i.hi.2 - i.lo.2)

/-! ### Trails -/

/-- The name of the trail of the object `n` when none is given: the id with `-` for each point,
then `-trail`. -/
def trailName (n : String) : String :=
  String.ofList (n.toList.map fun c => if c == '.' then '-' else c) ++ "-trail"

/-- A trail: the path that a point of an object has traced from the time `start` to the present
time. It is an object of the scene with the name `name`, drawn just under the element of the stage
that holds its object, so clips can fade or paint it.

A slide, a scaling and a linear map trace a straight segment, a turn traces an arc, and a move
along a path traces a part of that path: these parts are exact. Where the point moves in another
way (moves that run together, a dependent element, a function of time, a point whose place other
elements give) the trail is a line through
the places of the point at `samples` times a second, each place exact when the field holds it, and
the trail is declared an illustration (`trailWhy`). Each picture computes the places again, so the
work of a sampled trail grows with its length. -/
structure Trail (K : Type) where
  /-- The object. -/
  of : String
  /-- The name of the trail. -/
  name : String := trailName of
  /-- The point of the object, in its coordinates before its moves; `none` is its center. -/
  point : Option (K × K) := none
  /-- The time at which the trail starts, in seconds. -/
  start : Rat := 0
  /-- The time at which the trail ends; `none` is the end of the scene. -/
  stop : Option Rat := none
  /-- The seconds after which a part of the trail has faded; `none` keeps the whole trail. A trail
  that fades is drawn in `steps` parts of equal times, each of one opacity. -/
  fade : Option Rat := none
  /-- The parts of a trail that fades. -/
  steps : Nat := 12
  /-- The places in a second at which a move that is not of the kinds above is sampled. -/
  samples : Nat := 30
  /-- The style of the line. Its joins are round when the style names none, and its ends are round
  when neither the style names a cap nor the trail fades. -/
  style : StyleDelta := {}
  deriving DecidableEq, Repr

/-! ### Clips -/

/-- What a scene needs of a key-frame motion: its duration, the times of its key frames, its
drawing at each time, and the reasons that its drawing between its key frames is an
illustration. Like a custom clip, a motion is a function of time: the picture at `t` is
`draw t`, and with no reason (`between = []`) it is exact at every time. The key-frame motions of
`PILean.Plane` give this value with their key frames and steps as they are, and with the
reason `keyFrames` when their pictures between the key frames are drawn by an easing that is not
exact. Reasons can only take exactness away, so the key times of a motion claim nothing that its
drawing does not give. -/
structure Embedded (K : Type) where
  /-- The duration, in seconds. -/
  dur : Rat
  /-- The times of the key frames, in seconds from the start of the motion, in `[0, dur]`. -/
  keys : List Rat := []
  /-- The drawing at `t` seconds into the motion. -/
  draw : Rat → Elem K
  /-- The reasons that the drawing between two key frames is an illustration. -/
  between : List Why := []

/-- A clip: something that takes time in a scene. The start of a clip comes from the clips
around it, never from its rate. A negative duration counts as zero. -/
inductive Clip (K : Type) where
  /-- The object `target` does `a` for `dur` seconds under `rate`. -/
  | act (target : String) (a : Act K) (dur : Rat) (rate : Rate)
  /-- The tracked value `tracker` goes to `to`. -/
  | set (tracker : String) (to : Rat) (dur : Rat) (rate : Rate)
  /-- The camera of the view `view` (`""`: the scene's own) does `c`. -/
  | camera (view : String) (c : CameraAct) (dur : Rat) (rate : Rate)
  /-- Nothing changes for `dur` seconds. -/
  | wait (dur : Rat)
  /-- A pause point with a caption: a slide is the picture here. It takes no time. -/
  | pause (name : String) (caption : String)
  /-- The clips one after the other. -/
  | seq (cs : List (Clip K))
  /-- The clips together, from one start. -/
  | par (cs : List (Clip K))
  /-- The clips with lagged starts: each starts when the one before it has run for the fraction
  `ratio` of its duration. The ratio 1 is `seq`, and 0 is `par`. -/
  | lag (ratio : Rat) (cs : List (Clip K))
  /-- The clip `n` times, one after the other. -/
  | times (n : Nat) (c : Clip K)
  /-- A key-frame motion, as the object `name`: it enters on its first key and stays on its last
  key. -/
  | motion (name : String) (m : Embedded K)
  /-- The object `name` is `f t` at `t` seconds into the clip: a function of time, exact at every
  time as the value that `f` gives (the picture core says which parts of `f t` are floating). -/
  | custom (name : String) (dur : Rat) (f : Rat → Elem K)
  /-- A clip that a combinator could not make, for the reason `why`: it takes the time of `c`,
  changes nothing, and is a problem of the scene. -/
  | invalid (why : String) (c : Clip K)

/-- How a scene joins its end to its start when it repeats. -/
inductive Seam where
  /-- A jump from the end to the start. The scene must close (`Scene.Closes`). -/
  | cut
  /-- A fade out of the last picture and then a fade in of the first, each over half of `d`
  seconds, added to the cycle. `d` must be above 0. -/
  | crossfade (d : Rat)
  deriving DecidableEq, Repr, Inhabited

end Scene

open Picture in
/-- A scene: a stage of named elements, and a play of clips in order. -/
structure Scene (K : Type) where
  /-- The elements of the stage, drawn in order. A named element is an object. -/
  stage : List (Picture.Elem K) := []
  /-- The clips, one after the other. -/
  play : List (Scene.Clip K)
  /-- The tracked values, each with its value at the start. -/
  trackers : List (String × Rat) := []
  /-- The dependent elements: each is a function of the tracked values, drawn after the stage. An
  element of the stage that refers to an object by name follows it without one. -/
  derived : List ((String → Rat) → Picture.Elem K) := []
  /-- The insets, drawn in order over the main view. -/
  insets : List Scene.Inset := []
  /-- The names of the objects that are fixed to the page: they are drawn as in the view of the
  start, over everything else, while the camera moves and zooms. Their coordinates are those of the
  world in that view. An inset does not show them. -/
  pinned : List String := []
  /-- The trails of points of objects. -/
  trails : List (Scene.Trail K) := []
  /-- The frame of the camera at the start: 16 by 9, eight units high, about the origin. -/
  frame : Scene.Frame := {}
  /-- How the scene loops: `none` plays it once. A cut needs `Scene.Closes`. A crossfade adds its
  time to the cycle. -/
  loop : Option Scene.Seam := none
  /-- The frames per second of the baked outputs. -/
  fps : Nat := 30
  /-- The time of the still shown under reduced motion. `none` is the end of the scene. -/
  poster : Option Rat := none
  /-- The named styles of the pictures. -/
  styles : List (String × StyleDelta) := []
  /-- The node shapes of the pictures. -/
  shapes : List (String × ShapeDef) := []
  /-- The small pictures of the pictures, for patterns and markings. -/
  pics : List (String × PicDef) := []
  /-- The width of the page in points. -/
  width : Rat := 960
  /-- The title (the accessible name). -/
  title : String := ""
  /-- A description of what is shown. -/
  description : String := ""

end PILean
