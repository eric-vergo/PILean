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
* `Scene.Frame`, `Scene.CameraAct`, `Scene.Inset`: the camera.
* `Scene.Embedded`: what a scene needs of a key-frame motion (the slot that the motions of
  `PILean.Anim` and `PILean.Plane` fill).
* `Scene.Clip`, `Scene.Seam`, `PILean.Scene`.
-/

namespace PILean

namespace Scene

open Picture

/-! ### Acts -/

/-- What an object does in a clip. An act is data with no function inside, so a writer can
compile it and a theorem can state it. At the progress `p` of its clip, an act is done to the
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
  at the fraction `lo + (hi - lo) p` of the length of the path. The object keeps its direction. -/
  | along (path : String) (lo : Rat := 0) (hi : Rat := 1)
  /-- A change of the opacity to `to`. -/
  | fade (to : Rat)
  /-- An entrance: the opacity goes from 0 to 1. -/
  | fadeIn
  /-- An exit: the opacity goes to 0. -/
  | fadeOut
  /-- A change of the part of the outline that is drawn, to the fractions from `lo` to `hi` of
  its length. -/
  | trim (lo hi : Rat)
  /-- An entrance: the outline is drawn from its start to its end. -/
  | create
  /-- An exit: the outline is undone from its end to its start. -/
  | uncreate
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
  | .fadeIn | .create | .appear | .write => true
  | _ => false

/-- The property of an object that an act changes. Two acts on one property of one object at one
time are a problem of the scene, except on the pose, where they compose. -/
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
  deriving DecidableEq, Repr, Inhabited

/-- The property that the act changes. -/
def Act.channel {K : Type} : Act K → Channel
  | .turn .. | .slide _ | .scale .. | .apply .. => .pose
  | .along .. => .place
  | .fade _ | .fadeIn | .fadeOut => .opacity
  | .trim .. | .create | .uncreate | .write | .unwrite => .trim
  | .morph .. | .become _ | .matchTo .. => .shape
  | .replace .. => .opacity
  | .paint _ => .paint
  | .setZ _ => .layer
  | .appear | .vanish => .presence

/-- The name of the kind of an act, for the table of clips. -/
def Act.kind {K : Type} : Act K → String
  | .turn .. => "turn" | .slide _ => "slide" | .scale .. => "scale" | .apply .. => "linear map"
  | .along .. => "along a path" | .fade _ => "fade" | .fadeIn => "fade in"
  | .fadeOut => "fade out" | .trim .. => "trim" | .create => "create" | .uncreate => "uncreate"
  | .morph .. => "morph" | .replace .. => "replace" | .paint _ => "paint" | .setZ _ => "layer"
  | .become _ => "become" | .appear => "appear" | .vanish => "vanish" | .write => "write"
  | .unwrite => "unwrite" | .matchTo .. => "matching morph"

/-- Why a clip is an illustration: the picture between its start and its end is not a value that
a theorem about the scene can state from the parameters of the clip. -/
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
  /-- A camera that follows an object. -/
  | follow
  /-- A key-frame motion whose pictures between its key frames are its own illustration: its key
  frames are exact. -/
  | keyFrames
  /-- The seam of a loop with a crossfade: the writers blend the last and the first picture. -/
  | seam
  deriving DecidableEq, Repr, Inhabited

/-- The reasons that the act is an illustration between its start and its end, whatever its
object is. The table of a scene (`Scene.table`) adds `length` to the acts that draw a part of an
outline whose lengths the field does not hold, and takes it from a move along a path whose
lengths it holds. -/
def Act.whys {K : Type} : Act K → List Why
  | .morph .. | .replace .. => [.between]
  | .write | .unwrite | .matchTo .. => [.glyphs]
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
  /-- For the time of the clip, the center of the frame is the center of the object `obj`. -/
  | follow (obj : String)
  deriving DecidableEq, Repr, Inhabited

/-- An inset: a second view of the stage, drawn in a box of the page with its own camera. -/
structure Inset where
  /-- The name: a camera clip with this name moves the inset's camera. -/
  name : String
  /-- The part of the world that the inset shows at the start. -/
  source : Frame
  /-- The lower left corner of the inset's box, as fractions of the page's width and height. -/
  lo : Rat × Rat
  /-- The upper right corner of the inset's box. -/
  hi : Rat × Rat
  deriving DecidableEq, Repr, Inhabited

/-! ### Clips -/

/-- What a scene needs of a key-frame motion: its duration, the times of its key frames, its
drawing at each time, and the reasons that its drawing between its key frames is an
illustration. Like a custom clip, a motion is a function of time: the picture at `t` is
`draw t`, and with no reason (`between = []`) it is exact at every time. The key-frame motions of
`PILean.Plane` give this value with their key frames, steps and proofs as they are, and with the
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
  /-- A fade out and a fade in over `d` seconds, added to the cycle. -/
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
  /-- The insets. -/
  insets : List Scene.Inset := []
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
