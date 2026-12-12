/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Sketch
import PILean.Plane.MotionPanels
import PILean.Anim.TimelineProofs

/-!
# The scene model: the design's signatures

This module holds the declarations of the design in `docs/design/scenes.md`, so that the design
is checked by Lean. It is not the scene model: the library root does not import it, and no
animation is written through it. Its types are written in full. Its functions are the simplest
total definitions of their types. The durations, the start of every clip, the pause points and
the embedding of a key-frame timeline are the real definitions, because they depend only on the
structure of a clip. `Scene.at` is defined for the acts whose picture needs arithmetic only
(turns, slides, scalings, linear maps, fades, trims, paints, layers, replacements, tracked values
and dependent elements). The pictures inside a morph, the drawing of a key-frame motion, motion
along a path, a camera that follows an object, the insets and the writers of files are `opaque`
or left unchanged here: they belong to the packages that follow.

A scene has a stage and a play.

* The **stage** is a list of elements of a picture (`PILean.Picture.Elem`). An object of the scene
  is a named element. An act names its object by the element's id, a `Lean.Name`.
* The **play** is a list of clips, played in order. A clip is an act on an object for a time
  under a rate, a change of a tracked value, a move of the camera, a wait, a pause point, a
  key-frame motion, or clips in sequence, together, or with lagged starts.
* The **denotation** is `Scene.at`: the picture at each rational time. Every output is derived
  from it.

Times are rational numbers of seconds. A turn is a rational fraction of a full turn.

## Main definitions

* `Rate.Piece`, `Rate.Knot`, `Rate`, `Rate.eval`: rates, with the named rates `Rate.smooth` (the
  default), `Rate.linear`, `Rate.easeIn`, `Rate.easeOut`, `Rate.thereAndBack`, `Rate.overshoot`,
  `Rate.wiggle` and `Rate.css`.
* `Role`, `Act`, `Frame`, `CameraAct`, `Inset`, `Clip`: what a scene does.
* `Clip.dur`, `Clip.cues`, `Clip.spansSeq`, `Clip.lagStarts`: durations and start times.
* `PILean.Scene`, `Scene.dur`, `Scene.cues`, `Scene.pauses`, `Scene.stateAt`, `Scene.at`,
  `Scene.poseAt`, `Scene.valueAt`, `Scene.slides`, `Scene.frameTimes`, `Scene.problems`,
  `Scene.inexact`, `Scene.Closes`.
* The clips by name (`create`, `fadeIn`, `turn`, `turnAbout`, `slide`, `scale`, `morph`,
  `paint`, `write`, `matchTo`, `set`, `wait`, `pause`, `seq`, `together`, `lagged`, `motion`, …)
  and the modifiers
  `Clip.during`, `Clip.rate`, `Clip.stretch`, `Clip.repeated`.
* `Anim.Timeline.embed`: a key-frame timeline with a rest before it and a rest after it.

## Main results

* `Clip.dur_nonneg`: no clip lasts less than zero.
* `Clip.spansSeq_tile`, `Scene.steps_tile`: the clips of a sequence tile its time.
* `Clip.lagStarts_uniform`: child `i` of a lagged group of clips of one duration `d` starts
  `i * (r * d)` after the group.
* `Clip.cuesLag_one`, `Clip.cuesLag_zero`, `Clip.lagDur_one`, `Clip.lagDur_zero`: a lagged group
  of the ratio 1 is the sequence, and of the ratio 0 the clips together.
* `Anim.Timeline.embed_zero`, `Anim.Timeline.embed_tiles`, `Anim.Timeline.embed_dur_nonneg`: the
  embedding with no rests is the timeline, and an embedded timeline tiles its cycle.
-/

namespace PILean

namespace Scene

open Lean (Name)
open Picture

/-! ### Rates -/

namespace Rate

/-- One piece of a rate: how progress through a part of a clip is eased, as a curve from
`(0, 0)` to `(1, 1)`. -/
inductive Piece where
  /-- The cubic polynomial with the Bernstein coefficients `0`, `y₁`, `y₂`, `1`. Its value at a
  rational progress is a rational number. On the web it is the timing function
  `cubic-bezier(1/3, y₁, 2/3, y₂)`. -/
  | cubic (y₁ y₂ : Rat)
  /-- The cubic Bézier timing function of CSS with the control points `(x₁, y₁)` and
  `(x₂, y₂)`. Its value at a rational progress is in general not rational: `Piece.eval` gives an
  approximation, and a clip under it is an illustration. -/
  | spline (x₁ y₁ x₂ y₂ : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- The cubic polynomial with the Bernstein coefficients `0`, `a`, `b`, `1`, at `s`. -/
def bernstein (a b s : Rat) : Rat :=
  3 * (1 - s) * (1 - s) * s * a + 3 * (1 - s) * s * s * b + s * s * s

/-- `x` brought into `[0, 1]`. -/
def clamp01 (x : Rat) : Rat := max 0 (min x 1)

/-- The parameter at which `bernstein x₁ x₂` is `u`, by `n` halvings of the interval from `lo` to
`hi`. -/
def bisect (x₁ x₂ u : Rat) : Nat → Rat → Rat → Rat
  | 0, lo, hi => (lo + hi) / 2
  | n + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if bernstein x₁ x₂ mid < u then bisect x₁ x₂ u n mid hi else bisect x₁ x₂ u n lo mid

/-- The number of halvings for a spline piece: the parameter is within `2⁻²⁴` of the true one. -/
def splineHalvings : Nat := 24

/-- The eased progress at the progress `u` of the piece, for `u` in `[0, 1]`. It is exact for a
cubic piece. -/
def Piece.eval : Piece → Rat → Rat
  | .cubic y₁ y₂, u => bernstein y₁ y₂ u
  | .spline x₁ y₁ x₂ y₂, u =>
    bernstein y₁ y₂ (bisect (clamp01 x₁) (clamp01 x₂) u splineHalvings 0 1)

/-- True if the piece is a polynomial. -/
def Piece.exact : Piece → Bool
  | .cubic .. => true
  | .spline .. => false

/-- The cubic piece of smoothstep, `3 x² - 2 x³`. -/
def Piece.smooth : Piece := .cubic 0 1

/-- The linear piece. -/
def Piece.linear : Piece := .cubic (1 / 3) (2 / 3)

/-- A knot of a rate: at the fraction `time` of the clip's time, the progress is `value`. The
piece eases the way from the knot before it. -/
structure Knot where
  /-- The fraction of the clip's time, in `(0, 1]`. -/
  time : Rat
  /-- The progress there. It can be more than 1 (an overshoot) or less than 0. -/
  value : Rat
  /-- The easing from the knot before. -/
  piece : Piece := .smooth
  deriving DecidableEq, Repr, Inhabited

end Rate

/-- A rate: the progress of an act as a function of the fraction of its clip's time that has
passed. It starts at progress 0 and goes through its knots. The start and the end of a clip never
depend on its rate. The progress at the last knot is where the act ends: 1 for an ordinary rate,
0 for a rate that returns (`Rate.thereAndBack`). -/
structure Rate where
  /-- The knots, at strictly increasing times, the last at time 1. -/
  knots : List Rate.Knot
  deriving DecidableEq, Repr, Inhabited

namespace Rate

/-- The progress at `x`, from the knot at the time `t₀` with the value `v₀` through the knots
`ks`. -/
def evalFrom (t₀ v₀ : Rat) : List Knot → Rat → Rat
  | [], _ => v₀
  | k :: ks, x =>
    if x < k.time then
      if k.time ≤ t₀ then k.value
      else v₀ + (k.value - v₀) * k.piece.eval ((x - t₀) / (k.time - t₀))
    else evalFrom k.time k.value ks x

/-- The progress at the fraction `x` of the clip's time: 0 up to `x = 0`, and the value of the
last knot from its time on. -/
def eval (r : Rate) (x : Rat) : Rat := if x ≤ 0 then 0 else evalFrom 0 0 r.knots x

/-- The progress at the end of the clip. -/
def final (r : Rate) : Rat := r.eval 1

/-- True if every piece is a polynomial: the progress at every rational time is exact. -/
def exact (r : Rate) : Bool := r.knots.all (·.piece.exact)

/-- True if the times of `ks` increase strictly from `t₀` and the last is 1. -/
def wellFormedFrom (t₀ : Rat) : List Knot → Bool
  | [] => t₀ == 1
  | k :: ks => t₀ < k.time && wellFormedFrom k.time ks

/-- True if the rate has a knot, the times of its knots increase strictly from 0, and the last
is 1. -/
def wellFormed (r : Rate) : Bool := !r.knots.isEmpty && wellFormedFrom 0 r.knots

/-- Smoothstep, `3 x² - 2 x³`: the default rate. It is exact. -/
def smooth : Rate := ⟨[{ time := 1, value := 1 }]⟩

/-- Constant speed. -/
def linear : Rate := ⟨[{ time := 1, value := 1, piece := .linear }]⟩

/-- A slow start: `x²`. -/
def easeIn : Rate := ⟨[{ time := 1, value := 1, piece := .cubic 0 (1 / 3) }]⟩

/-- A slow end: `1 - (1 - x)²`. -/
def easeOut : Rate := ⟨[{ time := 1, value := 1, piece := .cubic (2 / 3) 1 }]⟩

/-- There and back: the act is done at half of the time, and undone at the end. -/
def thereAndBack : Rate := ⟨[{ time := 1 / 2, value := 1 }, { time := 1, value := 0 }]⟩

/-- Past the end by `by_` at `7 / 10` of the time, then back to the end. -/
def overshoot (by_ : Rat := 1 / 10) : Rate :=
  ⟨[{ time := 7 / 10, value := 1 + by_, piece := .cubic (2 / 3) 1 }, { time := 1, value := 1 }]⟩

/-- To one side, to the other side, and back to the start. -/
def wiggle : Rate :=
  ⟨[{ time := 1 / 4, value := 1 }, { time := 3 / 4, value := -1 }, { time := 1, value := 0 }]⟩

/-- The timing function `cubic-bezier(x₁, y₁, x₂, y₂)` of CSS. It is not exact. -/
def css (x₁ y₁ x₂ y₂ : Rat) : Rate := ⟨[{ time := 1, value := 1, piece := .spline x₁ y₁ x₂ y₂ }]⟩

/-- The `ease-in-out` of CSS, the easing of `Anim.Easing.standard`. -/
def standard : Rate := css (42 / 100) 0 (58 / 100) 1

/-- The progress is 0 at the start of a clip, under every rate. -/
@[simp] theorem eval_zero (r : Rate) : r.eval 0 = 0 := by simp [eval]

end Rate

/-! ### Acts -/

/-- A color that a paint act can go to: a role of the theme, never a fixed color. One file then
shows the change in the light theme and in the dark theme. -/
inductive Role where
  /-- The ink of lines and text. -/
  | ink
  /-- The faint ink. -/
  | faint
  /-- The page. -/
  | page
  /-- The theme's highlight. -/
  | highlight
  /-- Accent `k` of the theme. -/
  | accent (k : Nat)
  /-- Series color `k` of the theme. -/
  | series (k : Nat)
  /-- A role that the theme names. -/
  | named (n : Name)
  deriving DecidableEq, Repr, Inhabited

/-- The role as an ink of the picture core. -/
def Role.toInk : Role → Ink
  | .ink => .ink
  | .faint => .faint
  | .page => .page
  | .highlight => .role `highlight
  | .accent k => .accent k
  | .series k => .series k
  | .named n => .role n

/-- What an object does in a clip. An act is data with no function inside, so the web writer can
compile it, and a theorem can state it. At the progress `p` of its clip, an act is done to the
fraction `p`. -/
inductive Act (K : Type) where
  /-- A turn by `by_` of a full turn about `about`, counterclockwise. `none` is the center of the
  object's box. -/
  | turn (by_ : Turn) (about : Option (K × K) := none)
  /-- A slide along the world vector `v`. -/
  | slide (v : K × K)
  /-- A scaling by `k` about `about` (`none`: the center of the object's box): at the progress
  `p`, by `1 + (k - 1) p`. -/
  | scale (k : Rat) (about : Option (K × K) := none)
  /-- The linear map with the matrix `(a c; b d)`: at the progress `p`, the map
  `(1 - p) I + p M`. -/
  | apply (a b c d : K)
  /-- A move along the named path of the stage, from its start to its end by its length. The
  object keeps its direction when `upright`, and turns with the path if not. -/
  | along (path : Name) (upright : Bool := true)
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
  name. -/
  | morph (to : Elem K)
  /-- A change of shape into the object `by_` of the stage, which enters at the end as this
  object exits. -/
  | replace (by_ : Name)
  /-- A change of color to a role of the theme. -/
  | paint (role : Role)
  /-- A change of layer, at the start of the clip. -/
  | setZ (layer : Layer)
  /-- A replacement by the element `e`, at the start of the clip. -/
  | become (e : Elem K)
  /-- An entrance at the start of the clip, with no transition. -/
  | appear
  /-- An exit at the start of the clip, with no transition. -/
  | vanish
  /-- An entrance of a formula: its glyphs are drawn one after the other, then filled. -/
  | write
  /-- An exit of a formula: `write` undone. -/
  | unwrite
  /-- A change of a formula into the formula `tex`. A part goes to the part with the same source
  text, or to the part that `keys` pairs it with; a part with no partner fades. -/
  | matchTo (tex : String) (keys : List (String × String) := [])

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
  | .turn .. | .slide _ | .scale .. | .apply .. | .along .. => .pose
  | .fade _ | .fadeIn | .fadeOut => .opacity
  | .trim .. | .create | .uncreate | .write | .unwrite => .trim
  | .morph _ | .replace _ | .become _ | .matchTo .. => .shape
  | .paint _ => .paint
  | .setZ _ => .layer
  | .appear | .vanish => .presence

/-- Why a part of a scene is an illustration: its picture between two stated times is not an
exact value that a theorem can state. -/
inductive Why where
  /-- A rate with a spline piece. -/
  | spline
  /-- A turn or a scaling about the center of the object's box, which the renderer measures. -/
  | center
  /-- A position by the length of a curve. -/
  | length
  /-- The shapes between the two ends of a morph. -/
  | between
  /-- The strokes of glyphs. -/
  | glyphs
  /-- A camera that follows an object. -/
  | follow
  /-- A clip given by a function of time. -/
  | sampled
  /-- A key-frame motion: its key frames are exact, and its in-betweens are the browser's. -/
  | keyFrames
  deriving DecidableEq, Repr, Inhabited

/-- The reasons that the act is an illustration between its start and its end. -/
def Act.whys {K : Type} : Act K → List Why
  | .turn _ none | .scale _ none => [.center]
  | .along .. => [.length]
  | .morph _ | .replace _ => [.between]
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
  | follow (obj : Name)
  deriving DecidableEq, Repr, Inhabited

/-- The frame after the camera act at the progress `p`. A camera that follows an object is
package A7's: here the frame is unchanged. -/
def CameraAct.apply (a : CameraAct) (p : Rat) (f : Frame) : Frame :=
  match a with
  | .to c h =>
    let zoom := (1 - p) / f.height + p / h
    { f with center := (f.center.1 + p * (c.1 - f.center.1), f.center.2 + p * (c.2 - f.center.2))
             height := if zoom = 0 then f.height else 1 / zoom }
  | .pan v => { f with center := (f.center.1 + p * v.1, f.center.2 + p * v.2) }
  | .zoom k => if 1 + (k - 1) * p = 0 then f else { f with height := f.height / (1 + (k - 1) * p) }
  | .follow _ => f

/-- An inset: a second view of the stage, drawn in a box of the page with its own camera. -/
structure Inset where
  /-- The name: a camera clip with this name moves the inset's camera. -/
  name : Name
  /-- The part of the world that the inset shows at the start. -/
  source : Frame
  /-- The lower left corner of the inset's box, as fractions of the page's width and height. -/
  lo : Rat × Rat
  /-- The upper right corner of the inset's box. -/
  hi : Rat × Rat
  deriving DecidableEq, Repr, Inhabited

/-! ### Clips -/

/-- A clip: something that takes time in a scene. The start of a clip comes from the clips
around it, never from its rate. A negative duration counts as zero. -/
inductive Clip (K : Type) where
  /-- The object `target` does `a` for `dur` seconds under `rate`. -/
  | act (target : Name) (a : Act K) (dur : Rat) (rate : Rate)
  /-- The tracked value `tracker` goes to `to`. -/
  | set (tracker : Name) (to : Rat) (dur : Rat) (rate : Rate)
  /-- The camera of the view `view` (`Name.anonymous`: the scene's own) does `c`. -/
  | camera (view : Name) (c : CameraAct) (dur : Rat) (rate : Rate)
  /-- Nothing changes for `dur` seconds. -/
  | wait (dur : Rat)
  /-- A pause point with a caption: a slide is the picture here. It takes no time. -/
  | pause (name : Name) (caption : String)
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
  | motion (name : Name) (m : Plane.MotionPanels)
  /-- The object `name` is `f t` at `t` seconds into the clip. It is always sampled. -/
  | custom (name : Name) (dur : Rat) (f : Rat → Elem K)

/-- The seconds that the key-frame motion takes in a scene: the cycle of its timeline with the
seam cut. A seam belongs to the scene (`Scene.loop`), not to a motion inside it. -/
def motionDur (m : Plane.MotionPanels) : Rat :=
  (Anim.Timeline.build m.animSteps { m.restPacing with seam := .cut }).cycle

section Timing

variable {K : Type}

mutual

/-- The duration of the clip in seconds. -/
def Clip.dur : Clip K → Rat
  | .act _ _ d _ | .set _ _ d _ | .camera _ _ d _ | .wait d | .custom _ d _ => max d 0
  | .pause .. => 0
  | .seq cs => Clip.sumDur cs
  | .par cs => Clip.maxDur cs
  | .lag r cs => Clip.lagDur (max r 0) cs
  | .times n c => n * c.dur
  | .motion _ m => max (motionDur m) 0

/-- The duration of the clips one after the other. -/
def Clip.sumDur : List (Clip K) → Rat
  | [] => 0
  | c :: cs => c.dur + Clip.sumDur cs

/-- The duration of the clips together. -/
def Clip.maxDur : List (Clip K) → Rat
  | [] => 0
  | c :: cs => max c.dur (Clip.maxDur cs)

/-- The duration of the clips with lagged starts of the ratio `r`. -/
def Clip.lagDur (r : Rat) : List (Clip K) → Rat
  | [] => 0
  | c :: cs => max c.dur (r * c.dur + Clip.lagDur r cs)

end

mutual

/-- No clip lasts less than zero. -/
theorem Clip.dur_nonneg : ∀ c : Clip K, 0 ≤ c.dur
  | .act .. | .set .. | .camera .. | .wait _ | .custom .. | .motion .. => by
    simp only [Clip.dur]; grind
  | .pause .. => by simp [Clip.dur]
  | .seq cs => by simpa only [Clip.dur] using Clip.sumDur_nonneg cs
  | .par cs => by simpa only [Clip.dur] using Clip.maxDur_nonneg cs
  | .lag r cs => by simpa only [Clip.dur] using Clip.lagDur_nonneg _ cs
  | .times n c => by
    simp only [Clip.dur]
    exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Clip.dur_nonneg c)

/-- Clips one after the other do not last less than zero. -/
theorem Clip.sumDur_nonneg : ∀ cs : List (Clip K), 0 ≤ Clip.sumDur cs
  | [] => by simp [Clip.sumDur]
  | c :: cs => by
    have := Clip.dur_nonneg c
    have := Clip.sumDur_nonneg cs
    simp only [Clip.sumDur]; grind

/-- Clips together do not last less than zero. -/
theorem Clip.maxDur_nonneg : ∀ cs : List (Clip K), 0 ≤ Clip.maxDur cs
  | [] => by simp [Clip.maxDur]
  | c :: cs => by
    have := Clip.dur_nonneg c
    simp only [Clip.maxDur]; grind

/-- Clips with lagged starts do not last less than zero. -/
theorem Clip.lagDur_nonneg (r : Rat) : ∀ cs : List (Clip K), 0 ≤ Clip.lagDur r cs
  | [] => by simp [Clip.lagDur]
  | c :: cs => by
    have := Clip.dur_nonneg c
    simp only [Clip.lagDur]; grind

end

/-- A leaf clip with its start: an act, a change of a tracked value, a camera move, a pause
point, a motion or a custom clip, at `start` seconds from the start of the scene. -/
structure Cue (K : Type) where
  /-- The start, in seconds. -/
  start : Rat
  /-- The clip, which is not a group of clips. -/
  clip : Clip K

/-- The end of the cue, in seconds. -/
def Cue.stop (c : Cue K) : Rat := c.start + c.clip.dur

mutual

/-- The cues of the clip when it starts at `s`: its leaf clips with their starts, in the order of
the clip. A wait has no cue. -/
def Clip.cues (s : Rat) : Clip K → List (Cue K)
  | .seq cs => Clip.cuesSeq s cs
  | .par cs => Clip.cuesPar s cs
  | .lag r cs => Clip.cuesLag (max r 0) s cs
  | .times n c =>
    (List.range n).flatMap fun i =>
      (c.cues 0).map fun q => { q with start := q.start + (s + i * c.dur) }
  | .wait _ => []
  | c => [⟨s, c⟩]

/-- The cues of the clips one after the other from `s`. -/
def Clip.cuesSeq (s : Rat) : List (Clip K) → List (Cue K)
  | [] => []
  | c :: cs => c.cues s ++ Clip.cuesSeq (s + c.dur) cs

/-- The cues of the clips together from `s`. -/
def Clip.cuesPar (s : Rat) : List (Clip K) → List (Cue K)
  | [] => []
  | c :: cs => c.cues s ++ Clip.cuesPar s cs

/-- The cues of the clips with lagged starts of the ratio `r` from `s`. -/
def Clip.cuesLag (r s : Rat) : List (Clip K) → List (Cue K)
  | [] => []
  | c :: cs => c.cues s ++ Clip.cuesLag r (s + r * c.dur) cs

end

/-- The start and the end of each clip of a sequence that starts at `s`. -/
def Clip.spansSeq (s : Rat) : List (Clip K) → List (Rat × Rat)
  | [] => []
  | c :: cs => (s, s + c.dur) :: Clip.spansSeq (s + c.dur) cs

/-- The start of each clip of a lagged group of the ratio `r` that starts at `s`. -/
def Clip.lagStarts (r s : Rat) : List (Clip K) → List Rat
  | [] => []
  | c :: cs => s :: Clip.lagStarts r (s + r * c.dur) cs

/-- The property that the spans `l` tile the time from `a` to `b`: the first starts at `a`, each
starts where the one before it ends, none ends before it starts, and the last ends at `b`. -/
def Tile : Rat → List (Rat × Rat) → Rat → Prop
  | a, [], b => a = b
  | a, x :: rest, b => x.1 = a ∧ x.1 ≤ x.2 ∧ Tile x.2 rest b

/-- The clips of a sequence tile its time: each starts where the one before it ends, and the last
ends at the end of the sequence. -/
theorem Clip.spansSeq_tile (s : Rat) (cs : List (Clip K)) :
    Tile s (Clip.spansSeq s cs) (s + (Clip.seq cs).dur) := by
  induction cs generalizing s with
  | nil => simp [Clip.spansSeq, Tile, Clip.dur, Clip.sumDur, Rat.add_zero]
  | cons c cs ih =>
    have h := ih (s + c.dur)
    have hc := Clip.dur_nonneg c
    simp only [Clip.dur] at h
    simp only [Clip.spansSeq, Tile, Clip.dur, Clip.sumDur]
    refine ⟨trivial, by grind, ?_⟩
    rwa [Rat.add_assoc] at h

/-- In a lagged group of the ratio `r` that starts at `s`, whose clips all last `d` seconds,
clip `i` starts at `s + i * (r * d)`. -/
theorem Clip.lagStarts_uniform (r s d : Rat) (cs : List (Clip K)) (h : ∀ c ∈ cs, c.dur = d)
    (i : Nat) (hi : i < cs.length) :
    (Clip.lagStarts r s cs)[i]? = some (s + i * (r * d)) := by
  induction cs generalizing s i with
  | nil => simp at hi
  | cons c cs ih =>
    have hc : c.dur = d := h c (by simp)
    cases i with
    | zero => simp [Clip.lagStarts, Rat.zero_mul, Rat.add_zero]
    | succ i =>
      have := ih (s + r * d) (fun x hx => h x (by simp [hx])) i (by simpa using hi)
      simp only [Clip.lagStarts, List.getElem?_cons_succ, hc, this, Option.some.injEq]
      grind

/-- A lagged group of the ratio 1 has the cues of the sequence. -/
theorem Clip.cuesLag_one (s : Rat) (cs : List (Clip K)) :
    Clip.cuesLag 1 s cs = Clip.cuesSeq s cs := by
  induction cs generalizing s with
  | nil => simp [Clip.cuesLag, Clip.cuesSeq]
  | cons c cs ih => simp [Clip.cuesLag, Clip.cuesSeq, ih, Rat.one_mul]

/-- A lagged group of the ratio 0 has the cues of the clips together. -/
theorem Clip.cuesLag_zero (s : Rat) (cs : List (Clip K)) :
    Clip.cuesLag 0 s cs = Clip.cuesPar s cs := by
  induction cs generalizing s with
  | nil => simp [Clip.cuesLag, Clip.cuesPar]
  | cons c cs ih => simp [Clip.cuesLag, Clip.cuesPar, ih, Rat.zero_mul, Rat.add_zero]

/-- A lagged group of the ratio 1 lasts as long as the sequence. -/
theorem Clip.lagDur_one (cs : List (Clip K)) : Clip.lagDur 1 cs = Clip.sumDur cs := by
  induction cs with
  | nil => simp [Clip.lagDur, Clip.sumDur]
  | cons c cs ih =>
    have := Clip.sumDur_nonneg cs
    simp only [Clip.lagDur, Clip.sumDur, ih]; grind

/-- A lagged group of the ratio 0 lasts as long as the clips together. -/
theorem Clip.lagDur_zero (cs : List (Clip K)) : Clip.lagDur 0 cs = Clip.maxDur cs := by
  induction cs with
  | nil => simp [Clip.lagDur, Clip.maxDur]
  | cons c cs ih => simp only [Clip.lagDur, Clip.maxDur, ih]; grind

mutual

/-- The clip with `f` applied to each of its leaf clips. -/
def Clip.mapLeaves (f : Clip K → Clip K) : Clip K → Clip K
  | .seq cs => .seq (Clip.mapLeavesList f cs)
  | .par cs => .par (Clip.mapLeavesList f cs)
  | .lag r cs => .lag r (Clip.mapLeavesList f cs)
  | .times n c => .times n (c.mapLeaves f)
  | c => f c

/-- The clips with `f` applied to each of their leaf clips. -/
def Clip.mapLeavesList (f : Clip K → Clip K) : List (Clip K) → List (Clip K)
  | [] => []
  | c :: cs => c.mapLeaves f :: Clip.mapLeavesList f cs

end

/-- The leaf clip with the duration `d` (a pause point and a motion are unchanged). -/
def Clip.withDur (d : Rat) : Clip K → Clip K
  | .act n a _ r => .act n a d r
  | .set x v _ r => .set x v d r
  | .camera v a _ r => .camera v a d r
  | .wait _ => .wait d
  | .custom n _ f => .custom n d f
  | c => c

/-- The clip with every duration multiplied by `k`. -/
def Clip.stretch (c : Clip K) (k : Rat) : Clip K :=
  c.mapLeaves fun l => l.withDur (k * l.dur)

/-- The clip in `d` seconds: a leaf clip takes `d` seconds, and a group of clips is stretched to
`d` seconds. -/
def Clip.during (c : Clip K) (d : Rat) : Clip K :=
  match c with
  | .seq _ | .par _ | .lag .. | .times .. => if c.dur = 0 then c else c.stretch (d / c.dur)
  | c => c.withDur d

/-- The clip with the rate `r` for each of its acts, tracked values and camera moves. -/
def Clip.rate (c : Clip K) (r : Rate) : Clip K :=
  c.mapLeaves fun
    | .act n a d _ => .act n a d r
    | .set x v d _ => .set x v d r
    | .camera v a d _ => .camera v a d r
    | l => l

/-- The clip `n` times, one after the other. -/
def Clip.repeated (c : Clip K) (n : Nat) : Clip K := .times n c

/-- `a ++ b` is `a`, then `b`. -/
instance : Append (Clip K) := ⟨fun a b => .seq [a, b]⟩

/-- `a ∥ b` is `a` and `b` together. -/
scoped infixl:60 " ∥ " => fun a b => Clip.par [a, b]

end Timing

/-! ### Clips by name -/

section Names

variable {K : Type}

/-- The duration of a clip that names none, in seconds. -/
def clipDur : Rat := 1

/-- The duration of a fade that names none, in seconds. -/
def fadeDur : Rat := 1 / 2

/-- The object's outline is drawn (an entrance). Manim: `Create`. -/
def create (n : Name) : Clip K := .act n .create clipDur .smooth

/-- The object's outline is undone (an exit). Manim: `Uncreate`. -/
def uncreate (n : Name) : Clip K := .act n .uncreate clipDur .smooth

/-- The object fades in (an entrance). Manim: `FadeIn`. -/
def fadeIn (n : Name) : Clip K := .act n .fadeIn fadeDur .smooth

/-- The object fades out (an exit). Manim: `FadeOut`. -/
def fadeOut (n : Name) : Clip K := .act n .fadeOut fadeDur .smooth

/-- The object's opacity goes to `to`. -/
def fade (n : Name) (to : Rat) : Clip K := .act n (.fade to) fadeDur .smooth

/-- The object enters with no transition. Manim: `Scene.add`. -/
def appear (n : Name) : Clip K := .act n .appear 0 .smooth

/-- The object exits with no transition. Manim: `Scene.remove`. -/
def vanish (n : Name) : Clip K := .act n .vanish 0 .smooth

/-- The object turns by `by_` of a full turn about the center of its box. Manim: `Rotate`. -/
def turn (n : Name) (by_ : Turn) : Clip K := .act n (.turn by_ none) clipDur .smooth

/-- The object turns by `by_` of a full turn about the world point `c`. Manim: `Rotate` with
`about_point`. -/
def turnAbout (n : Name) (c : K × K) (by_ : Turn) : Clip K :=
  .act n (.turn by_ (some c)) clipDur .smooth

/-- The object slides along the world vector `v`. Manim: `.animate.shift`. -/
def slide (n : Name) (v : K × K) : Clip K := .act n (.slide v) clipDur .smooth

/-- The object is scaled by `k` about the center of its box. Manim: `.animate.scale`,
`ScaleInPlace`. -/
def scale (n : Name) (k : Rat) : Clip K := .act n (.scale k none) clipDur .smooth

/-- The object is scaled by `k` about the world point `c`. Manim: `.animate.scale` with
`about_point`. -/
def scaleAbout (n : Name) (c : K × K) (k : Rat) : Clip K :=
  .act n (.scale k (some c)) clipDur .smooth

/-- The object goes to its image under the matrix `(a c; b d)`. Manim: `ApplyMatrix`. -/
def applyMatrix (n : Name) (a b c d : K) : Clip K := .act n (.apply a b c d) clipDur .smooth

/-- The object moves along the named path. Manim: `MoveAlongPath`. -/
def along (n path : Name) (upright : Bool := true) : Clip K :=
  .act n (.along path upright) clipDur .smooth

/-- The drawn part of the object's outline goes to the fractions from `lo` to `hi` of its length.
Manim: `ShowPartial`. -/
def trim (n : Name) (lo hi : Rat) : Clip K := .act n (.trim lo hi) clipDur .smooth

/-- The object changes shape into `to` and keeps its name. Manim: `Transform`. -/
def morph (n : Name) (to : Elem K) : Clip K := .act n (.morph to) clipDur .smooth

/-- The object changes shape into the object `by_`, which takes its place. Manim:
`ReplacementTransform`. -/
def replace (n by_ : Name) : Clip K := .act n (.replace by_) clipDur .smooth

/-- The object changes color to the role `role` of the theme. Manim: `FadeToColor`,
`.animate.set_color`. -/
def paint (n : Name) (role : Role) : Clip K := .act n (.paint role) clipDur .smooth

/-- The object goes to the layer `layer`. Manim: `set_z_index`. -/
def toLayer (n : Name) (layer : Layer) : Clip K := .act n (.setZ layer) 0 .smooth

/-- The object becomes the element `e`. Manim: `Mobject.become`. -/
def become (n : Name) (e : Elem K) : Clip K := .act n (.become e) 0 .smooth

/-- The formula is written (an entrance). Manim: `Write`. -/
def write (n : Name) : Clip K := .act n .write clipDur .smooth

/-- The formula is unwritten (an exit). Manim: `Unwrite`. -/
def unwrite (n : Name) : Clip K := .act n .unwrite clipDur .smooth

/-- The formula changes into the formula `tex`, part by part. Manim: `TransformMatchingTex`. -/
def matchTo (n : Name) (tex : String) (keys : List (String × String) := []) : Clip K :=
  .act n (.matchTo tex keys) clipDur .smooth

/-- The tracked value `x` goes to `to`. Manim: `ValueTracker.animate.set_value`. -/
def set (x : Name) (to : Rat) : Clip K := .set x to clipDur .smooth

/-- Nothing changes for `d` seconds. Manim: `Scene.wait`. -/
def wait (d : Rat := 1) : Clip K := .wait d

/-- A pause point with a caption: a slide. Manim: `Scene.next_section`. -/
def pause (name : Name) (caption : String := "") : Clip K := .pause name caption

/-- The clips one after the other. Manim: `Succession`. -/
def seq (cs : List (Clip K)) : Clip K := .seq cs

/-- The clips together. Manim: `AnimationGroup`, several animations in one `play`. -/
def together (cs : List (Clip K)) : Clip K := .par cs

/-- The clips with lagged starts: each starts when the one before it has run for the fraction
`ratio` of its duration. Manim: `LaggedStart`. -/
def lagged (ratio : Rat) (cs : List (Clip K)) : Clip K := .lag ratio cs

/-- The camera moves to the frame about `center` of the height `height`. Manim:
`camera.frame.animate.move_to`, `.set(height := …)`. -/
def cameraTo (center : Rat × Rat) (height : Rat) : Clip K :=
  .camera .anonymous (.to center height) clipDur .smooth

/-- The camera moves along `v`. -/
def pan (v : Rat × Rat) : Clip K := .camera .anonymous (.pan v) clipDur .smooth

/-- The camera zooms by `k`. Manim: `camera.frame.animate.scale (1 / k)`. -/
def zoom (k : Rat) : Clip K := .camera .anonymous (.zoom k) clipDur .smooth

/-- For the time of the clip, the camera's center is the center of the object `n`. Manim: an
updater on `camera.frame`. -/
def follow (n : Name) : Clip K := .camera .anonymous (.follow n) clipDur .linear

/-- The clip for the camera of the inset `view`. -/
def Clip.inView (c : Clip K) (view : Name) : Clip K :=
  c.mapLeaves fun
    | .camera _ a d r => .camera view a d r
    | l => l

/-- A key-frame motion of plane figures as the object `n`. -/
def motion (n : Name) (m : Plane.Motion) : Clip K :=
  .motion n { panels := #[{ motion := m }], captions := m.captions, pacing := m.pacing,
              info := m.info, checks := m.checks, poster := m.poster }

/-- A picture of several key-frame motions on one clock as the object `n`. -/
def motionPanels (n : Name) (m : Plane.MotionPanels) : Clip K := .motion n m

/-- The object is `f t` at `t` seconds into the clip: the way out of the model, always
sampled. -/
def custom (n : Name) (d : Rat) (f : Rat → Elem K) : Clip K := .custom n d f

/-- The object grows and takes the highlight color, then returns. Manim: `Indicate`. -/
def indicate (n : Name) (k : Rat := 6 / 5) : Clip K :=
  (Clip.par [scale n k, paint n .highlight]).rate .thereAndBack

/-- The object turns a little to each side and returns. Manim: `Wiggle`. -/
def wiggle (n : Name) (by_ : Turn := 1 / 100) : Clip K := (turn n by_).rate .wiggle

/-- A formula as a node with the name `n`: the LaTeX source `tex` in mathematics mode. -/
def formula [Scalar K] (n : Name) (tex : String) : Elem K := node n ("$" ++ tex ++ "$")

/-- The name of a part of the formula `f`: occurrence `k` of the source text `src`, or the part
with the tag `src`. -/
def part (f : Name) (src : String) (k : Nat := 0) : Name :=
  if k = 0 then .str f src else .num (.str f src) k

end Names

/-! ### The state of the stage -/

/-- What the acts have done to an object at a time. -/
structure Delta (K : Type) where
  /-- True if the object is on the stage. -/
  present : Bool := true
  /-- The element that replaces the object's own, after `become`, a finished morph, a motion or
  a custom clip. -/
  shape : Option (Elem K) := none
  /-- The target of a morph that runs, and its progress. -/
  morph : Option (Elem K × Rat) := none
  /-- The source of the formula after `matchTo` has ended. -/
  text : Option String := none
  /-- The transformation: the steps of the turns, slides and scalings so far, in order. -/
  pose : Xform K := {}
  /-- The opacity. -/
  opacity : Rat := 1
  /-- The drawn part of the outline, as two fractions of its length. -/
  trim : Rat × Rat := (0, 1)
  /-- The paints so far: each role with the fraction of the way to it. -/
  paints : List (Role × Rat) := []
  /-- The layer, when an act set it. -/
  layer : Option Layer := none

/-- True if something of the object is drawn: it is on the stage, not transparent, and a part of
its outline is drawn. -/
def Delta.visible {K : Type} (δ : Delta K) : Bool :=
  δ.present && δ.opacity != 0 && δ.trim.1 != δ.trim.2

/-- The state of a scene at a time. -/
structure State (K : Type) where
  /-- The objects that a clip names, each with what was done to it. -/
  objs : List (Name × Delta K) := []
  /-- The tracked values. -/
  values : List (Name × Rat) := []
  /-- The frame of the camera. -/
  frame : Frame := {}

/-- The list with `f` applied to the entry of `n`, or to `d` as a new entry when there is none. -/
def updAssoc {α : Type} (n : Name) (f : α → α) (d : α) : List (Name × α) → List (Name × α)
  | [] => [(n, f d)]
  | (m, a) :: rest => if m == n then (m, f a) :: rest else (m, a) :: updAssoc n f d rest

/-- The state with `f` applied to the object `n`. -/
def State.upd {K : Type} (st : State K) (n : Name) (f : Delta K → Delta K) : State K :=
  { st with objs := updAssoc n f {} st.objs }

instance {K : Type} : Inhabited (Elem K) := ⟨.scope {} []⟩

/-- The element between `a` and `b` at the fraction `p` of a morph. Package A5 gives it by
matching the points of the two outlines. -/
opaque morphElem {K : Type} [Scalar K] (a b : Elem K) (p : Rat) : Elem K

/-- The drawing of the key-frame motion `m` at `t` seconds into it, as an element. Package A1
gives it from the plane figures of the motion. -/
opaque motionElem {K : Type} [Scalar K] (m : Plane.MotionPanels) (t : Rat) : Elem K

section Semantics

variable {K : Type} [Scalar K]

/-- The pose with one more step. -/
def Delta.push (δ : Delta K) (s : Xform.Step K) : Delta K :=
  { δ with pose := ⟨δ.pose.steps ++ [s]⟩ }

/-- The state after the act `a` on the object `n` at the progress `p`. A step that changes
nothing is not added to the pose: a turn by a whole number of turns, a slide or a map at the
progress 0, a scaling by 1. A center that the act does not give is the origin here; the picture
core gives the center of the object's box. Motion along a path is package A7's. -/
def applyAct (n : Name) (a : Act K) (p : Rat) (st : State K) : State K :=
  let ofRat : Rat → K := Scalar.ofRat
  match a with
  | .turn q c =>
    if (q * p).den == 1 then st else st.upd n (·.push (.rotate (q * p) (c.getD origin)))
  | .slide v =>
    if p == 0 then st else st.upd n (·.push (.shift (ofRat p * v.1, ofRat p * v.2)))
  | .scale k c =>
    let s := 1 + (k - 1) * p
    if s == 1 then st
    else match c with
      | none => st.upd n (·.push (.scale (ofRat s) (ofRat s)))
      | some c =>
        st.upd n fun δ => ((δ.push (.shift (-c.1, -c.2))).push (.scale (ofRat s) (ofRat s))).push
          (.shift c)
  | .apply a b c d =>
    if p == 0 then st
    else st.upd n (·.push (.matrix (ofRat (1 - p) + ofRat p * a) (ofRat p * b) (ofRat p * c)
      (ofRat (1 - p) + ofRat p * d)))
  | .along .. => st
  | .fade to => st.upd n fun δ => { δ with opacity := δ.opacity + (to - δ.opacity) * p }
  | .fadeIn => st.upd n fun δ => { δ with present := true, opacity := p }
  | .fadeOut => st.upd n fun δ => { δ with opacity := δ.opacity * (1 - p) }
  | .trim lo hi =>
    st.upd n fun δ =>
      { δ with trim := (δ.trim.1 + (lo - δ.trim.1) * p, δ.trim.2 + (hi - δ.trim.2) * p) }
  | .create | .write => st.upd n fun δ => { δ with present := true, trim := (0, p) }
  | .uncreate | .unwrite =>
    st.upd n fun δ => { δ with trim := (δ.trim.1, δ.trim.1 + (δ.trim.2 - δ.trim.1) * (1 - p)) }
  | .morph to =>
    if p == 0 then st
    else if p == 1 then st.upd n fun δ => { δ with shape := some to, morph := none }
    else st.upd n fun δ => { δ with morph := some (to, p) }
  | .replace by_ =>
    if p == 1 then (st.upd n fun δ => { δ with present := false }).upd by_ fun δ =>
      { δ with present := true }
    else st
  | .paint role =>
    if p == 0 then st else st.upd n fun δ => { δ with paints := δ.paints ++ [(role, p)] }
  | .setZ l => st.upd n fun δ => { δ with layer := some l }
  | .become e => st.upd n fun δ => { δ with shape := some e, morph := none }
  | .appear => st.upd n fun δ => { δ with present := true }
  | .vanish => st.upd n fun δ => { δ with present := false }
  | .matchTo tex _ => if p == 1 then st.upd n fun δ => { δ with text := some tex } else st

/-- The progress at the time `t` of a clip that starts at `start`, lasts `dur` seconds and has
the rate `rate`. A clip of no duration is at its final progress. -/
def progress (start dur : Rat) (rate : Rate) (t : Rat) : Rat :=
  if dur ≤ 0 then rate.final else rate.eval ((t - start) / dur)

/-- The state after the cue at the time `t`. A cue that has not started changes nothing. -/
def Cue.apply (t : Rat) (c : Cue K) (st : State K) : State K :=
  if t < c.start then st
  else match c.clip with
    | .act n a d r => applyAct n a (progress c.start d r t) st
    | .set x v d r =>
      let p := progress c.start d r t
      { st with values := updAssoc x (fun cur => cur + (v - cur) * p) 0 st.values }
    | .camera .anonymous a d r => { st with frame := a.apply (progress c.start d r t) st.frame }
    | .custom n d f =>
      st.upd n fun δ => { δ with present := true, shape := some (f (min (t - c.start) (max d 0))) }
    | .motion n m =>
      st.upd n fun δ =>
        { δ with present := true, shape := some (motionElem m (min (t - c.start) (motionDur m))) }
    | _ => st

/-- The cue put into a list ordered by start, after the cues that do not start later. -/
def insertCue (c : Cue K) : List (Cue K) → List (Cue K)
  | [] => [c]
  | d :: ds => if c.start < d.start then c :: d :: ds else d :: insertCue c ds

/-- The cues in the order of their starts; cues of one start keep their order. -/
def sortCues (cs : List (Cue K)) : List (Cue K) := cs.foldl (fun acc c => insertCue c acc) []

/-- The objects before the first cue: an object whose first act is an entrance, and an object of
a motion, of a custom clip or of a replacement, is not on the stage. -/
def initialObjs (cs : List (Cue K)) : List (Name × Delta K) :=
  let absent (n : Name) (acc : List (Name × Delta K)) : List (Name × Delta K) :=
    if (acc.lookup n).isSome then acc else acc ++ [(n, { present := false })]
  cs.foldl (init := []) fun acc c =>
    match c.clip with
    | .act n a _ _ =>
      let acc := if (acc.lookup n).isSome then acc else acc ++ [(n, { present := !a.enters })]
      match a with
      | .replace b => absent b acc
      | _ => acc
    | .motion n _ | .custom n _ _ => absent n acc
    | _ => acc

/-- The last part of an id as a name of its own. -/
def lastPart : Name → Name
  | .str _ s => .str .anonymous s
  | _ => .anonymous

/-- The node with the text `tex`. -/
def withText (tex : String) : Elem K → Elem K
  | .leaf (.node n pos _ a st ls) => .leaf (.node n pos ("$" ++ tex ++ "$") a st ls)
  | e => e

/-- The style with the paints applied to its line, its flat fill and its text. -/
def paintStyle (paints : List (Role × Rat)) (st : StyleDelta) : StyleDelta :=
  let mix (i : Ink) : Ink :=
    paints.foldl (fun i (r, p) => if p == 1 then r.toInk else .mix i r.toInk p) i
  { st with
    stroke := some (mix (st.stroke.getD .ink))
    fill := st.fill.map fun
      | .flat i solid => .flat (mix i) solid
      | f => f
    textInk := st.textInk.map mix }

/-- The element `e` of the object with the id `id`, as the acts have left it. An object of which
nothing is drawn is its own element, transparent, so that the names it gives stay. -/
def Delta.apply (id : Name) (δ : Delta K) (e : Elem K) : Elem K :=
  if !δ.visible then e.style { opacity := some 0 }
  else
    let e := match δ.shape with
      | some s => s.named (lastPart id)
      | none => e
    let e := match δ.text with
      | some tex => withText tex e
      | none => e
    let e := match δ.morph with
      | some (to, p) => morphElem e to p
      | none => e
    let e := if δ.paints.isEmpty then e else e.mapStyle (paintStyle δ.paints)
    let st : StyleDelta :=
      { opacity := if δ.opacity == 1 then none else some δ.opacity
        trim := if δ.trim == (0, 1) then none else some δ.trim
        layer := δ.layer }
    let e := if st == {} then e else e.style st
    if δ.pose.steps.isEmpty then e else e.xform δ.pose

end Semantics

end Scene

/-! ### Scenes -/

open Picture in
/-- A scene: a stage of named elements, and a play of clips in order. -/
structure Scene (K : Type) where
  /-- The elements of the stage, drawn in order. A named element is an object. -/
  stage : List (Picture.Elem K) := []
  /-- The clips, one after the other. -/
  play : List (Scene.Clip K)
  /-- The tracked values, each with its value at the start. -/
  trackers : List (Lean.Name × Rat) := []
  /-- The dependent elements: each is a function of the tracked values, drawn after the stage. An
  element of the stage that refers to an object by name follows it without one. -/
  derived : List ((Lean.Name → Rat) → Picture.Elem K) := []
  /-- The insets. -/
  insets : List Scene.Inset := []
  /-- The frame of the camera at the start: 16 by 9, eight units high, about the origin. -/
  frame : Scene.Frame := {}
  /-- How the scene loops: `none` plays it once. A cut needs `Scene.Closes`. A crossfade adds its
  time to the cycle. -/
  loop : Option Anim.Seam := none
  /-- The frames per second of the baked outputs. -/
  fps : Nat := 30
  /-- The time of the still shown under reduced motion. `none` is the end of the scene. -/
  poster : Option Rat := none
  /-- The named styles of the pictures. -/
  styles : List (Lean.Name × StyleDelta) := []
  /-- The node shapes of the pictures. -/
  shapes : List (Lean.Name × ShapeDef) := []
  /-- The width of the page in points. -/
  width : Rat := 960
  /-- The title (the accessible name). -/
  title : String := ""
  /-- A description of what is shown. -/
  description : String := ""

namespace Scene

open Lean (Name)
open Picture

section Denotation

variable {K : Type} (s : Scene K)

/-- The play as one clip. -/
def clip : Clip K := .seq s.play

/-- The duration of the play, in seconds. -/
def dur : Rat := s.clip.dur

/-- The length of one cycle of the scene: the play, and the crossfade of its seam. -/
def cycle : Rat :=
  match s.loop with
  | some (.crossfade d) => s.dur + max d 0
  | _ => s.dur

/-- The cues of the scene, in the order of the play. -/
def cues : List (Cue K) := s.clip.cues 0

/-- The start and the end of each clip of the play. -/
def spans : List (Rat × Rat) := Clip.spansSeq 0 s.play

/-- The pause points: the name, the time and the caption of each, in order. -/
def pauses : List (Name × Rat × String) :=
  s.cues.filterMap fun c =>
    match c.clip with
    | .pause n caption => some (n, c.start, caption)
    | _ => none

/-- The time `t` brought into the scene: at least 0 and at most its duration. -/
def clampTime (t : Rat) : Rat := max 0 (min t s.dur)

/-- A scene does not last less than zero. -/
theorem dur_nonneg : 0 ≤ s.dur := Clip.dur_nonneg _

/-- The clips of the play tile the scene: the first starts at 0, each starts where the one before
it ends, and the last ends at the end of the scene. -/
theorem steps_tile : Tile 0 s.spans s.dur := by
  have h := Clip.spansSeq_tile 0 s.play
  rwa [Rat.zero_add] at h

variable [Scalar K]

/-- The state of the scene at the time `t`: every cue that has started, applied in the order of
the starts. -/
def stateAt (t : Rat) : State K :=
  let cs := sortCues s.cues
  let t := s.clampTime t
  cs.foldl (fun st c => c.apply t st)
    { objs := initialObjs cs, values := s.trackers, frame := s.frame }

/-- The tracked value `x` at the time `t` (0 for a name that is not tracked). -/
def valueAt (x : Name) (t : Rat) : Rat := ((s.stateAt t).values.lookup x).getD 0

/-- The pose of the object `n` at the time `t`: the steps of its turns, slides and scalings so
far. Each step has rational parameters when the rates are exact. -/
def poseAt (n : Name) (t : Rat) : Xform K := (((s.stateAt t).objs.lookup n).map (·.pose)).getD {}

/-- The picture of the stage in the state `st`, before the acts on its objects. -/
def pictureOf (st : State K) : Picture K :=
  let v (x : Name) : Rat := (st.values.lookup x).getD 0
  let ((x₀, y₀), (x₁, y₁)) := st.frame.box
  { elems := s.stage ++ s.derived.map (· v)
    styles := s.styles
    shapes := s.shapes
    width := s.width
    view := some ((Scalar.ofRat x₀, Scalar.ofRat y₀), (Scalar.ofRat x₁, Scalar.ofRat y₁))
    title := s.title
    description := s.description }

/-- The picture of the scene at the time `t`, in seconds: the denotation of the scene. Every
output is this function at some times. A time before 0 gives the first picture, and a time after
the end gives the last. -/
def «at» (t : Rat) : Picture K :=
  let st := s.stateAt t
  st.objs.foldl (fun pic (n, δ) => pic.modify n (δ.apply n)) (s.pictureOf st)

/-- The slides: the name, the caption and the picture of each pause point. -/
def slides : List (Name × String × Picture K) :=
  s.pauses.map fun (n, t, caption) => (n, caption, s.at t)

/-- The times of the frames of a baked output at `fps` frames per second: `i / fps` for each
frame `i` that starts before the end of the cycle. -/
def frameTimes (fps : Nat := s.fps) : List Rat :=
  let f := max fps 1
  (List.range (s.cycle * f).ceil.toNat).map fun i : Nat => (i : Rat) / (f : Rat)

/-- The picture of frame `i` of a baked output: the scene at the time `i / fps`. -/
def frame' (i : Nat) (fps : Nat := s.fps) : Picture K := s.at ((i : Rat) / max fps 1)

/-- The property that the scene ends as it starts: its last picture is its first picture. A scene
with this property can loop with a cut. -/
def Closes : Prop := s.at s.dur = s.at 0

instance [DecidableEq K] : Decidable s.Closes := inferInstanceAs (Decidable (_ = _))

end Denotation

/-! ### Problems and illustrations -/

section Checks

variable {K : Type} [Scalar K]

mutual

/-- The ids that an act can name in the element (element `i` of the scope `scope`): its named
leaves and its named scopes. -/
def targetsOf (scope : Name) (i : Nat) : Elem K → List Name
  | .leaf l => if unnamed l.name then [] else [idOf scope l.name i]
  | .scope sc body =>
    if unnamed sc.name then targetsList scope 0 body
    else idOf scope sc.name i :: targetsList (idOf scope sc.name i) 0 body

/-- The ids that an act can name in the elements, numbered from `i`. -/
def targetsList (scope : Name) (i : Nat) : List (Elem K) → List Name
  | [] => []
  | e :: es => targetsOf scope i e ++ targetsList scope (i + 1) es

end

/-- A problem of a scene. A scene with a problem is not written. -/
inductive Problem where
  /-- A clip at the time `at_` names an object that the stage does not have. -/
  | unknownObject (at_ : Rat) (n : Name)
  /-- A clip at the time `at_` names a value that the scene does not track. -/
  | unknownTracker (at_ : Rat) (x : Name)
  /-- A clip at the time `at_` has a negative duration. -/
  | negative (at_ : Rat)
  /-- A clip at the time `at_` has a rate whose knots are not in order or do not end at 1. -/
  | badRate (at_ : Rat)
  /-- Two clips change one property of the object `n` at one time. -/
  | overlap (n : Name) (c : Channel) (at_ : Rat)
  /-- Two pause points have the name. -/
  | duplicatePause (n : Name)
  deriving DecidableEq, Repr

/-- The objects of the scene: the ids of the named elements of its stage and of its dependent
elements, and the objects of its motions and custom clips. -/
def objects (s : Scene K) : List Name :=
  let v (x : Name) : Rat := (s.trackers.lookup x).getD 0
  targetsList .anonymous 0 (s.stage ++ s.derived.map (· v)) ++
    s.cues.filterMap fun c =>
      match c.clip with
      | .motion n _ | .custom n _ _ => some n
      | _ => none

/-- The problems of the scene. A part of a formula is named under its formula, so a name under an
object is taken as known here; package A6 checks it against the parts that LeAnTeX gives. -/
def problems (s : Scene K) : List Problem :=
  let objs := s.objects
  let known (n : Name) : Bool := objs.contains n || objs.contains (parent n)
  let cs := s.cues
  let perCue := cs.flatMap fun c =>
    match c.clip with
    | .act n a d r =>
      (if known n then [] else [.unknownObject c.start n]) ++
      (match a with
        | .replace b => if known b then [] else [.unknownObject c.start b]
        | .along p _ => if known p then [] else [.unknownObject c.start p]
        | _ => []) ++
      (if d < 0 then [.negative c.start] else []) ++
      (if r.wellFormed then [] else [.badRate c.start])
    | .set x _ d r =>
      (if (s.trackers.lookup x).isSome then [] else [.unknownTracker c.start x]) ++
      (if d < 0 then [.negative c.start] else []) ++
      (if r.wellFormed then [] else [Problem.badRate c.start])
    | .camera v a d r =>
      (if v == .anonymous || s.insets.any (·.name == v) then [] else [.unknownObject c.start v]) ++
      (match a with
        | .follow n => if known n then [] else [.unknownObject c.start n]
        | _ => []) ++
      (if d < 0 then [.negative c.start] else []) ++
      (if r.wellFormed then [] else [Problem.badRate c.start])
    | .custom _ d _ => if d < 0 then [.negative c.start] else []
    | _ => []
  let acts : List (Name × Channel × Rat × Rat) := cs.filterMap fun c =>
    match c.clip with
    | .act n a _ _ => if a.channel == .pose then none else some (n, a.channel, c.start, c.stop)
    | _ => none
  let overlaps := acts.zipIdx.flatMap fun ((n, ch, a, b), i) =>
    (acts.drop (i + 1)).filterMap fun (n', ch', a', b') =>
      if n == n' && ch == ch' && a < b' && a' < b then some (.overlap n ch (max a a')) else none
  let names := s.pauses.map (·.1)
  let dups := (names.zipIdx.filter fun (n, i) => (names.take i).contains n).map
    fun (n, _) => Problem.duplicatePause n
  perCue ++ overlaps ++ dups

/-- The illustrations of the scene: for each clip that is one, its start, its object and the
reasons. The picture at every pause point and at the start and the end of every clip is exact
whatever this list holds. -/
def inexact (s : Scene K) : List (Rat × Name × List Why) :=
  s.cues.filterMap fun c =>
    let spline (r : Rate) : List Why := if r.exact then [] else [.spline]
    let (n, whys) : Name × List Why := match c.clip with
      | .act n a _ r => (n, spline r ++ a.whys)
      | .set x _ _ r => (x, spline r)
      | .camera v (.follow _) _ _ => (v, [.follow])
      | .camera v _ _ r => (v, spline r)
      | .custom n _ _ => (n, [.sampled])
      | .motion n _ => (n, [.keyFrames])
      | _ => (.anonymous, [])
    if whys.isEmpty then none else some (c.start, n, whys)

end Checks

/-! ### Outputs

Each writer takes the scene and draws `Scene.at`. They are tested code of the packages that
follow; their types are the design's. -/

/-- The scene as an animated SVG document for the web: the declarative animation of each object
that the browser can interpolate, sampled key frames for the others, the still for reduced
motion, and the standard controls. Package A2. -/
opaque toSvg {K : Type} [Scalar K] [Exact.RealValue K] (s : Scene K)
    (theme : Picture.Theme := {}) (m : Picture.Measure := .default) : Except (List String) String

/-- The baked frames of the scene: frame `i` is the drawing of `s.frame' i`. Package A3. -/
opaque toFrames {K : Type} [Scalar K] [Exact.RealValue K] (s : Scene K)
    (theme : Picture.Theme := {}) (m : Picture.Measure := .default) :
    Except (List String) FrameSeq

/-- The scene as a QuickTime file with exact frames. Package A4. -/
opaque toMov {K : Type} [Scalar K] [Exact.RealValue K] (s : Scene K)
    (theme : Picture.Theme := {}) (m : Picture.Measure := .default) :
    Except (List String) ByteArray

/-- The slides of the scene as a PDF file, one page for each pause point. Package A8. -/
opaque toSlides {K : Type} [Scalar K] [Exact.RealValue K] (s : Scene K)
    (theme : Picture.Theme := {}) (m : Picture.Measure := .default) :
    Except (List String) ByteArray

/-- The scene of a picture of key-frame motions alone: the motions with their seam cut, and the
seam as the loop of the scene. Its web file is the file that the picture of motions writes
today, byte for byte (the gate of package A1). -/
def ofPanels {K : Type} (m : Plane.MotionPanels) : Scene K where
  play := [.motion `motion m]
  loop := some m.pacing.seam
  title := m.info.title
  description := m.info.description

end Scene

/-! ### Key-frame timelines in a scene -/

namespace Anim.Timeline

/-- The timeline with a rest on its first key for `pre` seconds before it, and a rest on its last
key for `post` seconds after it. A scene lays a key-frame motion out on this timeline, so that
every animation element of the file has the duration of the scene. A rest of no length is not
added. -/
def embed (tl : Timeline) (pre post : Rat) : Timeline :=
  let pre := max pre 0
  let post := max post 0
  let lead : List Segment :=
    if pre = 0 then [] else [{ kind := .rest 0, start := 0, dur := pre, easing := .linear }]
  let trail : List Segment :=
    if post = 0 then []
    else [{ kind := .rest (tl.keys - 1), start := pre + tl.cycle, dur := post, easing := .linear }]
  { keys := tl.keys
    segments :=
      (lead ++ tl.segments.toList.map (fun s : Segment => { s with start := pre + s.start }) ++
        trail).toArray
    cycle := pre + tl.cycle + post }

/-- The embedding with no rest before and none after is the timeline. -/
theorem embed_zero (tl : Timeline) : tl.embed 0 0 = tl := by
  obtain ⟨keys, segments, cycle⟩ := tl
  have hm : max (0 : Rat) 0 = 0 := by grind
  simp [embed, hm, Rat.zero_add, Rat.add_zero]

/-- Segments that tile the time from `a` to `b`, each moved by `p`, tile the time from `p + a` to
`p + b`. -/
theorem tiles_shift (p : Rat) {a b : Rat} {l : List Segment} (h : Tiles a l b) :
    Tiles (p + a) (l.map fun s => { s with start := p + s.start }) (p + b) := by
  induction l generalizing a with
  | nil => simp only [Tiles] at h; subst h; simp [Tiles]
  | cons s l ih =>
    refine ⟨by simp [h.1], ?_⟩
    have := ih h.2
    simpa [Segment.stop, Rat.add_assoc] using this

/-- If the segments of a timeline tile its cycle, the segments of the embedded timeline tile its
cycle. -/
theorem embed_tiles (tl : Timeline) (pre post : Rat)
    (h : Tiles 0 tl.segments.toList tl.cycle) :
    Tiles 0 (tl.embed pre post).segments.toList (tl.embed pre post).cycle := by
  have body := tiles_shift (max pre 0) h
  rw [Rat.add_zero] at body
  have trail : Tiles (max pre 0 + tl.cycle)
      (if max post 0 = 0 then []
        else [({ kind := .rest (tl.keys - 1), start := max pre 0 + tl.cycle, dur := max post 0,
                 easing := .linear } : Segment)])
      (max pre 0 + tl.cycle + max post 0) := by
    split
    · next h0 => simp [Tiles, h0, Rat.add_zero]
    · simp [Tiles, Segment.stop]
  have rest := tiles_append body trail
  simp only [embed, List.toList_toArray, List.append_assoc]
  split
  · next h0 => rw [h0] at rest; simpa [h0] using rest
  · exact ⟨rfl, by simpa [Segment.stop, Rat.zero_add] using rest⟩

/-- If no segment of a timeline lasts less than zero, no segment of the embedded timeline
does. -/
theorem embed_dur_nonneg (tl : Timeline) (pre post : Rat)
    (h : ∀ s ∈ tl.segments.toList, 0 ≤ s.dur) :
    ∀ s ∈ (tl.embed pre post).segments.toList, 0 ≤ s.dur := by
  intro s hs
  simp only [embed, List.toList_toArray, List.mem_append, List.mem_map] at hs
  rcases hs with (hs | ⟨x, hx, rfl⟩) | hs
  · split at hs
    · simp at hs
    · simp only [List.mem_singleton] at hs; subst hs; simp only; grind
  · exact h x hx
  · split at hs
    · simp at hs
    · simp only [List.mem_singleton] at hs; subst hs; simp only; grind

end Anim.Timeline

end PILean
