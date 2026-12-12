/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Apng
import PILean.Anim.Gif
import PILean.Canvas
import PILean.Exact
import PILean.Video.Mov

/-!
# Animations

One model for all animated outputs: a drawing as a function of time (`Animation.frame`), with a
frame rate, a duration and a loop setting. Frame `i` shows the drawing at `t = i / fps`, for
`i < frameCount`.

* **Animated PNG and GIF** draw each frame with the rasterizer (`FrameSeq.toApng`,
  `FrameSeq.toGif`). These writers store only what changes from frame to frame.
* **Animated SVG** uses only declarative animation: SMIL `animate` elements, and no script.
  There are two cases:
  * All frames have the same elements and attributes, and only values change. Then the picture
    is written one time, and each attribute that changes gets an `animate` with its values over
    time. The viewer interpolates real attributes linearly between keyframes, at most
    `svgKeyframes` of them. Real attributes are path data with the same commands, coordinates
    and opacities. Values that cannot be interpolated change in steps.
  * Otherwise, each frame is written as its own group, and the groups are shown in turn (frame
    switching).
* **Reduced motion.** Each animation has a poster frame (`Animation.poster`, by default the last
  frame), as a still SVG or PNG (`posterSvg`, `posterPng`). The animated SVG contains the poster
  too. The poster is shown instead of the motion when the viewer asks for reduced motion
  (`prefers-reduced-motion: reduce`). A style rule on the classes `pilean-motion-poster` and
  `pilean-motion-live` does this. The class names have a prefix, so that the rule has no effect
  on other parts of a page.

All of this is deterministic: the same animation gives the same bytes.

## Main definitions

* `Animation`, `Animation.frameCount`, `Animation.time`.
* `Animation.toApng`, `Animation.toGif`, `Animation.toSvg`, `posterSvg`, `posterPng`.
* `Animation.posterClass`, `Animation.liveClass`, `Animation.reducedMotionStyle`.
* `sameShape`, `mergeFrames`: the test for interpolation and the merged tree.
-/

namespace PILean

open Svg Canvas

/-- An animation: a drawing for each time, its size, frame rate, duration and loops. -/
structure Animation where
  /-- Width in pixels. -/
  width : Nat
  /-- Height in pixels. -/
  height : Nat
  /-- Frames per second. -/
  fps : Nat := 30
  /-- Duration in seconds. -/
  duration : Float := 2
  /-- Plays: `0` repeats forever. -/
  loops : Nat := 0
  /-- The drawing at a time in seconds, `0 ≤ t < duration`. -/
  frame : Float → Shape
  /-- The time of the poster frame, the still shown for reduced motion. By default, it is the last
  frame. -/
  posterTime : Option Float := none
  /-- The background under every frame. -/
  background : Rgba := ⟨255, 255, 255, 255⟩
  /-- The font family of SVG text. -/
  fontFamily : String := "sans-serif"
  /-- The text engine that draws text into raster frames. -/
  text : TextEngine
  /-- The largest number of keyframes an interpolated SVG animation stores. -/
  svgKeyframes : Nat := 30
  /-- True if raster frames are composited in sRGB, as browsers composite SVG (plane figures),
  rather than in linear light (plots). -/
  srgb : Bool := false
  /-- True if SVG text is drawn as shapes from `text`, the lettering raster frames show. -/
  textAsShapes : Bool := false
  /-- The problems that a build reports in the drawings, from the layout checks of the figures
  that the frames are drawn from. They are warnings, or errors that stop the rendering when
  `problemsFail`. -/
  problems : Unit → Array String := fun _ => #[]
  /-- True if `problems` stop the animation from being rendered. -/
  problemsFail : Bool := false

namespace Animation

variable (a : Animation)

/-- The number of frames: `duration × fps`, rounded, at least 1, at most 10,000. -/
def frameCount : Nat :=
  let n := (a.duration * a.fps.toFloat).round
  if n.isNaN || n < 1 then 1 else min 10000 n.toUInt64.toNat

/-- The exact time of frame `i`: the rational number `i / fps` (a frame rate of zero counts as
one). -/
def exactTime (i : Nat) : Rat := (i : Rat) / (max a.fps 1 : Nat)

/-- The time of frame `i`: the exact time `i / fps` converted to a `Float`. -/
def time (i : Nat) : Float := Exact.toFloat (a.exactTime i)

/-- The poster frame's time. -/
def poster : Float := a.posterTime.getD (a.time (a.frameCount - 1))

/-- The color space that raster frames are composited in. -/
def space : Raster.Space := if a.srgb then .srgb else .linear

/-- The text mode of the SVG outputs. -/
def svgMode : TextMode := TextMode.forSvg a.text a.fontFamily a.textAsShapes

/-- Frame `i` as an RGBA image. -/
def image (i : Nat) : Image :=
  (a.frame (a.time i)).toImage a.width a.height a.text a.background a.space

/-- The frames as a frame sequence for the raster writers. -/
def frameSeq : FrameSeq :=
  { width := a.width, height := a.height,
    frames := (List.range a.frameCount).toArray.map a.image,
    delays := Array.replicate a.frameCount (1, max a.fps 1), loops := a.loops }

/-- The animation as an animated PNG. -/
def toApng : Except Anim.AnimError ByteArray := a.frameSeq.toApng

/-- The animation as a GIF (with Floyd–Steinberg dithering when `dither`). -/
def toGif (dither : Bool := false) : Except Anim.AnimError ByteArray := a.frameSeq.toGif dither

/-- The animation as a QuickTime movie (`.mov`) with exact frames: see `FrameSeq.toMov`. The
frames are drawn and stored one at a time, so the frames are never all in memory. -/
def toMov (codec : Video.Codec := .animation) (alpha : Bool := false)
    (opts : Video.Options := {}) : Except Anim.AnimError ByteArray := do
  let mut w ← Video.Writer.new a.width a.height codec alpha opts
  for i in [0:a.frameCount] do
    w ← w.push (a.image i) (1, max a.fps 1)
  w.finish

/-- The poster frame as a still SVG document. -/
def posterSvg : String :=
  let bg := Shape.path (rect 0 0 a.width.toFloat a.height.toFloat) (some (.solid a.background))
  Svg.document a.width.toFloat a.height.toFloat
    ((Shape.group #[bg, a.frame a.poster]).render a.svgMode)

/-- The poster frame as a PNG. -/
def posterPng : Except Png.PngError ByteArray :=
  (a.frame a.poster).toPng a.width a.height a.text a.background (space := a.space)

end Animation

/-- True if two node trees have the same shape, at most `fuel` deep. That is, they have the same
elements with the same attribute names in the same order, and the same text. -/
def sameShape : Nat → Node → Node → Bool
  | 0, _, _ => false
  | _, .text a, .text b => a == b
  | fuel + 1, .element n as cs, .element m bs ds =>
    n == m && as.size == bs.size && (as.zip bs).all (fun (x, y) => x.1 == y.1) &&
      cs.size == ds.size && (cs.zip ds).all fun (c, d) => sameShape fuel c d
  | _, _, _ => false

/-- The pieces of an attribute value: runs of number characters and the text between them. -/
def valuePieces (v : String) : Array (Bool × String) := Id.run do
  let mut out : Array (Bool × String) := #[]
  let mut cur := ""
  let mut num := false
  for c in v.toList do
    let isNum := c.isDigit || c == '.' || c == '-'
    if cur.isEmpty then cur := String.singleton c; num := isNum
    else if isNum == num && !(isNum && c == '-') then cur := cur.push c
    else out := out.push (num, cur); cur := String.singleton c; num := isNum
  if !cur.isEmpty then out := out.push (num, cur)
  return out

/-- True if values can be interpolated. That is, they have the same text between their numbers,
and the same count of numbers. Examples are path data with the same commands, coordinate lists
of one length, and single numbers. -/
def interpolable (vs : Array String) : Bool :=
  match vs[0]? with
  | none => false
  | some v0 =>
    let p0 := valuePieces v0
    p0.any (·.1) && vs.all fun v =>
      let p := valuePieces v
      p.size == p0.size && (p.zip p0).all fun (x, y) => x.1 == y.1 && (x.1 || x.2 == y.2)

/-- True if every attribute that changes across the frames (all of the same shape) can be
interpolated, at most `fuel` deep. -/
def framesInterpolable : Nat → Array Node → Bool
  | 0, _ => false
  | fuel + 1, frames =>
    match frames[0]? with
    | some (Node.element _ attrs children) =>
      (List.range attrs.size).all (fun k =>
        let vs := frames.map fun f => match f with
          | .element _ as _ => ((as[k]?).map (·.2)).getD ""
          | .text _ => ""
        vs.all (· == (vs[0]?.getD "")) || interpolable vs) &&
      (List.range children.size).all fun j =>
        framesInterpolable fuel (frames.map fun f => match f with
          | .element _ _ cs => (cs[j]?).getD (.text "")
          | t => t)
    | _ => true

/-- One tree whose changing attributes are animated, from the trees of the keyframes. All of the
trees have the same shape, and they are shown at `keyTimes` over `dur` seconds. `reps` is the
`repeatCount` of SMIL. -/
def mergeFrames (fuel : Nat) (frames : Array Node) (keyTimes : String) (dur : String)
    (reps : String) : Node :=
  match fuel, frames[0]? with
  | 0, _ => .text ""
  | _, none => .text ""
  | _, some (Node.text t) => .text t
  | fuel + 1, some (Node.element name attrs children) => Id.run do
    let mut anims : Array Node := #[]
    let mut fixed : Array (String × String) := #[]
    for h : k in [0:attrs.size] do
      let (key, v0) := attrs[k]
      let vs := frames.map fun f => match f with
        | .element _ as _ => ((as[k]?).map (·.2)).getD v0
        | .text _ => v0
      if vs.all (· == v0) then fixed := fixed.push (key, v0)
      else
        fixed := fixed.push (key, v0)
        let mode := if interpolable vs then "linear" else "discrete"
        anims := anims.push (el "animate" #[("attributeName", key),
          ("values", ";".intercalate vs.toList), ("keyTimes", keyTimes), ("dur", dur),
          ("calcMode", mode), ("repeatCount", reps), ("fill", "freeze")])
    let kids := (List.range children.size).toArray.map fun j =>
      mergeFrames fuel (frames.map fun f => match f with
        | .element _ _ cs => (cs[j]?).getD (.text "")
        | t => t) keyTimes dur reps
    return .element name fixed (anims ++ kids)

/-- The ids of a frame's definitions and the references to them renamed with a prefix, so that
frames written side by side do not collide. -/
def prefixIds (pre : String) : Nat → Node → Node
  | 0, n => n
  | _, .text t => .text t
  | fuel + 1, .element name attrs children =>
    let attrs := attrs.map fun (k, v) =>
      if k == "id" then (k, pre ++ v)
      else if v.startsWith "url(#" then (k, "url(#" ++ pre ++ (v.drop 5).toString)
      else (k, v)
    .element name attrs (children.map (prefixIds pre fuel))

namespace Animation

variable (a : Animation)

/-- The class of the still shown instead of the motion under reduced motion. The names carry
the library's prefix, so that the rules of `reducedMotionStyle` reach nothing else when the
picture is put inline in a page. -/
def posterClass : String := "pilean-motion-poster"

/-- The class of the moving picture, hidden under reduced motion. -/
def liveClass : String := "pilean-motion-live"

/-- The style element that shows the poster (`posterClass`) instead of the motion (`liveClass`)
under reduced motion. The moving picture is hidden (`visibility:hidden`) and made transparent
(`opacity:0`), but it stays in the rendering. A browser can stop the rendering of a group
(`display:none`) and render it again. Such a browser can show the group frozen until each of its
animations repeats again. The frames of a frame-switching animation animate their own
`visibility`, so the hidden state alone does not hide them. The transparency hides them. -/
def reducedMotionStyle : Node :=
  el "style" #[] #[.text ("." ++ posterClass ++ "{display:none}" ++
    "@media (prefers-reduced-motion: reduce){." ++ posterClass ++ "{display:inline}." ++
    liveClass ++ "{visibility:hidden;opacity:0}}")]

/-- The element trees of the frames, as the animated SVG writes them. Frame `i` is the drawing
at the time `time i`, rendered with text mode `mode`. -/
def frameTrees (mode : TextMode) : Array Node :=
  (List.range a.frameCount).toArray.map fun i => el "g" #[] (a.frame (a.time i) |>.render mode)

/-- The animation as an animated SVG document (see the module docstring). -/
def toSvg : String := Id.run do
  let n := a.frameCount
  let w := a.width.toFloat
  let h := a.height.toFloat
  let mode := a.svgMode
  let trees := a.frameTrees mode
  let durS := n.toFloat / (max a.fps 1).toFloat
  let dur := fmtNum durS 4 ++ "s"
  let reps := if a.loops == 0 then "indefinite" else toString a.loops
  let first := (trees[0]?).getD (.text "")
  let uniform := trees.all (sameShape 256 first)
  let motion := if uniform && n > 1 then
      -- keyframes: when everything that changes can be interpolated, at most `svgKeyframes`
      -- evenly spaced ones, else every frame; then the end of the cycle (the first frame again
      -- when looping, so that the loop closes smoothly)
      let k := if framesInterpolable 256 trees then max 2 (min a.svgKeyframes n) else n
      let idx := (List.range k).toArray.map fun j => j * n / k
      let keys := idx.map fun i => (trees[i]?).getD first
      let keys := keys.push (if a.loops == 0 then first else (trees.back?).getD first)
      let times := (List.range (k + 1)).toArray.map fun j =>
        if j == k then "1" else fmtNum (((idx[j]?).getD 0).toFloat / n.toFloat) 4
      mergeFrames 256 keys (";".intercalate times.toList) dur reps
    else
      -- frame switching: frame `i` visible from `i / n` to `(i + 1) / n` of the cycle
      el "g" #[] <| (List.range n).toArray.map fun i =>
        let tree := prefixIds s!"f{i}-" 256 ((trees[i]?).getD first)
        let t0 := fmtNum (i.toFloat / n.toFloat) 4
        let t1 := fmtNum ((i + 1).toFloat / n.toFloat) 4
        let (values, times) :=
          if i == 0 then ("visible;hidden", s!"0;{t1}")
          else if i + 1 == n then ("hidden;visible", s!"0;{t0}")
          else ("hidden;visible;hidden", s!"0;{t0};{t1}")
        let vis := if i == 0 then "visible" else "hidden"
        el "g" #[("visibility", vis)] (#[el "animate" #[("attributeName", "visibility"),
          ("values", values), ("keyTimes", times), ("dur", dur), ("calcMode", "discrete"),
          ("repeatCount", reps), ("fill", "freeze")], tree])
  let bg := rect 0 0 w h (some a.background)
  let poster := prefixIds "poster-" 256
    (el "g" #[("class", posterClass)] (a.frame a.poster |>.render mode))
  return document w h #[reducedMotionStyle, bg, el "g" #[("class", liveClass)] #[motion], poster]

end Animation

end PILean
