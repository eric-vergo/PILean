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

#doc (Manual) "Animations" =>
%%%
tag := "animations"
%%%

```lean -show
namespace PILeanManual.Animations
```

An {name}`PILean.Animation` is a drawing as a function of time. It has these parts:

* a size, a frame rate and a duration
* a loop count. A count of 0 loops forever.
* the function `frame : Float → Canvas.Shape`
* a background, and the text engine and font family of its text.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Plot
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

Frame `i` shows the drawing at the time `i / fps`, for `i < frameCount`.
{name}`PILean.Animation.exactTime` is that time as a rational number.
{name}`PILean.Animation.time` is its conversion to `Float`, which the drawing function gets.

```lean
/-- A dot going round a circle, with a trail of the angle swept so far. -/
def orbitFrame (st : Style) (t : Float) : Canvas.Shape :=
  let a := 6.283185307179586 * t / 2
  let c : Point := ⟨120 + 70 * a.sin, 90 - 70 * a.cos⟩
  .group #[
    .path (Canvas.rect 0 0 240 180) (some (.solid st.background)),
    .path (Canvas.circle ⟨120, 90⟩ 70) none
      (some { ink := st.grid, width := 2 }),
    .path (Outline.empty.moveTo ⟨120, 90⟩ |>.lineTo c) none
      (some { ink := st.inkMuted, width := 1.5, dash := #[4, 3] }),
    .path (Canvas.circle c 10) (some (.solid st.palette[0]!))]

/-- One turn in two seconds, at 12 frames a second, looping. -/
@[figure]
def orbit : Animation :=
  { width := 240, height := 180, fps := 12, duration := 2,
    frame := orbitFrame Style.light,
    text := Style.light.text, fontFamily := Style.light.fontFamily }
```

```lean (name := animEx)
#eval orbit.frameCount
#eval (orbit.exactTime 3, orbit.time 3)
#eval orbit.toSvg.length
```

```leanResult animEx
```

For a figure of plane geometry that goes from one exact picture to the next, such as a
construction step by step, use a {ref "motions"}[motion]. The rests of a motion are exact
figures. A reader who does not want motion sees them as stills.

# Outputs
%%%
tag := "anim-outputs"
%%%

PILean writes one animation in three formats and a still:

* *Animated SVG* ({name}`PILean.Animation.toSvg`), declarative only: SMIL `animate` elements, no
  script. If all frames have the same elements and attribute names, the picture is written one
  time. Each attribute that changes is animated between `svgKeyframes` (30) keyframes or fewer.
  The animation is linear where the values have the same text between their numbers (path data
  with the same commands, coordinates, opacities). If not, it is in steps. If the structure of
  the frames is different, each frame is a separate group, shown in turn.
* *Animated PNG* ({name}`PILean.Animation.toApng`) and *GIF* ({name}`PILean.Animation.toGif`,
  optionally dithered) draw each frame with the rasterizer into a {name}`PILean.FrameSeq`. They
  keep only what changes from frame to frame, that is, the changed rectangle. Equal frames are
  merged. APNG delays are exact fractions. GIF delays are in centiseconds, and their sum stays
  exact. A GIF has one palette, by median cut, or the exact colors when there are 256 or fewer.
* A *poster frame* ({name}`PILean.Animation.posterSvg`, {name}`PILean.Animation.posterPng`). It
  is the last frame, unless `posterTime` gives a different time. The animated SVG also contains
  it, and shows it instead of the motion when the viewer asks for reduced motion
  (`prefers-reduced-motion: reduce`).

Each run gives the same bytes. The animated SVG:

:::figure PILeanManual.Animations.orbit (alt := "A dot that goes round a circle once every two seconds, joined to the center by a dashed line.") (width := "240px")
:::

And the GIF of the same animation, drawn by the rasterizer of PILean:

:::figure PILeanManual.Animations.orbit (alt := "The same dot that goes round a circle, as a GIF.") (format := "gif") (width := "240px")
:::

You can animate a plot through its drawing: `frame := fun t => (fig t).draw` for a function
`fig` from time to {name}`PILean.Plot.Figure`. If the sampling stays the same from frame to frame,
the path commands stay equal. Thus the SVG interpolates, and it does not switch frames:

```lean
/-- The days of the chart, and the count of each day. -/
def days : Array String := #["Mon", "Tue", "Wed", "Thu", "Fri"]
def counts : Array Float := #[12, 15, 9, 17, 14]

/-- The part of its height that a bar has at the time `t`. -/
def grown (t : Float) : Float :=
  let p := min 1 (t / 1.2)
  0.02 + 0.98 * (1 - (1 - p) ^ 3)

/-- The bars of a small chart at the time `t`. -/
def growing (t : Float) : Figure :=
  { title := "Growing bars", width := 360, height := 240, legend := false,
    panels := #[{
      x := { label := "day" },
      y := { label := "count", domain := some (0, 20) },
      series := #[.bars days
        #[("north", counts.map (· * grown t))]] }] }

/-- The growing bars, played once and held. -/
@[figure]
def growingBars : Animation :=
  { width := 360, height := 240, fps := 10, duration := 1.6, loops := 1,
    frame := fun t => (growing t).draw, text := Style.light.text,
    fontFamily := Style.light.fontFamily }
```

:::figure PILeanManual.Animations.growingBars (alt := "Five bars for Monday to Friday. In a little over a second, they grow from the baseline to 12, 15, 9, 17 and 14, then hold.") (width := "360px")
:::

# Video with Exact Frames
%%%
tag := "anim-video"
%%%

{name}`PILean.Animation.toMov` writes an animation as a QuickTime movie file (`.mov`).
{name}`PILean.FrameSeq.toMov` does the same for a frame sequence. PILean writes the file itself.
It uses no other program.

The video is exact:

* Each pixel of each frame is the pixel that the rasterizer made. The file keeps the pixels
  without loss.
* Each frame has its exact time. At 30 frames a second, each frame is 20 ticks of a clock that
  has 600 ticks a second.
* Each run gives the same bytes.

The parameter `codec` selects how the file keeps the frames ({name}`PILean.Video.Codec`):

* `animation` is the default. It is the Animation codec of QuickTime. It keeps runs of equal
  pixels. For each frame, it keeps only the lines that change.
* `png` keeps one PNG file for each frame.
* `raw` keeps the pixels with no compression, always with 32 bits for each pixel. The files
  are large. The width must be a multiple of 8. The writer refuses a different width.

Set `alpha := true` to keep transparency. The file then has 32 bits for each pixel. Without
`alpha`, each frame must be opaque, and the two codecs keep 24 bits for each pixel. The writer refuses a frame that is not opaque.

```lean
/-- The growing bars as a QuickTime movie. If the writer refuses the frames,
there are no bytes. -/
def growingBarsMov : ByteArray :=
  (growingBars.toMov (codec := .animation)).toOption.getD ByteArray.empty
```

{name}`PILean.Video.readMov` reads such a file back into a frame sequence.
{name}`PILean.Video.readMovFrames` gives the frames to a function one at a time.
{name}`PILean.Video.readMovInfo` gives the codec, the size, and the time of each frame.

These files are not yet tested in players. The program `ffmpeg` decodes all three kinds to the
exact frames. The video framework of macOS 26 reads the files, but it has no decoder for the
Animation codec or for PNG frames. It decodes the files with no compression, and it gives each
pixel back exactly. It does this only for a width that is a multiple of 8, and only for 32 bits.
These are the reasons for the two rules of `raw`.

## Two Files: The Exact Archive and the Player Copy

You can write each animation as two files:

* The *exact archive* is the QuickTime file of {name}`PILean.Animation.toMov`. It keeps each
  pixel exactly. Many players cannot show it.
* The *player copy* is the MP4 file of {name}`PILean.Animation.toMp4`. It is for players: the
  video framework of macOS decodes it. Its colors can differ from the exact colors by a small
  amount. It is not yet tested in players.

{name}`PILean.FrameSeq.toMp4` writes the player copy of a frame sequence.
{name}`PILean.Video.Mp4Writer` takes one frame at a time. PILean writes the file itself. It uses
no other program.

The player copy keeps the frames as H.264 video. Before it encodes a frame, the writer changes
each pixel from RGB to Y′CbCr with the matrix of ITU-R BT.709. The H.264 video keeps these
Y′CbCr values without loss. The change from RGB is the only loss. It uses integers only, so each
run gives the same bytes. After the change back to RGB, each color component is at most 1 level (of 255) from the exact value. The option
`range := .limited` uses the limited range (16 to 235); then the difference is at most 2 levels.

```lean
/-- The growing bars as an MP4 file. If the writer refuses the frames, there
are no bytes. -/
def growingBarsMp4 : ByteArray :=
  (growingBars.toMp4).toOption.getD ByteArray.empty
```

Each frame must be opaque. The writer refuses a frame with transparent pixels. Each side of a
frame must be 16880 pixels or less.

{name}`PILean.Video.readMp4` reads a player copy back into a frame sequence.
{name}`PILean.Video.readMp4Ycc` gives the decoded Y′CbCr samples. The tests use them to make sure
that the decoded samples are the encoded samples, without a change.

The video framework of macOS 26 decodes the player copy (this was measured; the tests do not
check it). With the full range, it gives each color component back within 2 levels of the exact
value. With the limited range, it gives each component back within 3 levels. It does not decode
a video in which a side is 48 pixels or less. A side of 49 pixels decodes. Use the exact archive
when you must keep each pixel. Use the player copy to show the animation.

# What Is Proved
%%%
tag := "anim-proved"
%%%

Frame `i` is the drawing at the exact time `i / fps`. {name}`PILean.Animation.exactTime_eq` and
{name}`PILean.Animation.time_eq_exactTime` say what the time is.
{name}`PILean.Animation.frameSeq_getElem` and {name}`PILean.Animation.frameTrees_getElem` say
that frame `i` of the raster frames (animated PNG, GIF) and of the animated SVG is the drawing at
that time.

Nothing is proved about the drawing function itself or about the number of frames.
{name}`PILean.Animation.frameCount` rounds the duration times the frame rate as floating-point
numbers, and this is tested. The encoders, the video writer among them, are tested, not
proved. PILean's readers read the
animations of the gallery back, and the ImageIO of macOS opens them. A headless browser checks
their animated SVGs ({ref "raster-anim-read"}[Animated PNG and GIF]).
