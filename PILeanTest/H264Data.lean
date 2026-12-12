/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILeanTest.VideoData

/-!
# Data for the H.264 tests

Clips of many sizes and kinds (flat colors with moving shapes, gradients, noise, long still
stretches), the encoder settings that force each macroblock type and prediction mode, and
`writeOracleFiles`, which writes the MP4 files with the Y′CbCr input of the encoder and the RGBA
frames beside them, for a comparison with other decoders outside the tests.
-/

namespace PILeanTest.H264Data

open PILean PILean.Anim PILeanTest.AnimData PILeanTest.VideoData

/-- A frame of an animation-like clip: a background with a soft vertical gradient, eight flat
swatches, a square that moves `step` pixels each frame, and a bar that grows. -/
def flatFrame (w h step i : Nat) : Image :=
  gen w h fun x y =>
    let sq := 2 + (step * i) % (max 1 w)
    if y * 4 < h && x * 2 < w && (x * 8 / max 1 w) % 2 == 0 then tone (x * 8 / max 1 w)
    else if sq ≤ x + 2 && x < sq + w / 5 && h / 3 ≤ y && y < h / 3 + h / 4 then ⟨230, 120, 20, 255⟩
    else if 3 * h / 4 ≤ y && y < 3 * h / 4 + 3 && x < (i + 1) * w / 12 then ⟨90, 200, 120, 255⟩
    else ⟨24, 32, (48 + y * 64 / max 1 h).toUInt8, 255⟩

/-- A frame of a gradient clip: smooth ramps of the three colours that shift each frame. -/
def gradientFrame (w h i : Nat) : Image :=
  gen w h fun x y =>
    ⟨((x * 255) / max 1 w + 3 * i).toUInt8, ((y * 255) / max 1 h).toUInt8,
      ((x + y + 5 * i) * 255 / max 1 (w + h)).toUInt8, 255⟩

/-- A clip of `n` frames. -/
def clip (w h n : Nat) (f : Nat → Image) (fps : Nat := 30) : FrameSeq :=
  { width := w, height := h, frames := (Array.range n).map f, delays := Array.replicate n (1, fps) }

/-- A clip of noise frames. -/
def noiseClip (w h n : Nat) (seed : Nat := 1) : FrameSeq :=
  clip w h n fun k => noise (k.toUInt32 + seed.toUInt32) w h

/-- A clip that holds still for long stretches: frames that repeat, then one change. -/
def stillClip (w h : Nat) : FrameSeq :=
  clip w h 40 fun k => flatFrame w h 6 (k / 13)

/-- A colour of noise at `(x, y)` from a seed, without a generator's state. -/
def hashColor (x y seed : Nat) : Rgba :=
  let h := (x * 73856093 + y * 19349663 + seed * 83492791) % 4294967291
  ⟨(h % 251).toUInt8, (h / 251 % 241).toUInt8, (h / 60491 % 239).toUInt8, 255⟩

/-- A smooth texture: ramps up and down along each line (a period of 64 pixels), so that the
motion search finds a displacement of it. -/
def rampColor (x y : Nat) : Rgba :=
  let t := x % 64
  let v := if t < 32 then 4 * t else 4 * (63 - t)
  ⟨v.toUInt8, (v / 2 + 2 * y).toUInt8, (255 - v).toUInt8, 255⟩

/-- A frame of a clip of 128 × 48 pixels in which a smooth texture (`rampColor`) moves 4 pixels
to the left each frame (with `smooth` false, a texture of noise), except in two macroblocks that hold still noise (column 0 of macroblock line 1 and
column 5 of lines 1 and 2): around them the skip vector of a still macroblock and the motion
vector predictor of a moving one differ (8.4.1.1). -/
def scrollFrame (smooth : Bool) (i : Nat) : Image :=
  gen 128 48 fun x y =>
    let still := (y / 16 == 1 && x / 16 == 0) || (y / 16 ≥ 1 && x / 16 == 5)
    if still then hashColor x y 99
    else if smooth then rampColor (x + 4 * i) y else hashColor (x + 4 * i) y 7

/-- The clips of the property tests: sizes of 1 × 1, odd sizes, sizes that are not multiples of
16, and one that is; flat, gradient, noise and still clips. -/
def clips : Array (String × FrameSeq) := #[
  ("one pixel", noiseClip 1 1 3),
  ("odd noise 7x5", noiseClip 7 5 3),
  ("column 1x33", noiseClip 1 33 2 5),
  ("row 35x1", noiseClip 35 1 2 9),
  ("flat 37x23", clip 37 23 5 (flatFrame 37 23 3)),
  ("flat 64x48", clip 64 48 6 (flatFrame 64 48 4)),
  ("gradient 50x34", clip 50 34 4 (gradientFrame 50 34)),
  ("noise 33x17", noiseClip 33 17 3 7),
  ("still 48x32", stillClip 48 32),
  ("scroll 128x48", clip 128 48 3 (scrollFrame true)),
  ("scroll noise 128x48", clip 128 48 3 (scrollFrame false))]

/-- Clips at sizes that Apple's framework decodes (each side 50 or more), for the measurements
of its decoder outside the tests: widths that are not multiples of 8 or 16 among them. -/
def playerClips : Array (String × FrameSeq) := #[
  ("noise 128x64", noiseClip 128 64 4 3),
  ("noise 101x77", noiseClip 101 77 3 11),
  ("flat 50x50", clip 50 50 6 (flatFrame 50 50 3)),
  ("flat 330x186", clip 330 186 8 (flatFrame 330 186 7)),
  ("gradient 642x362", clip 642 362 4 (gradientFrame 642 362)),
  ("flat 1280x720", clip 1280 720 4 (flatFrame 1280 720 8))]

/-- Settings that allow one `Intra_16x16` mode only (no other type but `I_PCM` where the mode
lacks its neighbours). -/
def onlyIntra16 (m : Nat) : Video.Mp4Options :=
  { keyInterval := 1, tools := { intra16 := [m], intra4 := [], pcm := false } }

/-- Settings that allow one `Intra_4x4` mode only (DC where it lacks its neighbours). -/
def onlyIntra4 (m : Nat) : Video.Mp4Options :=
  { keyInterval := 1, tools := { intra16 := [], intra4 := [m], pcm := false } }

/-- The settings of the tests: the default; `I_PCM` alone; each `Intra_16x16` and `Intra_4x4`
mode alone; intra only; P pictures without skipping; key frames every 3 frames; the limited
range. -/
def settings : Array (String × Video.Mp4Options) :=
  #[("default", ({} : Video.Mp4Options)),
    ("pcm", { tools := { intra16 := [], intra4 := [], inter := false, skip := false } }),
    ("intra only", { keyInterval := 1 }),
    ("inter without skip", { tools := { skip := false } }),
    ("inter only", { tools := { intra16 := [], intra4 := [], pcm := false } }),
    ("key every 3", { keyInterval := 3 }),
    ("limited range", { range := .limited })] ++
  (Array.range 4).map (fun m => (s!"intra16 mode {m}", onlyIntra16 m)) ++
  (Array.range 9).map (fun m => (s!"intra4 mode {m}", onlyIntra4 m))

/-- The Y′CbCr samples that the encoder codes for a frame, inside the frame: the Y′ plane, then
Cb, then Cr. -/
def yccOf (range : Video.H264.Range) (im : Image) : ByteArray :=
  let d := im.toRgbaData.getD ByteArray.empty
  (Video.H264.Picture.ofRgba (Video.H264.forwardMatrix range) d im.width im.height).crop im.width im.height

/-- A file name from a test name. -/
def fileName (s : String) : String := s.map fun c => if c.isAlphanum then c else '-'

/-- Writes, for each clip and setting, `NAME.mp4`, `NAME.yuv` (the encoder's Y′CbCr input, frame
after frame, each frame three planes), `NAME.rgba` (the RGBA frames) and a line of `list.txt`
(name, width, height, frames, range). -/
def writeOracleFiles (dir : System.FilePath) (player : Bool := false) : IO Unit := do
  IO.FS.createDirAll dir
  let mut list := ""
  let sets := if player then settings.filter (·.1 ∈ ["default", "limited range", "pcm"])
    else settings
  for (cn, s) in if player then playerClips else clips do
    for (sn, o) in sets do
      let name := fileName s!"{cn}-{sn}"
      let bytes ← IO.ofExcept ((s.toMp4 o).mapError (IO.userError s!"{name}: {·}"))
      IO.FS.writeBinFile (dir / s!"{name}.mp4") bytes
      IO.FS.writeBinFile (dir / s!"{name}.yuv")
        (s.frames.foldl (fun b im => b ++ yccOf o.range im) ByteArray.empty)
      IO.FS.writeBinFile (dir / s!"{name}.rgba")
        (s.frames.foldl (fun b im => b ++ im.data) ByteArray.empty)
      list := list ++ s!"{name} {s.width} {s.height} {s.frames.size} \
        {if o.range == .full then "full" else "limited"}\n"
  IO.FS.writeFile (dir / "list.txt") list

/-- Prints the time to encode each frame of a clip with the settings `o`, and the size of the
file. -/
def timeClip (name : String) (s : FrameSeq) (o : Video.Mp4Options := {}) : IO Unit := do
  let mut w ← IO.ofExcept ((Video.Mp4Writer.new s.width s.height o).mapError (IO.userError s!"{·}"))
  let mut line := s!"{name}:"
  let mut total := 0
  for (im, d) in s.frames.zip s.delays do
    let before := w.bytes
    let t0 ← IO.monoMsNow
    w ← IO.ofExcept ((w.push im d).mapError (IO.userError s!"{·}"))
    let dt := (← IO.monoMsNow) - t0
    total := total + dt
    line := line ++ s!" {dt}ms/{w.bytes - before}B"
  IO.println s!"{line}\n  total {total} ms, {w.bytes} bytes"

/-- Times the encoder on flat, gradient and noise frames at 1280 × 720. -/
def bench : IO Unit := do
  timeClip "flat 1280x720" (clip 1280 720 4 (flatFrame 1280 720 8))
  timeClip "gradient 1280x720" (clip 1280 720 2 (gradientFrame 1280 720))
  timeClip "noise 1280x720" (noiseClip 1280 720 2)

end PILeanTest.H264Data
