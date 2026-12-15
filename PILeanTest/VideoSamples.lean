/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.VideoData
import PILeanTest.Examples

/-!
# Video sample files and encoding times

`writeSamples` writes the sample files for a test by hand in players (the QuickTime exact
archives and the MP4 player copy of each clip), with a `README.txt` that lists them and has the
table to fill in. `bench` prints the time and the size of
a frame for the two codecs at 1280 × 720 and 1920 × 1080.

The clips:

* `flat`: 640 × 360, 30 frames a second, two seconds. Flat colors only: ten swatches, a square
  that moves, and a bar that grows. A variant with alpha has a transparent background and
  half-transparent swatches. Only this clip is also written with no compression (32 bits,
  with and without alpha).
* `wave`: the travelling wave of the gallery at 1280 × 720, 30 frames a second, two seconds.
* `detail`: 1920 × 1080, 60 frames a second, three seconds. Lines of one pixel, thin circles,
  a fan of thin lines, text from 9 to 40 pixels, patterns of single pixels; a line, a text label
  and a binary frame counter move over them.
-/

namespace PILeanTest.VideoSamples

open PILean PILean.Video PILean.Canvas PILeanTest.VideoData

/-- `dst` with the rows of `src` copied to `(x, y)`; both are RGBA, and `src` must fit. -/
def blit (dst src : Image) (x y : Nat) : Image := Id.run do
  if x + src.width > dst.width || y + src.height > dst.height then return dst
  let mut d := dst.data
  for sy in [0:src.height] do
    d := src.data.copySlice (sy * src.width * 4) d (((y + sy) * dst.width + x) * 4) (src.width * 4)
  return { dst with data := d }

/-- The swatches of the flat clip. -/
def swatches : Array Rgba :=
  #[⟨255, 0, 0, 255⟩, ⟨0, 255, 0, 255⟩, ⟨0, 0, 255, 255⟩, ⟨0, 255, 255, 255⟩,
    ⟨255, 0, 255, 255⟩, ⟨255, 255, 0, 255⟩, ⟨255, 255, 255, 255⟩, ⟨0, 0, 0, 255⟩,
    ⟨128, 128, 128, 255⟩, ⟨64, 64, 64, 255⟩]

/-- Frame `i` of the flat clip at `w × h` pixels (the clip is drawn for 640 × 360 and scaled by
whole pixels). With `alpha`, the background is transparent and the swatches are half
transparent. -/
def flatFrame (alpha : Bool) (w h i : Nat) : Image :=
  let k := max 1 (w / 640)
  let bg : Rgba := if alpha then ⟨0, 0, 0, 0⟩ else ⟨24, 32, 48, 255⟩
  gen w h fun px py =>
    let x := px / k
    let y := py / k
    if 40 ≤ y && y < 120 && 40 ≤ x && x < 600 && (x - 40) % 56 < 48 then
      let c := swatches.getD ((x - 40) / 56) bg
      if alpha then { c with a := 128 } else c
    else if 180 ≤ y && y < 260 && 8 * i + 40 ≤ x && x < 8 * i + 120 then ⟨230, 120, 20, 255⟩
    else if 300 ≤ y && y < 320 && 40 ≤ x && x < 40 + (i + 1) * 560 / 60 then
      ⟨90, 200, 120, 255⟩
    else bg

/-- The travelling wave of the gallery at 1280 × 720. -/
def wave720 : Animation :=
  { Examples.Animations.wave with
    width := 1280, height := 720
    frame := fun t =>
      ({ Examples.Animations.waveFigure t with width := 1280, height := 720 }).draw }

/-- The ink of the detail clip. -/
def ink : Rgba := ⟨20, 20, 30, 255⟩

/-- The still part of the detail clip. -/
def detailBackground : Image :=
  let white : Rgba := ⟨255, 255, 255, 255⟩
  let hair : Line := { ink := ⟨120, 130, 150, 255⟩, width := 1 }
  let seg := fun (a b : Point) (l : Line) =>
    Shape.path ((Outline.empty.moveTo a).lineTo b) none (some l)
  let grid := (Array.range 31).map (fun k => seg ⟨60 * k.toFloat + 60.5, 0⟩
      ⟨60 * k.toFloat + 60.5, 1080⟩ hair) ++
    (Array.range 17).map fun k =>
      seg ⟨0, 60 * k.toFloat + 60.5⟩ ⟨1920, 60 * k.toFloat + 60.5⟩ hair
  let c : Point := ⟨1440, 560⟩
  let fan := (Array.range 72).map fun k =>
    let t := k.toFloat * 3.141592653589793 / 36
    seg ⟨c.x + 40 * t.cos, c.y + 40 * t.sin⟩ ⟨c.x + 380 * t.cos, c.y + 380 * t.sin⟩
      { ink := ink, width := 0.75 }
  let rings := (Array.range 12).map fun k =>
    Shape.path (circle c (30 * k.toFloat + 25)) none
      (some { ink := ⟨0, 90, 160, 255⟩, width := 0.75 })
  let sample :=
    "Exact frames, written in Lean: the quick brown fox jumps over the lazy dog 0123456789"
  let sizes : Array Float := #[9, 10, 11, 12, 13, 14, 16, 18, 20, 24, 28, 32, 40]
  let texts := Id.run do
    let mut out : Array Shape := #[]
    let mut y : Float := 110
    for s in sizes do
      out := out.push (.text sample ⟨80, y⟩ s ink)
      y := y + s * 1.6 + 6
    return out
  let drawn := (Shape.group (grid ++ fan ++ rings ++ texts)).toImage 1920 1080 TextEngine.lettering
    white .srgb
  let checker := gen 120 120 fun x y => if (x + y) % 2 == 0 then ink else white
  let stripes := gen 120 120 fun x _ =>
    if x % 2 == 0 then ⟨200, 0, 0, 255⟩ else ⟨0, 0, 200, 255⟩
  let rows := gen 120 120 fun _ y => if y % 2 == 0 then ink else white
  blit (blit (blit drawn checker 90 760) stripes 250 760) rows 410 760

/-- The label that moves in the detail clip. -/
def detailLabel : Image :=
  (Shape.text "frame-exact video" ⟨10, 44⟩ 44 ⟨160, 30, 30, 255⟩).toImage 520 60
    TextEngine.lettering ⟨255, 255, 255, 255⟩ .srgb

/-- Frame `i` of the detail clip: the background with the label, the moving line and the frame
number in binary (eight squares, the highest bit on the left). -/
def detailFrame (bg label : Image) (i : Nat) : Image := Id.run do
  let mut f := blit bg label (100 + 6 * i) 960
  f := blit f (Image.new .rgba 2 1076 ⟨220, 0, 0, 255⟩) (60 + 10 * i) 2
  for k in [0:8] do
    let on := (i >>> (7 - k)) % 2 == 1
    let square := Image.new .rgba 24 24 (if on then ink else ⟨215, 220, 230, 255⟩)
    f := blit f square (1600 + 30 * k) 14
  return f

/-- A line of the list of sample files. -/
structure Entry where
  /-- The file name. -/
  file : String
  /-- The codec and the depth. -/
  codec : String
  /-- Width. -/
  width : Nat
  /-- Height. -/
  height : Nat
  /-- The number of frames. -/
  frames : Nat
  /-- Frames a second. -/
  fps : Nat
  /-- The size of the file. -/
  bytes : Nat
  /-- The time to encode all frames, in milliseconds (drawing not counted). -/
  encodeMs : Nat

/-- Writes one clip as `dir/name-SUFFIX.mov` for each variant (suffix, codec, alpha), one frame
at a time. With `raw`, the RGBA samples of all frames are written to `raw/name.rgba` too. -/
def writeClip (dir : System.FilePath) (raw : Option System.FilePath) (name : String)
    (w h n fps : Nat) (frame : Nat → Image) (variants : Array (String × Codec × Bool)) :
    IO (Array Entry) := do
  let mut out : Array Entry := #[]
  let mut dump := raw
  for (suffix, codec, alpha) in variants do
    let handle ← dump.mapM fun r => IO.FS.Handle.mk (r / s!"{name}.rgba") .write
    dump := none
    let mut wr ← IO.ofExcept ((Writer.new w h codec alpha).mapError (IO.userError s!"{·}"))
    let mut ms := 0
    for i in [0:n] do
      let im ← IO.lazyPure fun _ => frame i
      if let some hd := handle then hd.write im.data
      let t0 ← IO.monoMsNow
      wr ← IO.ofExcept ((wr.push im (1, fps)).mapError (IO.userError s!"{·}"))
      ms := ms + ((← IO.monoMsNow) - t0)
    let bytes ← IO.ofExcept (wr.finish.mapError (IO.userError s!"{·}"))
    let file := s!"{name}-{suffix}.mov"
    IO.FS.writeBinFile (dir / file) bytes
    IO.println s!"{file}: {bytes.size} bytes, {n} frames, encoded in {ms} ms"
    out := out.push
      { file, codec := s!"{codec.compressor}, {codec.depth alpha} bits", width := w,
        height := h, frames := n, fps, bytes := bytes.size, encodeMs := ms }
  return out

/-- Writes the player copy of one clip as `dir/name-player.mp4` (lossless H.264, Y′CbCr 4:4:4),
one frame at a time. -/
def writePlayerCopy (dir : System.FilePath) (name : String) (w h n fps : Nat)
    (frame : Nat → Image) : IO Entry := do
  let mut wr ← IO.ofExcept ((Mp4Writer.new w h).mapError (IO.userError s!"{·}"))
  let mut ms := 0
  for i in [0:n] do
    let im ← IO.lazyPure fun _ => frame i
    let t0 ← IO.monoMsNow
    wr ← IO.ofExcept ((wr.push im (1, fps)).mapError (IO.userError s!"{·}"))
    ms := ms + ((← IO.monoMsNow) - t0)
  let bytes ← IO.ofExcept (wr.finish.mapError (IO.userError s!"{·}"))
  let file := s!"{name}-player.mp4"
  IO.FS.writeBinFile (dir / file) bytes
  IO.println s!"{file}: {bytes.size} bytes, {n} frames, encoded in {ms} ms"
  return { file, codec := "H.264 lossless, Y'CbCr 4:4:4 (BT.709, full range)", width := w
           height := h, frames := n, fps, bytes := bytes.size, encodeMs := ms }

/-- The players of the test by hand. -/
def players : List String :=
  ["QuickTime Player", "Quick Look", "Safari", "Keynote", "VLC", "PowerPoint", "Chrome", "Firefox"]

/-- The text of `README.txt`; with `reference`, a pointer to the folder `reference-not-pilean`. -/
def readme (entries : Array Entry) (reference : Bool := false) : String := Id.run do
  let mut t := "PILean video samples\n====================\n\n\
    Video files written by PILean's own writers, in Lean, with no other tool. Each clip comes\n\
    as an exact archive (QuickTime .mov) and as a player copy (.mp4).\n\n\
    Exact archive: every frame is stored without loss. The sample types: Apple's Animation\n\
    codec (run-length codes, 'rle '), one PNG file for each frame ('png '), and pixels with no\n\
    compression ('raw ', always 32 bits; large files, so only the flat clip has it). The pixels\n\
    are sRGB. The files with 32 bits have straight alpha; in flat-640x360-30fps-raw.mov every\n\
    alpha value is 255.\n\n\
    Player copy (*-player.mp4): H.264 coded without loss (High 4:4:4 Predictive) of the frames\n\
    converted to Y'CbCr of ITU-R BT.709, full range. The H.264 coding is lossless in Y'CbCr;\n\
    the conversion is the only loss: each color component is within 1 level of 255 after the\n\
    inverse conversion. So a player copy is not exact in RGB.\n\n\
    Measured before this test: the video decoder of macOS 26 (AVFoundation) reads the\n\
    container of every file here, but it has no decoder for the Animation codec or for PNG\n\
    samples. Expect QuickTime Player, Quick Look, Safari and Keynote to refuse those files.\n\
    It decodes the two 'raw ' files and returns every pixel exactly, and it decodes the player\n\
    copies (on test clips) with each color component within 2 levels of 255 (3 with the\n\
    limited range, which these files do not use); it gives no frame of a player copy with a\n\
    side of 48 pixels or less. Whether PowerPoint (Windows) and Chrome play this H.264\n\
    profile (High 4:4:4 Predictive) is not known: it was not checked. ffmpeg decodes\n\
    every file here with no warning (the .mov files to the exact frames; on PILean's test clips\n\
    it decoded the .mp4 files to the exact Y'CbCr samples), so players built on it (VLC) should\n\
    show them all.\n\n\
    Files\n-----\n\n"
  for e in entries do
    t := t ++ s!"{e.file}\n    codec: {e.codec}; size: {e.width} x {e.height}; frames: {e.frames}; \
      duration: {e.frames / e.fps} s at {e.fps} frames a second; bytes: {e.bytes}\n"
  t := t ++ "\nWhat the clips show\n-------------------\n\n\
    flat:   ten swatches (red, green, blue, cyan, magenta, yellow, white, black, gray 128,\n\
    \x20       gray 64), an orange square that moves 8 pixels each frame, a green bar that grows.\n\
    \x20       Background (24, 32, 48). The argb file has a transparent background and swatches\n\
    \x20       with alpha 128.\n\
    wave:   the travelling wave of the gallery; every frame changes most of the plot.\n\
    detail: lines of one pixel, thin circles and a fan of thin lines, text from 9 to 40 pixels,\n\
    \x20       three patches of single-pixel patterns; a red line moves 10 pixels each frame, a\n\
    \x20       label moves 6 pixels each frame, and eight squares at the top right show the frame\n\
    \x20       number in binary (0 to 179).\n\n\
    Test by hand\n------------\n\n\
    For each file and each player, write three answers: opens (yes / no), plays smoothly\n\
    (yes / no), exact colours by eye (yes / no; compare the swatches of the flat clip, and look\n\
    for a colour shift or a blur of the one-pixel patterns in the detail clip). For a player\n\
    copy (.mp4), the third answer is: the same as the exact archive by eye (yes / no).\n\n"
  for e in entries do
    t := t ++ s!"{e.file}\n"
    let third := if e.file.endsWith ".mp4" then "same as the exact archive by eye"
      else "exact colours"
    for p in players do
      t := t ++ s!"    {p}:{"".pushn ' ' (18 - p.length)}opens [   ]  plays smoothly [   ]  \
        {third} [   ]\n"
    t := t ++ "\n"
  if reference then
    t := t ++ "Files that PILean did not write\n-------------------------------\n\n\
      The folder reference-not-pilean/ holds files that other tools made, for comparison;\n\
      its own README.txt says what they are.\n"
  return t

/-- Writes the sample files and `README.txt` to `dir`. With `raw`, the RGBA samples of the
frames of each clip are written to that directory, for a comparison with another decoder. -/
def writeSamples (dir : System.FilePath) (raw : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll dir
  if let some r := raw then IO.FS.createDirAll r
  let both : Array (String × Codec × Bool) :=
    #[("animation", .animation, false), ("png", .png, false)]
  let mut es ← writeClip dir raw "flat-640x360-30fps" 640 360 60 30 (flatFrame false 640 360)
    (both.push ("raw", .raw, false))
  es := es.push (← writePlayerCopy dir "flat-640x360-30fps" 640 360 60 30 (flatFrame false 640 360))
  es := es ++ (← writeClip dir raw "flat-640x360-30fps-argb" 640 360 60 30
    (flatFrame true 640 360) #[("animation", .animation, true), ("raw", .raw, true)])
  es := es ++ (← writeClip dir raw "wave-1280x720-30fps" 1280 720 wave720.frameCount 30
    wave720.image both)
  es := es.push (← writePlayerCopy dir "wave-1280x720-30fps" 1280 720 wave720.frameCount 30
    wave720.image)
  let bg ← IO.lazyPure fun _ => detailBackground
  let label ← IO.lazyPure fun _ => detailLabel
  es := es ++ (← writeClip dir raw "detail-1920x1080-60fps" 1920 1080 180 60
    (detailFrame bg label) both)
  es := es.push (← writePlayerCopy dir "detail-1920x1080-60fps" 1920 1080 180 60
    (detailFrame bg label))
  IO.FS.writeFile (dir / "README.txt")
    (readme es (← (dir / "reference-not-pilean").isDir))

/-- Prints the time and the size of a frame for both codecs at 1280 × 720 and 1920 × 1080: a
flat-color animation (a key frame, then differences), and frames of noise, where every pixel
changes and no two neighbors are equal. Drawing the frames is not counted. -/
def bench : IO Unit := do
  let load ← try (IO.Process.output { cmd := "sysctl", args := #["-n", "vm.loadavg"] })
    catch _ => pure { exitCode := 1, stdout := "", stderr := "" }
  IO.println s!"video encoding, milliseconds and bytes for each frame (load \
    {load.stdout.trimAscii}):"
  for (w, h) in [(1280, 720), (1920, 1080)] do
    let flat ← IO.lazyPure fun _ => (Array.range 5).map (flatFrame false w h)
    let noisy ← IO.lazyPure fun _ => (Array.range 3).map fun k => noise (k.toUInt32 + 1) w h
    for (nm, frames) in [("flat colors", flat), ("noise", noisy)] do
      for (cn, codec) in [("Animation", Codec.animation), ("PNG", Codec.png),
          ("no compression", Codec.raw)] do
        let mut wr ← IO.ofExcept ((Writer.new w h codec).mapError (IO.userError s!"{·}"))
        let mut line := s!"  {w} x {h}, {nm}, {cn}:"
        for f in frames do
          let before := wr.bytes
          let t0 ← IO.monoMsNow
          wr ← IO.ofExcept ((wr.push f (1, 30)).mapError (IO.userError s!"{·}"))
          line := line ++ s!" {(← IO.monoMsNow) - t0} ms {wr.bytes - before} B"
            ++ (if wr.keys.back? == some true then " (key);" else ";")
        IO.println line

/-- Writes 200 frames of noise of 1920 × 1080 pixels as a QuickTime file to `out`, with the
Animation codec or (`raw`) with no compression at 32 bits, and prints the size of the file. Run
under `/usr/bin/time -l`, it shows the peak memory of the writer for a file of more than 1 GB. -/
def memoryRun (raw : Bool) (out : System.FilePath) : IO Unit := do
  let mut wr ← IO.ofExcept ((Writer.new 1920 1080 (if raw then .raw else .animation) raw).mapError
    (IO.userError s!"{·}"))
  for i in [0:200] do
    let im ← IO.lazyPure fun _ => noise (i.toUInt32 + 1) 1920 1080 raw
    wr ← IO.ofExcept ((wr.push im (1, 60)).mapError (IO.userError s!"{·}"))
  let bytes ← IO.ofExcept (wr.finish.mapError (IO.userError s!"{·}"))
  IO.FS.writeBinFile out bytes
  IO.println s!"{bytes.size} bytes"

/-- Writes the player copy of the detail clip (180 frames of 1920 × 1080) to `out`, and prints the
size of the file. Run under `/usr/bin/time -l`, it shows the peak memory of the MP4 writer. -/
def memoryMp4 (out : System.FilePath) : IO Unit := do
  let bg ← IO.lazyPure fun _ => detailBackground
  let label ← IO.lazyPure fun _ => detailLabel
  let e ← writePlayerCopy (out.parent.getD ".") (out.fileStem.getD "detail") 1920 1080 180 60
    (detailFrame bg label)
  IO.println s!"{e.bytes} bytes"

end PILeanTest.VideoSamples
