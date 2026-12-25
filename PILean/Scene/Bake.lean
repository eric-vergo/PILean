/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Apng
import PILean.Anim.Gif
import PILean.Picture.Render
import PILean.Raster.Redraw
import PILean.Scene.Semantics

/-!
# Baked frames of a scene

The frames of a scene as images, and the files made of them: GIF, animated PNG and a sequence of
PNG files. Frame `i` is the drawing of the picture at the time `i / fps` (`Scene.frame'`,
`Scene.frameTimes`) by the picture core's renderer. The last frame of a scene without a loop is its
last picture, `s.at s.dur`: the file ends on it, `1 / fps` seconds long.

## Refusal

A scene with a problem (`Scene.check`) is not written, and neither is a scene of which a frame
has a drawing error. The message says which. A writer into a folder (`writePngs`, `writeSlides`)
puts its files there only after the last one is drawn (`writeSequence`), so a scene that is refused
leaves the files of the folder as they were.

## Two ways to draw, one result

`Plan.frame` is the plain draw: the picture of one time is resolved and drawn whole. It defines
the output. `Plan.foldFrames`, which every writer uses, gives the same images and does less work:

* a picture equal to the picture before it gives the same image, with no draw;
* else only the part of the page that changed is drawn (`Raster.Redraw.render`);
* runs of frames are drawn in parallel (`BakeOptions.workers` tasks of `BakeOptions.chunk` frames
  each). The draws are functions, so the result does not depend on the number of tasks.

The tests compare `Plan.foldFrames` with `Plan.frame` byte for byte (`PILeanTest.SceneOutput`).

## The seam of a loop

Under `Scene.Seam.crossfade d` the cycle is `d` seconds longer than the play. In the first half of
the seam the last picture fades out, and in the second half the first one fades in, each linearly
in time; at the middle the page is empty. A frame of the seam is the picture blended with the empty
page (the color of the page, or clear without `BakeOptions.background`) on the 8-bit sRGB samples
(premultiplied by alpha), as a browser blends by opacity. The web writer fades in the same way.

A GIF or an animated PNG of a scene without a loop plays once, and one of a scene with a loop
repeats. The video files store no loop count: a player loops them or not, as its user chooses.

## Bounds

* `BakeOptions.maxFrames` (18000 by default, never more than 65535): the number of frames.
* `BakeOptions.maxPixels` (2²⁴): the pixels of one frame.
* `BakeOptions.maxBytes` (2³¹): the bytes of the frames that are held at one time by `toFrames`,
  `toGif`, `toApng` and `toPngs`. A run of equal frames is held once. The GIF writer also holds
  one byte per pixel of each frame that differs from the one before, and the file.
* `writePngs`, `toMov` and `toMp4` hold no finished frames beyond those of the tasks that are
  running: at most `windowBytes` (2²⁹) of them, or one frame if one is larger. A task draws fewer
  than `BakeOptions.chunk` frames, and fewer tasks run, when the frames are large.

These numbers count finished images, of 4 bytes a pixel. While it draws, each task holds in addition
its canvases, of 8 bytes a pixel each: one for the frame, and one for each translucent group that
the shape being drawn is nested in.

## Main definitions

* `Scene.BakeOptions`, `Scene.Plan`, `Scene.plan`.
* `Scene.Plan.frame`: the plain draw of frame `i`. `Scene.Plan.foldFrames`: every frame in turn.
* `Scene.toFrames`, `Scene.toGif`, `Scene.toApng`, `Scene.toPngs`, `Scene.writePngs`.
* `Scene.writeSequence`: numbered files put into a folder together.
-/

namespace PILean.Scene

open PILean PILean.Picture PILean.Raster

/-- How the frames of a scene are drawn and bounded. -/
structure BakeOptions where
  /-- The theme. -/
  theme : Picture.Theme := .light
  /-- The text engine that shapes and measures the texts. -/
  engine : TextEngine := .tex
  /-- True if the page is painted in the color of the page of the theme; else the frames are
  clear where nothing is drawn. -/
  background : Bool := true
  /-- Image pixels to a pixel of the canvas. A scene of the width 960 (points) is 1280 pixels
  wide at 1. The frames of a film and the stills of its slides have this size; the PNG file of a
  picture has `Canvas.pngScale` pixels to a pixel of the canvas. -/
  scale : Nat := 1
  /-- Frames per second; `none` is `Scene.fps`. -/
  fps : Option Nat := none
  /-- The most frames. -/
  maxFrames : Nat := 18000
  /-- The most pixels of one frame. -/
  maxPixels : Nat := 1 <<< 24
  /-- The most bytes of frames held at one time by the writers that hold them. -/
  maxBytes : Nat := 1 <<< 31
  /-- The number of threads that draw at one time. -/
  workers : Nat := 8
  /-- The most consecutive frames that one task draws. -/
  chunk : Nat := 8

/-- The largest frame rate of a baked output. -/
def maxFps : Nat := 240

/-- The bytes of the frames that the tasks of `foldFrames` draw ahead of the writer. -/
def windowBytes : Nat := 1 <<< 29

/-- The text of a problem of a scene. -/
def problemText (p : Problem) : String := (reprStr p).replace "PILean.Scene.Problem." ""

/-- Nothing for a scene without a problem (`Scene.check`); else the reason it is not written. -/
def refusal {K : Type} [Scalar K] [DecidableEq K] (s : Scene K) : Except String Unit :=
  match s.check with
  | [] => .ok ()
  | ps =>
    let more := if ps.length > 8 then s!"; and {ps.length - 8} more" else ""
    .error ("the scene is not written: " ++ "; ".intercalate ((ps.take 8).map problemText) ++ more)

/-- The drawing of one picture of a scene; its errors when it has one. -/
def drawingOf {K : Type} [Scalar K] [Approx K] (opts : BakeOptions) (pic : Picture K) :
    Except String Drawing := do
  let d := pic.drawing { theme := opts.theme, engine := opts.engine, background := opts.background }
  d.check
  return d

/-- A scene ready to be drawn: its frame rate, number of frames and size. -/
structure Plan (K : Type) where
  /-- The scene. -/
  scene : Scene K
  /-- The options. -/
  opts : BakeOptions
  /-- Frames per second. -/
  fps : Nat
  /-- The number of frames. -/
  count : Nat
  /-- The width of every frame in pixels. -/
  width : Nat
  /-- The height of every frame in pixels. -/
  height : Nat

/-- The plan of the scene: the refusals, and the size of its frames, which is the size of its
first picture. -/
def plan {K : Type} [Scalar K] [Approx K] [DecidableEq K] (s : Scene K) (opts : BakeOptions := {}) :
    Except String (Plan K) := do
  refusal s
  let fps := opts.fps.getD s.fps
  if fps == 0 || fps > maxFps then
    throw s!"the frame rate {fps} is not from 1 to {maxFps}"
  let count := s.frameCount fps
  let most := min opts.maxFrames 65535
  if count > most then throw s!"the scene has {count} frames, more than {most}"
  let d ← drawingOf opts (s.at 0)
  let (width, height) := Picture.Impl.imageSize d opts.scale
  if width == 0 || height == 0 then throw "the frames have no pixels"
  if width > 65535 || height > 65535 || width * height > opts.maxPixels then
    throw s!"a frame of {width} by {height} pixels is larger than {opts.maxPixels} pixels or has \
      a side above 65535"
  return { scene := s, opts, fps, count, width, height }

namespace Plan

variable {K : Type} [Scalar K] [Approx K] (p : Plan K)

/-- The time of frame `i`: `i / fps`. -/
def time (_p : Plan K) (i : Nat) : Rat := (i : Rat) / (max _p.fps 1 : Nat)

/-- The duration of one frame, as `(numerator, denominator)` seconds. -/
def delay : Nat × Nat := (1, max p.fps 1)

/-- The number of plays of a file of the scene: 1 without a loop, 0 (for ever) with one. -/
def loops : Nat := if p.scene.loop.isSome then 0 else 1

/-- The nodes of the image of a picture, in the pixels of the frames. -/
def nodes (pic : Picture K) : Except String (Array Svg.Node) := do
  let d ← drawingOf p.opts pic
  let (w, h) := Picture.Impl.imageSize d p.opts.scale
  if w + 1 < p.width || p.width + 1 < w || h + 1 < p.height || p.height + 1 < h then
    throw s!"a frame of {w} by {h} pixels, and the first frame is {p.width} by {p.height}"
  return Picture.Impl.imageNodes d p.opts.scale

/-- The image of a picture of the scene, drawn whole. -/
def imageOf (pic : Picture K) : Except String Image := do
  return Redraw.render (Redraw.blank p.width p.height) (← p.nodes pic)

/-- The fraction `q` of the way through the seam at the time `t`, for a time after the end of the
play of a scene with a crossfade. -/
def seamAt (t : Rat) : Option Rat :=
  match p.scene.loop with
  | some (.crossfade d) =>
    if 0 < d && p.scene.dur < t then some (min 1 ((t - p.scene.dur) / d)) else none
  | _ => none

/-- Two RGBA images of one size blended: `1 - q` of `a` and `q` of `b`, on the samples
premultiplied by their alpha, each rounded to the nearest. -/
def blend (a b : Image) (q : Rat) : Image := Id.run do
  let n := q.num.toNat
  let m := q.den
  let mut out := a.data
  for i in [0:a.data.size / 4] do
    let k := 4 * i
    let wa := (Png.byteAt a.data (k + 3)).toNat * (m - n)
    let wb := (Png.byteAt b.data (k + 3)).toNat * n
    let w := wa + wb
    for c in [0:3] do
      let v := if w == 0 then 0 else
        ((Png.byteAt a.data (k + c)).toNat * wa + (Png.byteAt b.data (k + c)).toNat * wb +
          w / 2) / w
      out := out.set! (k + c) v.toUInt8
    out := out.set! (k + 3) ((w + m / 2) / m).toUInt8
  return { a with data := out }

/-- The images that the seam of a crossfade is made of. -/
structure Ends where
  /-- The last picture. -/
  last : Image
  /-- The empty page. -/
  page : Image
  /-- The first picture. -/
  first : Image

/-- The images of the ends of the scene, and of its page with nothing on it. -/
def ends : Except String Ends := do
  let first := p.scene.at 0
  return { last := ← p.imageOf (p.scene.at p.scene.dur)
           page := ← p.imageOf { first with elems := [] }
           first := ← p.imageOf first }

/-- The image at the fraction `q` of the seam: the last picture fades out until `1 / 2`, and the
first one fades in from there. -/
def Ends.at (e : Ends) (q : Rat) : Image :=
  if q ≤ 1 / 2 then blend e.last e.page (2 * q) else blend e.page e.first (2 * q - 1)

/-- The plain draw of frame `i`: the picture at the time `i / fps`, drawn whole; in the seam of a
crossfade, the last or the first picture faded (`Ends.at`). This is the definition of the output;
`foldFrames` gives the same image. -/
def frame (i : Nat) : Except String Image := do
  let t := p.time i
  match p.seamAt t with
  | some q => return (← p.ends).at q
  | none => p.imageOf (p.scene.at t)

/-- The frames from `lo` up to but not including `hi`, each drawn from the one before it.
`ends` are the images of the seam, for a scene with a crossfade. -/
def run [DecidableEq K] (prepared : Prepared K) (ends : Option Ends) (lo hi : Nat) :
    Except String (Array Image) := do
  let ground := Redraw.blank p.width p.height
  let dur := p.scene.dur
  let mut out := Array.emptyWithCapacity (hi - lo)
  let mut before : Option (Picture K × Array Svg.Node × Image) := none
  for i in [lo:hi] do
    let t := p.time i
    match p.seamAt t, ends with
    | some q, some e => out := out.push (e.at q)
    | _, _ =>
      let pic := p.scene.pictureOf
        (prepared.stateAt p.scene.frame (max 0 (min t dur)))
      match before with
      | some (pic₀, nodes₀, im₀) =>
        if pic = pic₀ then out := out.push im₀
        else
          let nodes ← p.nodes pic
          let im := Redraw.render ground nodes (some (nodes₀, im₀))
          out := out.push im
          before := some (pic, nodes, im)
      | none =>
        let nodes ← p.nodes pic
        let im := Redraw.render ground nodes
        out := out.push im
        before := some (pic, nodes, im)
  return out

/-- The bytes of the image of one frame. -/
def frameBytes : Nat := p.width * p.height * 4

/-- The number of consecutive frames that one task draws: `BakeOptions.chunk`, and fewer when their
images would be larger than `windowBytes`. -/
def chunk : Nat := max 1 (min p.opts.chunk (windowBytes / max 1 p.frameBytes))

/-- The number of tasks that draw at one time: `BakeOptions.workers`, and fewer when their
images would be larger than `windowBytes`. -/
def window : Nat :=
  max 1 (min p.opts.workers (windowBytes / (p.chunk * max 1 p.frameBytes)))

/-- `f` applied to every frame in order, from `init`. Each image is the image of `frame i`. The
tasks draw a window of frames ahead, so the frames are never all in memory. -/
def foldFrames [DecidableEq K] {m : Type → Type} [Monad m] [MonadExceptOf String m] {σ : Type}
    (init : σ) (f : σ → Nat → Image → m σ) : m σ := do
  let prepared := p.scene.prepare
  let chunk := p.chunk
  let width := p.window
  let ends : Option Ends ← match p.scene.loop with
    | some (.crossfade _) =>
      match p.ends with
      | .ok e => pure (some e)
      | .error e => throw e
    | _ => pure none
  let mut st := init
  let mut i := 0
  for batch in [0:(p.count + width * chunk - 1) / (width * chunk)] do
    let start := batch * width * chunk
    let tasks := (List.range width).filterMap fun k =>
      let lo := start + k * chunk
      if lo < p.count then
        -- A thread of its own: tasks spawned together on the shared pool can all go to one
        -- worker that is idle at that moment.
        some (Task.spawn (prio := .dedicated) fun _ =>
          p.run prepared ends lo (min p.count (lo + chunk)))
      else none
    for task in tasks do
      match task.get with
      | .error e => throw e
      | .ok images =>
        for im in images do
          st ← f st i im
          i := i + 1
  return st

/-- The frames as runs of equal neighbors: each image once, with the number of frames that it
lasts. The result is an error when the images together have more than `BakeOptions.maxBytes`
bytes. -/
def runs [DecidableEq K] : Except String (Array (Image × Nat)) := do
  let (out, _) ← p.foldFrames (m := Except String) ((#[] : Array (Image × Nat)), 0)
    fun (out, bytes) _ im => do
      match out.back? with
      | some (last, n) =>
        if last.data == im.data then return (out.pop.push (last, n + 1), bytes)
      | none => pure ()
      let bytes := bytes + im.data.size
      if bytes > p.opts.maxBytes then
        throw s!"the frames have more than {p.opts.maxBytes} bytes: draw fewer or smaller frames, \
          or write a video or a PNG sequence, which do not hold them"
      return (out.push (im, 1), bytes)
  return out

/-- A frame sequence with one frame for each run of equal frames. -/
def mergedSeq [DecidableEq K] : Except String FrameSeq := do
  let rs ← p.runs
  return { width := p.width, height := p.height, frames := rs.map (·.1)
           delays := rs.map fun (_, n) => Anim.reduceFrac n (max p.fps 1), loops := p.loops }

end Plan

variable {K : Type} [Scalar K] [Approx K] [DecidableEq K] (s : Scene K)

/-- The frames of the scene as a frame sequence: one frame for each time of `Scene.frameTimes`,
each shown for `1 / fps` seconds. Equal neighbors share one image. -/
def toFrames (opts : BakeOptions := {}) : Except String FrameSeq := do
  let p ← s.plan opts
  let rs ← p.runs
  let frames := rs.foldl (fun acc (im, n) => n.fold (fun _ _ acc => acc.push im) acc) #[]
  return { width := p.width, height := p.height, frames
           delays := Array.replicate frames.size p.delay, loops := p.loops }

/-- The scene as a GIF (with Floyd–Steinberg dithering when `dither`): see `FrameSeq.toGif` for
the palette of at most 256 colors. A run of equal frames is one frame of the file. The frame rate
must be at most 50, since a GIF holds delays in centiseconds and browsers do not show a frame for
less than two: a faster file would play slowly. -/
def toGif (opts : BakeOptions := {}) (dither : Bool := false) : Except String ByteArray := do
  let p ← s.plan opts
  if p.fps > 50 then
    throw s!"a GIF of {p.fps} frames per second plays slowly: set `fps` to 50 or less"
  match (← p.mergedSeq).toGif dither with
  | .ok b => return b
  | .error e => throw e.toString

/-- The scene as an animated PNG (zlib level `level`), with every pixel of every frame. -/
def toApng (opts : BakeOptions := {}) (level : Nat := 6) : Except String ByteArray := do
  let p ← s.plan opts
  match (← p.mergedSeq).toApng level with
  | .ok b => return b
  | .error e => throw e.toString

/-- The bytes of the PNG file of an image. -/
def pngOf (im : Image) : Except String ByteArray :=
  match im.writePng with
  | .ok b => .ok b
  | .error e => .error s!"{e}"

/-- The PNG files of the frames, one for each time of `Scene.frameTimes`. Equal neighbors share
their bytes. The files held are bounded by `BakeOptions.maxBytes`. -/
def toPngs (opts : BakeOptions := {}) : Except String (Array ByteArray) := do
  let p ← s.plan opts
  let rs ← p.runs
  let (out, _) ← rs.foldlM (m := Except String) (init := ((#[] : Array ByteArray), 0))
    fun (out, bytes) (im, n) => do
      let file ← pngOf im
      let bytes := bytes + file.size
      if bytes > opts.maxBytes then throw s!"the PNG files have more than {opts.maxBytes} bytes"
      return (n.fold (fun _ _ acc => acc.push file) out, bytes)
  return out

/-- The file name of frame `i` of a PNG sequence: `frame-00000.png`. -/
def pngName (i : Nat) : String :=
  let d := toString i
  "frame-" ++ String.ofList (List.replicate (5 - d.length) '0') ++ d ++ ".png"

/-- The number `i` with `name i = file`, for the names of a sequence of files that hold `i` or
`i + 1` in decimal. -/
def sequenceNumber? (name : Nat → String) (file : String) : Option Nat := do
  let digits := file.toList.filter Char.isDigit
  if digits.length > 18 then none
  let n ← (String.ofList digits).toNat?
  [n, n - 1].find? (name · == file)

/-- The files of the folder `dir` that are named as the sequence `name` from the number `count` on:
those of a longer sequence. They are an error unless `replace` holds, since the folder would read
as one sequence with them, and so is a folder in the place of a file of the sequence. -/
def staleFiles (dir : System.FilePath) (name : Nat → String) (count : Nat) (replace : Bool) :
    IO (Array System.FilePath) := do
  let mut stale := #[]
  for entry in ← dir.readDir do
    if let some i := sequenceNumber? name entry.fileName then
      if (← entry.path.symlinkMetadata).type == .dir then
        throw (IO.userError s!"nothing is written: {entry.path} is a folder")
      if count ≤ i then
        unless replace do
          throw (IO.userError s!"nothing is written: {entry.path} is there and is not one of the \
            {count} files of this sequence; remove such files, or set `replace`")
        stale := stale.push entry.path
  return stale

/-- Puts the files `name 0`, …, `name (count - 1)` into the folder `dir` (made if it is not there).
`write` gets the function that writes file `i` and must write each of them. They are written into a
new folder inside `dir`, which is removed at the end, and are moved to their places after the last
one is written: when `write` fails, the files of `dir` are as they were. A file of the same name is
replaced, and a symbolic link of that name is replaced too, not followed. For the files of a longer
sequence see `staleFiles`: with `replace` they are removed. Other files stay. -/
def writeSequence (dir : System.FilePath) (name : Nat → String) (count : Nat) (replace : Bool)
    (write : (Nat → ByteArray → IO Unit) → IO Unit) : IO Unit := do
  IO.FS.createDirAll dir
  let _ ← staleFiles dir name count replace
  let code := (← IO.getRandomBytes 8).foldl (init := "") fun s b => s ++ toString b.toNat
  let new := dir / (".pilean-" ++ code)
  IO.FS.createDir new
  try
    write fun i file => IO.FS.writeBinFile (new / name i) file
    let stale ← staleFiles dir name count replace
    for i in [0:count] do IO.FS.rename (new / name i) (dir / name i)
    for file in stale do IO.FS.removeFile file
  finally
    try IO.FS.removeDirAll new catch _ => pure ()

/-- Writes the frames as PNG files into the folder `dir` (made if it is not there) under the names
`pngName i`, and gives their number. The files are put there together, after the last one is drawn
(`writeSequence`): when a frame has a drawing error, the folder is as it was. Files of those names
are replaced. A folder with frames of a longer sequence (`pngName i` for a larger `i`) is refused,
since an encoder would read them as the end of this one; with `replace` those files are removed.
Other files of the folder stay. -/
def writePngs (dir : System.FilePath) (opts : BakeOptions := {}) (replace : Bool := false) :
    IO Nat := do
  let io {α : Type} (x : Except String α) : ExceptT String IO α := ExceptT.mk (pure x)
  let p ← IO.ofExcept ((s.plan opts).mapError IO.userError)
  writeSequence dir pngName p.count replace fun put => do
    let act : ExceptT String IO Unit := do
      let _ ← p.foldFrames (m := ExceptT String IO) (none : Option (ByteArray × ByteArray))
        fun last i im => do
          let file ← match last with
            | some (data, file) => if data == im.data then pure file else io (pngOf im)
            | none => io (pngOf im)
          put i file
          return some (im.data, file)
    IO.ofExcept ((← act.run).mapError IO.userError)
  return p.count

end PILean.Scene
