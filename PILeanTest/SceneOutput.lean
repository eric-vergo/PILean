/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.ApngRead
import PILean.Anim.GifRead
import PILean.Pdf.Check
import PILean.Scene.Slides
import PILean.Scene.Video
import PILean.Video.MovRead
import PILean.Video.Mp4Read
import PILeanTest.Scenes

/-!
# Checks of the files of a scene

The frames that `Scene.Plan.foldFrames` gives, which every writer uses, are compared byte for
byte with the plain draw `Scene.Plan.frame`, on the sample scenes; each file is read back by
PILean's readers; and the refusals are exercised. The player check of an MP4 file by other
software is not here: see `docs/DESIGN.md`.

## Main definitions

* `checks`: the checks that need no file system. `ioChecks`: those of the writers that write into
  a folder.
* `writeOutputs`: writes each output of some sample scenes into a folder, for other software.
-/

namespace PILeanTest.SceneOutput

open PILean PILean.Scene PILean.Picture PILeanTest.Scenes

/-! ### The scenes and options of the checks -/

/-- Small frames at a low frame rate, so that the checks draw many scenes quickly. -/
def small : BakeOptions := { fps := some 6, workers := 3, chunk := 4 }

/-- The scene on a page 192 points wide: frames of 256 by 144 pixels. -/
def narrow (s : Scene Rat) : Scene Rat := { s with width := 192 }

/-- A square that moves and fades and a loop with a crossfade. -/
def seamScene : Scene Rat :=
  narrow { movingAround with
    play := [slide "square" (2, 0), fade "square" (1 / 4)], loop := some (.crossfade (1 / 2)) }

/-- A square that moves and then rests. -/
def resting : Scene Rat :=
  narrow { movingAround with play := [slide "square" (-3, 0), wait 1] }

/-- A small scene with three pause points, the last at its end. -/
def pausing : Scene Rat :=
  narrow { movingAround with
    title := "Three slides — ∑"
    play := [pause "start" "A square.", slide "square" (-3, 0), pause "moved" "",
      fade "square" (1 / 2), pause "faded" "The square, half faded: $x^2$."] }

/-- The sample scenes on small pages. -/
def samples : List (String × Scene Rat) := scenes.map fun (n, s) => (n, narrow s)

/-! ### The fast draw against the plain draw -/

/-- True if two images are equal. -/
def sameImage (a b : Image) : Bool :=
  a.width == b.width && a.height == b.height && a.data == b.data

/-- The plain draw of every frame. -/
def plainFrames (p : Scene.Plan Rat) : Except String (Array Image) :=
  (Array.range p.count).mapM p.frame

/-- The frames that the writers get. -/
def foldedFrames (p : Scene.Plan Rat) : Except String (Array Image) :=
  p.foldFrames (m := Except String) #[] fun out _ im => return out.push im

/-- True if both ways give the same frames, one for each time of `Scene.frameTimes`. -/
def agree (s : Scene Rat) (opts : BakeOptions) : Bool :=
  match s.plan opts with
  | .error _ => false
  | .ok p =>
    match plainFrames p, foldedFrames p with
    | .ok a, .ok b =>
      a.size == (s.frameTimes p.fps).length && a.size == b.size &&
        (a.zip b).all fun (x, y) => sameImage x y
    | _, _ => false

/-- The number of consecutive frames of which the change is a box of at most three quarters of
the page, and of frames equal to the one before: the frames that are not drawn whole. A check of
agreement on a scene without them would check nothing of the incremental draw. -/
def partialDraws (s : Scene Rat) (opts : BakeOptions) : Nat × Nat := Id.run do
  let .ok p := s.plan opts | return (0, 0)
  let mut boxes := 0
  let mut equal := 0
  let mut before : Option (Array Svg.Node) := none
  for i in [0:p.count] do
    let .ok nodes := p.nodes (s.at (p.time i)) | return (0, 0)
    if let some old := before then
      match Raster.Redraw.damage old nodes with
      | .none => equal := equal + 1
      | .box b =>
        if let some r := Raster.Redraw.pixelRect p.width p.height b then
          if 4 * ((r.x1 - r.x0) * (r.y1 - r.y0)) ≤ 3 * (p.width * p.height) then boxes := boxes + 1
      | .all => pure ()
    before := some nodes
  return (boxes, equal)

/-- True if drawing frame `i` from wrong nodes of the frame before gives another image than the
plain draw: the comparison of `agree` sees pixels that a redraw left stale. The planted defect
tells the redraw that nothing changed from the frame before. -/
def staleSeen (s : Scene Rat) (i : Nat) : Bool :=
  match s.plan small with
  | .error _ => false
  | .ok p =>
    match p.nodes (s.at (p.time i)), p.frame (i - 1), p.frame i with
    | .ok nodes, .ok before, .ok right =>
      let ground := Raster.Redraw.blank p.width p.height
      let stale := Raster.Redraw.render ground nodes (some (nodes, before))
      !sameImage stale right && sameImage (Raster.Redraw.render ground nodes) right
    | _, _, _ => false

/-- The agreement of the two draws, and the checks that it checks something. -/
def agreementChecks (_ : Unit) : Array (String × Bool) :=
  samples.toArray.map (fun (n, s) => (s!"scene output: {n}: the frames are the plain draw",
    agree s small)) ++
  #[("scene output: a loop with a crossfade: the frames are the plain draw",
      agree seamScene small),
    ("scene output: clear ground: the frames are the plain draw",
      agree (narrow linkedDots) { small with background := false }),
    ("scene output: dark theme at scale 2: the frames are the plain draw",
      agree (narrow tangent) { small with theme := .dark, scale := 2, fps := some 3 }),
    ("scene output: one task and one frame a task: the frames are the plain draw",
      agree (narrow linkedDots) { small with workers := 1, chunk := 1 }),
    ("scene output: tasks of more frames than there are: the frames are the plain draw",
      agree resting { small with chunk := 1000000 }),
    ("scene output: the frames drawn ahead are at most `windowBytes`, whatever the options are",
      [(2, 2), (1000000, 2), (2, 1000000), (1000000, 1000000)].all fun (chunk, workers) =>
        [(256, 144), (1920, 1080), (4096, 4096)].all fun (w, h) =>
          match resting.plan { small with chunk, workers } with
          | .error _ => false
          | .ok p =>
            let p := { p with width := w, height := h }
            0 < p.chunk && 0 < p.window && p.window * p.chunk * (w * h * 4) ≤ windowBytes),
    ("scene output: moving dots are drawn in part",
      (partialDraws (narrow linkedDots) small).1 > 3),
    ("scene output: a scene at rest is not drawn again",
      (partialDraws resting small).2 > 3),
    ("scene output: a scene with a rest: the frames are the plain draw", agree resting small),
    ("scene output: a planted stale pixel is seen", staleSeen (narrow linkedDots) 6)]

/-! ### Refusals -/

/-- True if the result is an error whose text has `part`. -/
def refused {α : Type} (r : Except String α) (part : String) : Bool :=
  match r with
  | .error e => (e.splitOn part).length > 1
  | .ok _ => false

/-- The refusals of the writers. -/
def refusalChecks (_ : Unit) : Array (String × Bool) :=
  let bad : Scene Rat := narrow { movingAround with play := [fadeOut "nothing"] }
  let open_ : Scene Rat := narrow { movingAround with loop := some .cut }
  let good := narrow movingAround
  #[("scene output: a scene with a problem gives no GIF",
      refused (bad.toGif small) "no object has this name"),
    ("scene output: a scene with a problem gives no APNG, PNG, movie, MP4 or slide",
      refused (bad.toApng small) "not written" && refused (bad.toPngs small) "not written" &&
        refused (bad.toMov small) "not written" && refused (bad.toMp4 small) "not written" &&
        refused (bad.toSlides small) "not written" && refused (bad.toFrames small) "not written"),
    ("scene output: a cut that does not close is refused",
      refused (open_.toGif small) "its last picture is not its first one"),
    ("scene output: a frame rate of 0 is refused",
      refused (good.toFrames { small with fps := some 0 }) "frame rate"),
    ("scene output: a GIF above 50 frames a second is refused",
      refused (good.toGif { small with fps := some 60 }) "slowly"),
    ("scene output: too many frames are refused",
      refused (good.toFrames { small with maxFrames := 10 }) "more than 10"),
    ("scene output: too large frames are refused",
      refused (good.toFrames { small with maxPixels := 1000 }) "larger than 1000"),
    ("scene output: the held bytes are bounded",
      refused (good.toGif { small with maxBytes := 100000 }) "more than 100000 bytes"),
    ("scene output: slides without a pause point are refused",
      refused (good.toSlides small) "no pause point"),
    ("scene output: a crossfade that takes no time is refused",
      [0, -1 / 2].all fun d =>
        let s : Scene Rat := { good with loop := some (.crossfade d) }
        refused (s.toGif small) "crossfade" && refused (s.toMov small) "crossfade"),
    ("scene output: a page of no width or of a negative one is refused by every writer",
      [0, -5].all fun (w : Rat) =>
        let s := { pausing with width := w }
        refused (s.toGif small) "no pixels" && refused (s.toSlides small) "no pixels" &&
          refused (s.toSlideImages small) "no pixels"),
    ("scene output: a caption or a title that the reader of PDF files refuses is refused",
      let long := String.ofList (List.replicate 32768 'x')
      let caption : Scene Rat := narrow { movingAround with play := [pause "a" long] }
      let title : Scene Rat := narrow { movingAround with title := long, play := [pause "a" ""] }
      let most : Scene Rat :=
        narrow { movingAround with play := [pause "a" (long.drop 1).toString] }
      refused (caption.toSlides small) "longer than 32767" &&
        refused (title.toSlides small) "longer than 32767" && (most.toSlides small).isOk),
    ("scene output: an MP4 of a clear ground is refused",
      refused (good.toMp4 { small with background := false }) "not opaque")]

/-! ### The files, read back -/

/-- The frames of a sequence, each as many times as its delay holds frames of `1 / fps`
seconds. -/
def expand (s : FrameSeq) (fps : Nat) : Array ByteArray :=
  (s.frames.zip s.delays).foldl (init := #[]) fun out (im, (n, d)) =>
    Nat.fold (n * fps / max d 1) (fun _ _ out => out.push im.data) out

/-- True if the decoded sequence holds the plain frames at the frame rate `fps`. -/
def holds (decoded : Except Anim.AnimError FrameSeq) (frames : Array Image) (fps : Nat) : Bool :=
  match decoded with
  | .ok d => expand d fps == frames.map (·.data)
  | .error _ => false

/-- The checks of every file of one scene: the readers give the plain frames back. The GIF has
the frame rate 10, at which each delay is a whole number of centiseconds. -/
def fileChecks (name : String) (s : Scene Rat) : Array (String × Bool) :=
  let opts : BakeOptions := { small with fps := some 10 }
  let check (label : String) (ok : Bool) := (s!"scene output: {name}: {label}", ok)
  match s.plan opts with
  | .error _ => #[check "planned" false]
  | .ok p =>
    match plainFrames p with
    | .error _ => #[check "drawn" false]
    | .ok frames =>
      let loops := if s.loop.isSome then 0 else 1
      let gif := s.toGif opts
      let apng := s.toApng opts
      #[check "the frame sequence has every frame, shown for 1/10 s"
          (match s.toFrames opts with
            | .ok q => q.frames.map (·.data) == frames.map (·.data) && q.loops == loops &&
                q.delays == Array.replicate frames.size (1, 10)
            | .error _ => false),
        check "the animated PNG decodes to the frames, with its loop count"
          (match apng with
            | .ok b => holds (Anim.readApng b) frames 10 &&
                (Anim.readApng b).toOption.map (·.loops) == some loops
            | .error _ => false),
        check "the GIF has the size, the duration and the loop count"
          (match gif with
            | .ok b => match Anim.readGif b with
              | .ok d => d.width == p.width && d.height == p.height &&
                  (expand d 10).size == frames.size && d.loops == loops
              | .error _ => false
            | .error _ => false),
        check "the PNG files decode to the frames"
          (match s.toPngs opts with
            | .ok files => files.size == frames.size && (files.zip frames).all fun (b, im) =>
                (Image.readPng b).toOption.map (·.toRgbaData) == some (some im.data)
            | .error _ => false),
        check "the QuickTime movie decodes to the frames"
          (match s.toMov opts with
            | .ok b => holds (Video.readMov b) frames 10
            | .error _ => false),
        check "the QuickTime movie is that of the frame sequence"
          (match s.toMov opts, s.toFrames opts with
            | .ok b, .ok q => q.toMov.toOption == some b
            | _, _ => false),
        check "the MP4 file is that of the frame sequence, with a sample for each frame"
          (match s.toMp4 opts, s.toFrames opts with
            | .ok b, .ok q => q.toMp4.toOption == some b &&
                (Video.readMp4Info b).toOption.map (·.sizes.size) == some frames.size
            | _, _ => false)]

/-- The sum of the differences of the samples of two images. -/
def distance (a b : Image) : Nat :=
  (a.data.toList.zip b.data.toList).foldl (init := 0) fun n (x, y) =>
    n + (max x y - min x y).toNat

/-- The blend of the seam at chosen places, the frames of the seam, and the end of a scene without a
loop. -/
def seamChecks (_ : Unit) : Array (String × Bool) :=
  let one := fun (r g b a : UInt8) =>
    ({ mode := .rgba, width := 1, height := 1, data := ⟨#[r, g, b, a]⟩ } : Image)
  let mid := Plan.blend (one 0 100 255 255) (one 255 100 0 255) (1 / 2)
  #[("scene output: half way through a seam is the mean of the two pictures",
      mid.data.toList == [128, 100, 128, 255]),
    ("scene output: the blend with a clear pixel keeps the color and halves the alpha",
      (Plan.blend (one 10 20 30 255) (one 0 0 0 0) (1 / 2)).data.toList == [10, 20, 30, 128]),
    ("scene output: in a seam the last picture fades out and then the first one fades in",
      let ok := fun (s : Scene Rat) (opts : BakeOptions) (page : UInt8 × UInt8 × UInt8 × UInt8) =>
        match s.plan opts with
        | .error _ => false
        | .ok p =>
          -- the play lasts 3/2 s and the seam 1/2 s: at 8 frames a second, frame 12 is the last
          -- picture and frame 14 the middle of the seam
          p.count == 16 && p.seamAt (p.time 12) == none && p.seamAt (p.time 13) == some (1 / 4) &&
            match p.frame 12, p.frame 13, p.frame 14, p.frame 15, p.frame 0 with
            | .ok last, .ok out, .ok middle, .ok in_, .ok first =>
              let (r, g, b, a) := page
              let empty : Image := { last with
                data := (List.range (p.width * p.height)).foldl (init := .empty) fun d _ =>
                  (((d.push r).push g).push b).push a }
              !sameImage last first && sameImage middle empty &&
                sameImage out (Plan.blend last empty (1 / 2)) &&
                sameImage in_ (Plan.blend empty first (1 / 2))
            | _, _, _, _, _ => false
      let c := Picture.Theme.light.page
      ok seamScene { small with fps := some 8 } (c.r, c.g, c.b, c.a) &&
        ok seamScene { small with fps := some 8, background := false } (0, 0, 0, 0)),
    ("scene output: a scene without a loop ends on its last picture in every file of frames",
      let s := narrow { movingAround with play := [slide "square" (-3, 0)] }
      let opts : BakeOptions := { small with fps := some 5 }
      match s.plan opts with
      | .error _ => false
      | .ok p =>
        match p.imageOf (s.at s.dur), p.frame 4 with
        | .ok last, .ok before =>
          let ends (r : Except Anim.AnimError FrameSeq) : Bool :=
            (r.toOption.bind fun q => q.frames.back?.map (·.data == last.data)) == some true
          let read {α : Type} (file : Except String ByteArray)
              (f : ByteArray → Except Anim.AnimError α) : Except Anim.AnimError α :=
            file.toOption.elim (.error (.invalidInput "no file")) f
          !sameImage before last && p.count == 6 && ends (s.toFrames opts |>.mapError fun e =>
              .invalidInput e) &&
            ends (read (s.toApng opts) Anim.readApng) && ends (read (s.toMov opts) Video.readMov) &&
            ((s.toPngs opts).toOption.bind fun fs => fs.back?.bind fun b =>
              (Image.readPng b).toOption.map fun im => im.toRgbaData == some last.data) ==
                some true &&
            ((s.toMp4 opts).toOption.bind fun b =>
              (Video.readMp4Info b).toOption.map (·.sizes.size)) == some 6 &&
            -- the colors of a GIF are those of its palette: its last frame is near the last picture
            (match read (s.toGif opts) Anim.readGif with
              | .ok g => (expand g 5).size == 6 && (g.frames.back?.map fun im =>
                  decide (4 * distance im last < distance im before)) == some true
              | .error _ => false)
        | _, _ => false)]

/-! ### Slides -/

/-- True if the text occurs in the bytes. -/
def has (b : ByteArray) (s : String) : Bool := Id.run do
  let t := s.toUTF8
  for i in [0:b.size + 1 - t.size] do
    if b.extract i (i + t.size) == t then return true
  return false

/-- The slides and the PDF files of several pages. -/
def slideChecks (_ : Unit) : Array (String × Bool) :=
  let picture := pausing.at 0
  let one : Option ByteArray :=
    (picture.drawing {}).toPdf.toOption.bind fun _ =>
      let d := picture.drawing {}
      Pdf.ofSheets #[{ width := d.width, height := d.height
                       nodes := d.shape.render (.shapes TextEngine.lettering) }]
  #[("scene output: one page without a text alternative is the one-page file, byte for byte",
      one.isSome && one == (picture.drawing {}).toPdf.toOption),
    ("scene output: no sheet gives no file", (Pdf.ofSheets #[]).isNone),
    ("scene output: the slides are one page for each pause point, with their texts",
      match pausing.toSlides small with
      | .ok b => (Pdf.check b).toOption.map (·.pages) == some 3 && has b "/StructTreeRoot" &&
          has b (Pdf.textStr "A square.").write && has b (Pdf.textStr "moved").write &&
          has b (Pdf.textStr "Three slides — ∑").write &&
          (pausing.toSlides small).toOption == some b
      | .error _ => false),
    ("scene output: the resources of a page are those that it uses, so a long deck is read",
      let deck : Scene Rat := narrow { movingAround with
        stage := (List.range 90).map fun i =>
          box (-1, -1) (1, 1) |>.tint |>.groupOpacity (1 / 2) |>.named s!"b{i}"
        play := (List.range 50).map fun i => pause s!"p{i}" "" }
      match deck.toSlides small with
      | .ok b => (Pdf.check b).toOption.map (·.pages) == some 50
      | .error _ => false),
    ("scene output: a text string is UTF-16 with surrogate pairs",
      (Pdf.textStr "A∑𝔸").write == "<feff00412211d835dd38>"),
    ("scene output: the stills are the plain draws at the pause points",
      match pausing.toSlideImages small with
      | .ok xs => xs.map (·.1) == #["start", "moved", "faded"] &&
          (xs.zip #[0, 1, 3 / 2]).all fun ((_, _, im), t) =>
            match (pausing.at t).drawing {} |>.toImage 1 with
            | .ok right => sameImage im right
            | .error _ => false
      | .error _ => false),
    ("scene output: a scene that ends on a pause point says so",
      endsOnPause pausing && !endsOnPause (narrow movingAround))]

/-- The checks that need no file system: a function, so that a run of the test driver for
something else does not draw them. -/
def checks (_ : Unit) : Array (String × Bool) :=
  agreementChecks () ++ refusalChecks () ++ fileChecks "moving dots" (narrow linkedDots) ++
    fileChecks "a loop with a crossfade" seamScene ++ seamChecks () ++ slideChecks ()

/-- The checks of the writers into a folder, in a folder of their own under `dir`. -/
def ioChecks (dir : System.FilePath) : IO (Array (String × Bool)) := do
  let frames := dir / "frames"
  let slides := dir / "slides"
  let n ← (narrow linkedDots).writePngs frames small
  let same ← match (narrow linkedDots).toPngs small with
    | .ok files => do
      let mut ok := files.size == n
      for (b, i) in files.zipIdx do
        ok := ok && (← IO.FS.readBinFile (frames / pngName i)) == b
      pure ok
    | .error _ => pure false
  let k ← pausing.writeSlides slides small
  let third ← IO.FS.readBinFile (slides / slideName 2)
  let described := match Png.decode third with
    | .ok r => r.text.any fun t =>
        t.keyword == "Description" && t.text == "The square, half faded: $x^2$."
    | .error _ => false
  let entries (d : System.FilePath) : IO (Array String) := do
    return ((← d.readDir).map (·.fileName)).qsort (· < ·)
  let fails {α : Type} (act : IO α) (part : String) : IO Bool := do
    match ← act.toBaseIO with
    | .ok _ => return false
    | .error e => return (toString e |>.splitOn part).length > 1
  -- a drawing error in one late frame, between two times of `Scene.checkTimes`: `plan` does not
  -- see it
  let late : Scene Rat := narrow { movingAround with
    play := [slide "square" (-3, 0), .custom "square" 1 fun t =>
      if t == 5 / 6 then segment "nosuch" at(1, 0) else box (-1, -1) (1, 1)] }
  let lateDir := dir / "late"
  IO.FS.createDirAll lateDir
  IO.FS.writeFile (lateDir / pngName 0) "older"
  let lateFails := (late.plan small).isOk && (← fails (late.writePngs lateDir small) "nosuch")
  let lateLeft := (← entries lateDir) == #[pngName 0] &&
    (← IO.FS.readFile (lateDir / pngName 0)) == "older"
  -- a folder in the place of a frame
  let blocked := dir / "blocked"
  IO.FS.createDirAll (blocked / pngName 2)
  let blockedFails ← fails (resting.writePngs blocked small) "is a folder"
  let blockedLeft := (← entries blocked) == #[pngName 2]
  -- a shorter sequence after a longer one
  let tail := dir / "tail"
  let long ← resting.writePngs tail small
  IO.FS.writeFile (tail / "frame-notes.txt") "stays"
  let before ← entries tail
  let shorter := { small with fps := some 3 }
  let tailFails ← fails (resting.writePngs tail shorter) "set `replace`"
  let tailLeft := (← entries tail) == before
  let again := (← resting.writePngs tail small) == long
  let short ← resting.writePngs tail shorter (replace := true)
  let tailRight := short < long && (← entries tail) ==
    ((Array.range short).map pngName).push "frame-notes.txt"
  let oneSlide : Scene Rat := { pausing with play := [pause "only" ""] }
  let deckFails ← fails (oneSlide.writeSlides slides small) "set `replace`"
  let _ ← oneSlide.writeSlides slides small (replace := true)
  let deckRight := (← entries slides) == #[slideName 0]
  -- a symbolic link in the place of a frame
  let linked := dir / "linked"
  IO.FS.createDirAll linked
  IO.FS.writeFile (dir / "victim") "precious"
  let made ← IO.Process.output
    { cmd := "ln", args := #["-s", (dir / "victim").toString, (linked / pngName 1).toString] }
  let _ ← resting.writePngs linked small
  let spared := made.exitCode == 0 && (← IO.FS.readFile (dir / "victim")) == "precious" &&
    (← (linked / pngName 1).symlinkMetadata).type == .file
  return #[("scene output: a late drawing error leaves the folder as it was",
      lateFails && lateLeft),
    ("scene output: a folder in the place of a frame leaves the folder as it was",
      blockedFails && blockedLeft),
    ("scene output: a shorter PNG sequence is refused beside a longer one, and replaces it when \
        asked", tailFails && tailLeft && again && tailRight),
    ("scene output: a shorter deck is refused beside a longer one, and replaces it when asked",
      deckFails && deckRight),
    ("scene output: a symbolic link is replaced, not followed", spared),
    ("scene output: the PNG sequence written is that of `toPngs`", same),
    ("scene output: a still for each pause point, with its text alternative",
      k == 3 && described)]

/-- Writes into `dir`: for some sample scenes, at their own size, the GIF, the animated PNG, the
QuickTime movie, the MP4 file and, for `pythagoras`, the slides; and MP4 files of a few sizes and
frame rates for players to try. -/
def writeOutputs (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let put (name : String) (r : Except String ByteArray) : IO Unit := do
    match r with
    | .ok b => IO.FS.writeBinFile (dir / name) b; IO.println s!"{name}: {b.size} bytes"
    | .error e => throw (IO.userError s!"{name}: {e}")
  for (name, s) in [("linked", linkedDots), ("tangent", tangent)] do
    let started ← IO.monoMsNow
    put s!"{name}.mp4" (s.toMp4)
    IO.println s!"{name}.mp4: {(← IO.monoMsNow) - started} ms"
    put s!"{name}.mov" (s.toMov)
    put s!"{name}.gif" ({ s with width := 480 }.toGif { fps := some 25 })
    put s!"{name}.png" ({ s with width := 480 }.toApng { fps := some 25 })
  put "pythagoras.pdf" pythagoras.toSlides
  put "pausing.pdf" pausing.toSlides
  let _ ← pythagoras.writeSlides (dir / "stills")
  for (name, w, fps) in [("w256", (192 : Rat), 30), ("w640", 480, 30), ("w1920", 1440, 30),
      ("w1280-60", 960, 60), ("w64", 48, 30), ("w80", 60, 30)] do
    put s!"{name}.mp4" ({ linkedDots with width := w }.toMp4 { fps := some fps })

/-- Prints the time of the plain draw of the first 60 frames of some sample scenes, at their own
size, and of the draw that the writers use with one task and with eight, and whether the frames
are equal. -/
def printCost : IO Unit := do
  for (name, s) in [("linked dots", linkedDots), ("tangent", tangent), ("clock", exactClock)] do
    let .ok p := s.plan | throw (IO.userError s!"{name}: not planned")
    let p := { p with count := min p.count 60 }
    let t0 ← IO.monoMsNow
    let plain ← IO.lazyPure fun _ => plainFrames p
    let n := plain.toOption.map (·.size)
    IO.println s!"{name}: {n} frames of {p.width} by {p.height}: plain {(← IO.monoMsNow) - t0} ms"
    for workers in [1, 8] do
      let q := { p with opts := { p.opts with workers } }
      let t1 ← IO.monoMsNow
      let fast ← IO.lazyPure fun _ => foldedFrames q
      let t2 ← IO.monoMsNow
      let same := match plain, fast with
        | .ok a, .ok b => a.size == b.size && (a.zip b).all fun (x, y) => sameImage x y
        | _, _ => false
      IO.println s!"  {workers} tasks: {t2 - t1} ms, equal: {same}"
    (← IO.getStdout).flush

end PILeanTest.SceneOutput
