/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Pdf.Check
import PILean.Pdf.Write
import PILean.Scene.Bake

/-!
# Scenes as slides

A slide is the picture of a scene at a pause point (`Scene.slides`). `Scene.toSlides` writes one
PDF page for each, in vectors, and `Scene.writeSlides` one numbered PNG still for each. The text
alternative of a slide is its caption (the name of the pause point when the caption is empty), as
it is written: a formula in a caption stays its source.

A scene with a problem is not written, and neither is a scene with no pause point, with more than
`maxSlides`, or with a width that is not positive. The end of the scene is a slide only when the
scene ends on a pause point (`Scene.endsOnPause`).

`Scene.toSlides` gives only a file that `Pdf.check` accepts, so the limits of PILean's reader
(`Pdf.Limits`) are limits of a deck: among them 64 MiB for the file, 4096 translucent groups for
one slide, and 32767 units of UTF-16 for a caption and for the title.

## Main definitions

* `Scene.Slide`, `Scene.slideDrawings`: the name, time, text alternative and drawing of each
  slide.
* `Scene.toSlides`: the PDF file. `Scene.toSlideImages`, `Scene.writeSlides`: the stills.
-/

namespace PILean.Scene

open PILean PILean.Picture

/-- The most slides of a scene. -/
def maxSlides : Nat := 1000

/-- One slide: its pause point and its drawing. -/
structure Slide where
  /-- The name of the pause point. -/
  name : String
  /-- The caption of the pause point. -/
  caption : String
  /-- The time of the pause point, in seconds. -/
  time : Rat
  /-- The drawing of the picture at that time. -/
  drawing : Drawing

/-- The text alternative of a slide: its caption, or its name when the caption is empty. -/
def Slide.alt (s : Slide) : String := if s.caption.isEmpty then s.name else s.caption

variable {K : Type} [Scalar K] [Approx K] [DecidableEq K] (s : Scene K)

/-- True if the last pause point of the scene is at its end, so that the last slide shows how the
scene ends. -/
def endsOnPause {K : Type} (s : Scene K) : Bool :=
  (s.pauses.map fun (_, t, _) => t).contains s.dur

/-- The slides of the scene, drawn: the pictures of `Scene.slides`, in order. The options `theme`,
`engine` and `background` of the drawing are read, and `scale`: a page without a pixel at that scale
is refused, as `Scene.plan` refuses it. -/
def slideDrawings (opts : BakeOptions := {}) : Except String (Array Slide) := do
  refusal s
  let ps := s.pauses
  if ps.isEmpty then throw "the scene has no pause point, so it has no slide: add `pause`"
  if ps.length > maxSlides then
    throw s!"the scene has {ps.length} pause points, more than {maxSlides}"
  if let some why := s.lastingRefusal? { theme := opts.theme, engine := opts.engine } then throw why
  let pictures := s.slides.map fun (_, _, pic) => pic
  (ps.zip pictures).toArray.mapM fun ((name, time, caption), pic) => do
    match drawingOf opts pic with
    | .ok drawing =>
      let (w, h) := Picture.Impl.imageSize drawing opts.scale
      if w == 0 || h == 0 then throw s!"the slide {repr name}: the page has no pixels"
      return { name, caption, time, drawing }
    | .error e => throw s!"the slide {repr name}: {e}"

/-- The page of a slide. -/
def Slide.sheet (s : Slide) : Pdf.Sheet :=
  { width := s.drawing.width, height := s.drawing.height, alt := s.alt
    nodes := s.drawing.shape.render (.shapes TextEngine.lettering) }

/-- Nothing for a text that the reader of PDF files takes (`Pdf.Limits.maxString`); else an error
that calls the text `what`. -/
def pdfText (what text : String) : Except String Unit :=
  let most := ({} : Pdf.Limits).maxString
  if Pdf.textSize text ≤ most then .ok ()
  else .error s!"{what} is longer than {(most - 2) / 2} units of UTF-16, the most of a PDF file"

/-- The scene as a PDF file of one page for each pause point, in vectors, with text as shapes:
each page is that of `Picture.toPdf` of the picture there. Each page has its text alternative
(`Slide.alt`), and the title of the scene is the title of the document. A file that `Pdf.check`
does not accept is an error. -/
def toSlides (opts : BakeOptions := {}) : Except String ByteArray := do
  let slides ← s.slideDrawings opts
  pdfText "the title of the scene" s.title
  for slide in slides do pdfText s!"the text of the slide {repr slide.name}" slide.alt
  match Pdf.ofSheets (slides.map Slide.sheet) s.title with
  | some b =>
    match Pdf.check b with
    | .ok _ => return b
    | .error e => throw s!"the slides do not fit in a PDF file that PILean reads: {e}"
  | none => throw "the scene has no slide"

/-- The image of a slide at `BakeOptions.scale` pixels to a pixel of the canvas. -/
def Slide.image (s : Slide) (opts : BakeOptions := {}) : Except String Image := do
  let (w, h) := Picture.Impl.imageSize s.drawing opts.scale
  if w * h > opts.maxPixels then
    throw s!"the slide {repr s.name}: {w} by {h} pixels are more than {opts.maxPixels}"
  return Picture.Impl.imageOf s.drawing opts.scale

/-- The stills of the slides: the name, the caption and the image of each. The images together
are bounded by `BakeOptions.maxBytes`. -/
def toSlideImages (opts : BakeOptions := {}) : Except String (Array (String × String × Image)) := do
  let slides ← s.slideDrawings opts
  let (out, _) ← slides.foldlM (m := Except String)
    (init := ((#[] : Array (String × String × Image)), 0)) fun (out, bytes) slide => do
      let im ← slide.image opts
      let bytes := bytes + im.data.size
      if bytes > opts.maxBytes then
        throw s!"the slides have more than {opts.maxBytes} bytes of pixels: use `writeSlides`"
      return (out.push (slide.name, slide.caption, im), bytes)
  return out

/-- The PNG file of a still, with the name of its pause point as `Title` and its text
alternative as `Description` (`iTXt` chunks). -/
def Slide.png (s : Slide) (opts : BakeOptions := {}) : Except String ByteArray := do
  let text : Array Png.TextEntry :=
    #[{ keyword := "Title", text := s.name, international := true },
      { keyword := "Description", text := s.alt, international := true }]
  match (← s.image opts).writePng { text } with
  | .ok b => return b
  | .error e => throw s!"the slide {repr s.name}: {e}"

/-- The file name of slide `i`, counted from 0: `slide-001.png` for the first. -/
def slideName (i : Nat) : String :=
  let d := toString (i + 1)
  "slide-" ++ String.ofList (List.replicate (3 - d.length) '0') ++ d ++ ".png"

/-- Writes one PNG still for each pause point into the folder `dir` (made if it is not there),
under the names `slideName i`, and gives their number. Each file holds its text alternative
(`Slide.png`). The files are put there together, after the last one is drawn (`writeSequence`), and
files of those names are replaced. A folder with slides of a longer deck (`slideName i` for a
larger `i`) is refused; with `replace` those files are removed. Other files of the folder stay. -/
def writeSlides (dir : System.FilePath) (opts : BakeOptions := {}) (replace : Bool := false) :
    IO Nat := do
  let io {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let slides ← io (s.slideDrawings opts)
  writeSequence dir slideName slides.size replace fun put => do
    for (slide, i) in slides.zipIdx do put i (← io (slide.png opts))
  return slides.size

end PILean.Scene
