/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Figure
import PILean.Trust.Motion
import PILeanTest.ComplexDiagrams
import PILeanTest.Diagrams
import PILeanTest.Examples
import PILeanTest.MotionPanels

/-!
# Checks of the size and of the edge of PNG files

* **One scale.** The PNG file of each kind of figure has `Canvas.pngScale` pixels to a pixel of its
  SVG file, and so have the stills of explorers, motions and animations. The frames of an animated
  file have the size of the animation.
* **Whole pixels.** When the size of a page is not a whole number of pixels, the color of the page
  covers the last row and the last column of the image too, at every scale, in both themes, in the
  frames of a scene and in the stills of its slides. A page without a color stays clear, and the
  drawing is not moved.
* **Bounds.** An image of more than `Canvas.maxImagePixels` pixels is not drawn.
* **Text.** A text has the same shape in a magnified drawing, and a text that the engine sets at its
  own size has an image at every scale.
-/

namespace PILeanTest.PngFiles

open PILean PILean.Exact PILean.Picture PILean.Trust

/-! ### One scale -/

/-- The number in the attribute `name` of the root element of an SVG document. -/
def svgNumber (svg name : String) : Option Float := do
  let root ← ((svg.splitOn "<svg").drop 1).head?
  let tag ← (root.splitOn ">").head?
  let after ← ((tag.splitOn s!" {name}=\"").drop 1).head?
  Raster.parseNumber? (← (after.splitOn "\"").head?)

/-- The width and the height of an SVG document. -/
def svgSize (b : ByteArray) : Option (Float × Float) := do
  let s ← String.fromUTF8? b
  return (← svgNumber s "width", ← svgNumber s "height")

/-- The image of a PNG file. -/
def decoded (b : ByteArray) : Option Image := (Image.readPng b).toOption

/-- The width and the height of a PNG file in pixels. -/
def pngSize (b : ByteArray) : Option (Nat × Nat) := (decoded b).map fun im => (im.width, im.height)

/-- True if every PNG file among the outputs has twice the size of the SVG file with its name, or
of the first SVG file when none has its name, and there are `count` PNG files. -/
def twice (os : Array Output) (count : Nat) : Bool :=
  let svgs := os.filter (·.format == .svg)
  let pngs := os.filter (·.format == .png)
  pngs.size == count && pngs.all fun o => (do
    let svg ← svgs.find? (fun (p : Output) => p.name == o.name) <|> svgs[0]?
    let (w, h) ← svgSize (← (svg.bytes ()).toOption)
    let size ← pngSize (← (o.bytes ()).toOption)
    return w > 0 && h > 0 && size == Canvas.imageSize w h 2).getD false

/-- A plot whose size is not a whole number of pixels. -/
def oddPlot : Plot.Figure :=
  { width := 300.3, height := 200.6,
    panels := #[{ series := #[.line "a" #[⟨0, 0⟩, ⟨1, 1⟩]] }] }

/-- A square with its diagonal and a label. -/
def square : Picture Rat where
  elems := [rect at(0, 0) at(2, 2), segment at(0, 0) at(2, 2),
    dot at(2, 2) |>.label "$P$" .aboveRight]

/-- A small graph. -/
def graph : Graph := Graph.ofPairs [(0, 1), (1, 2), (0, 2)]

/-- An animation of two different frames, 60 by 40 pixels. -/
def blink : Animation :=
  { width := 60, height := 40, fps := 2, duration := 1, text := .tex,
    frame := fun t => .path (Canvas.circle ⟨if t == 0 then 20 else 40, 20⟩ 6)
      (some (.solid ⟨200, 0, 0, 255⟩)) }

/-- The checks of the scale. -/
def scaleChecks : Array (String × Bool) :=
  let plane := (Examples.planes[0]?.map (·.2)).get!
  let narrow := (Examples.PlaneFigures.figures.find? (·.2.narrowWidth.isSome)).map (·.2)
  let motion := MotionChecks.golden[0]?.map (·.2)
  let panels := MotionPanelsChecks.golden[0]?.map (·.2)
  let allTwice := fun (os : Array Output) =>
    let stills := (os.filter (·.format == .png)).size
    stills > 3 && twice os stills
  #[("png scale: a plot", twice (ToOutputs.outputs (Examples.gallery[0]?.map (·.2)).get!) 1),
    ("png scale: a plot whose size is not whole", twice (ToOutputs.outputs oddPlot) 1),
    ("png scale: a plane figure", twice (ToOutputs.outputs { plane with narrowWidth := none }) 1),
    ("png scale: a plane figure and its narrow rendition",
      (narrow.map fun f => twice (ToOutputs.outputs f) 2).getD false),
    ("png scale: a diagram", twice (ToOutputs.outputs
      (Diagram.FinGraph.figure { n := 3, adj := fun a b => a != b })) 1),
    ("png scale: a picture", twice (ToOutputs.outputs square) 1),
    ("png scale: a graph", twice (ToOutputs.outputs graph) 1),
    ("png scale: a graph written by its own function, and a layout",
      let size := (decoded ((graph.toPng).toOption.getD .empty)).map fun im => (im.width, im.height)
      let l := graph.layout
      size == some (Canvas.imageSize l.width l.height 2) &&
        size == some ((l.toImage {}).width, (l.toImage {}).height)),
    ("png scale: the poster of an explorer",
      twice (ToOutputs.outputs Examples.PlaneFigures.windowRadius) 1),
    ("png scale: the stills and the contact sheet of a motion",
      (motion.map fun m => allTwice (ToOutputs.outputs m)).getD false),
    ("png scale: the stills and the contact sheet of a picture of panels",
      (panels.map fun m => allTwice (ToOutputs.outputs m)).getD false),
    ("png scale: the poster of an animation, whose frames keep the size of the animation",
      (blink.posterPng.toOption.bind pngSize) == some (120, 80) &&
        (blink.toApng.toOption.bind pngSize) == some (60, 40)),
    ("png scale: the scale 1 is the size of the SVG file",
      (oddPlot.toPng (scale := 1)).bind pngSize == some (301, 201) &&
        (blink.posterPng (scale := 1)).toOption.bind pngSize == some (60, 40) &&
        (square.toPng { pngScale := 1 }).toOption.bind pngSize ==
          some (Impl.imageSize square.drawing 1))]

/-! ### The edge -/

/-- The pixels of the last and the first row and column of an image. -/
def edge (im : Image) : List Rgba :=
  (List.range im.width).flatMap (fun x => [im.getpixel x 0, im.getpixel x (im.height - 1)]) ++
    (List.range im.height).flatMap fun y => [im.getpixel 0 y, im.getpixel (im.width - 1) y]

/-- A picture on a page of 100 points by a height that is a whole number of pixels at no scale up
to 6, with a disk that crosses the right side and a line that ends at the bottom. The width is
400/3 pixels of the canvas. -/
def odd : Picture Rat where
  width := 100
  view := some ((0, 0), (1, 37 / 101))
  elems := [disk at(1, 1 / 5) (1 / 10) |>.paint (.flat .ink true),
    segment at(1 / 2, 0) at(1 / 2, 1 / 5)]

/-- The options of a drawing in the light or the dark theme. -/
def themed (dark : Bool) : DrawOptions := { theme := if dark then .dark else .light }

/-- True if the page of the drawing covers part of the last row and of the last column only. -/
def cutsPixels (d : Drawing) (scale : Nat) : Bool :=
  let whole := fun (x : Float) => (x * scale.toFloat - (x * scale.toFloat).round).abs < 0.01
  !whole d.height && (scale % 3 == 0 || !whole d.width)

/-- The image of `d` on the ground `bg` when its page ends where the page of `shape` ends. -/
def plain (d : Drawing) (scale : Nat) (bg : Rgba) : Image :=
  let (w, h) := Impl.imageSize d scale
  let s := scale.toFloat
  (Canvas.Shape.group #[d.shape] (Affine.scale s s)).toImage w h TextEngine.lettering bg

/-- True if two images of one size have the same pixels, but for the last row and column. -/
def sameInside (a b : Image) : Bool :=
  a.width == b.width && a.height == b.height &&
    (List.range (a.height - 1)).all fun y => (List.range (a.width - 1)).all fun x =>
      a.getpixel x y == b.getpixel x y

/-- A scene whose frames are cut like `odd`. -/
def oddScene : Scene Rat where
  width := 100
  frame := { center := (1 / 2, 37 / 202), height := 37 / 101, aspect := 101 / 37 }
  stage := [rect at(1 / 5, 1 / 10) at(2 / 5, 1 / 5) |>.named "box"]
  play := [Scene.pause "start" "A box.", Scene.slide "box" (1 / 5, 0)]

/-- The checks of the edge. -/
def edgeChecks : Array (String × Bool) :=
  let themes := [false, true]
  let scales := [1, 2, 3, 4, 5]
  let isOpaque := fun (im : Image) => im.width > 0 && (edge im).all (·.a == 255)
  let bake : Scene.BakeOptions := { fps := some 4 }
  #[("png edge: the color of the page covers every pixel of the edge, at every scale",
      themes.all fun dark => scales.all fun s =>
        let d := odd.drawing (themed dark)
        cutsPixels d s && d.errors.isEmpty && match d.toImage s with
          | .ok im => isOpaque im && im.getpixel 0 (im.height - 1) == (themed dark).theme.page &&
              im.getpixel (im.width - 1) (im.height - 1) == (themed dark).theme.page
          | .error _ => false),
    ("png edge: the file has the opaque edge",
      ((odd.toPng (themed true)).toOption.bind decoded).any isOpaque),
    ("png edge: the drawing is not moved: only the last row and column differ from the page drawn \
        to its own end",
      themes.all fun dark => scales.all fun s =>
        let d := odd.drawing (themed dark)
        sameInside (Impl.imageOf d s) (plain d s (themed dark).theme.page) &&
          (edge (plain d s ⟨0, 0, 0, 0⟩)).any (·.a < 255)),
    ("png edge: a page without a color stays clear",
      scales.all fun s => match (odd.drawing { background := false }).toImage s with
        | .ok im => [(0, 0), (im.width - 1, 0), (0, im.height - 1),
            (im.width - 1, im.height - 1)].all fun (x, y) => (im.getpixel x y).a == 0
        | .error _ => false),
    ("png edge: a translucent page has one opacity up to the edge",
      let theme := { Theme.light with page := ⟨255, 255, 255, 128⟩ }
      let empty : Picture Rat := { odd with elems := [] }
      scales.all fun s => match (empty.drawing { theme }).toImage s with
        | .ok im => (edge im).all (·.a == 128)
        | .error _ => false),
    ("png edge: the SVG file and the PDF file have the page at its own size",
      let d := odd.drawing
      let same := { d with imageShape := .group #[] }
      d.toSvg.toOption == same.toSvg.toOption && d.toPdf.toOption == same.toPdf.toOption),
    ("png edge: the frames of a scene and the stills of its slides",
      themes.all fun dark => [1, 2].all fun scale =>
        let opts := { bake with theme := (themed dark).theme, scale }
        (match oddScene.toFrames opts with
          | .ok s => s.frames.size > 1 && s.frames.all isOpaque
          | .error _ => false) &&
        match oddScene.toSlideImages opts with
          | .ok ss => ss.size == 1 && ss.all fun (_, _, im) => isOpaque im
          | .error _ => false),
    ("png edge: a plot whose size is not whole ends in its background",
      let im := oddPlot.toImage
      (im.width, im.height) == (601, 402) &&
        (edge im).all (· == { oddPlot.style.background with a := 255 }))]

/-! ### Bounds and text -/

/-- The checks of the bounds and of the text. -/
def boundChecks : Array (String × Bool) :=
  let big : Float := 5000
  let noImage := fun (im : Image) => im.width == 0 && im.height == 0
  let wide := "a\\hspace{1000em}b"
  let tex := TextEngine.tex
  #[("png bounds: a plot, a plane figure and a frame of more pixels than the limit have no PNG",
      let plot := { oddPlot with width := big, height := big }
      let plane : Plane.Figure :=
        { items := #[Plane.point ⟨0, 0⟩], width := big, height := some big }
      Canvas.imageSize big big 2 == (10000, 10000) && plot.toPng.isNone && noImage plot.toImage &&
        plane.toPng.isNone && (ExplorerFrame.ofPlot plot).toPng.isNone),
    ("png bounds: the output of such a plot says why",
      (ToOutputs.outputs { oddPlot with width := big, height := big }).any fun o =>
        o.format == .png && match o.bytes () with
          | .error m => (m.splitOn (toString Canvas.maxImagePixels)).length > 1
          | .ok _ => false),
    ("png bounds: a graph and the poster of an animation",
      (graph.toPng (scale := 1000)).toOption.isNone &&
        ({ blink with width := 5000, height := 5000 } : Animation).posterPng.toOption.isNone),
    ("png bounds: a size that is not a number, or negative, has no pixels",
      Canvas.imageSize (0 / 0) (1 / 0) 2 == (0, 0) && Canvas.imageSize (-3) 0 2 == (0, 0)),
    ("png text: a magnified engine sets what the engine sets",
      (tex.problem? wide 11).isNone && (tex.problem? wide 22).isSome &&
        ((tex.magnified 2).problem? wide 22).isNone),
    ("png text: a magnified engine has the widths and the shapes of the engine, magnified",
      [tex, TextEngine.lettering].all fun e => [(1 : Float), 2].all fun weight =>
        let m := e.magnified 3
        let near := fun (a b : Float) => (a - b).abs < 1e-6
        let box := fun (o : Outline) => (o.bounds.map fun b => [b.x0, b.y0, b.x1, b.y1]).getD []
        let ink := fun (e : TextEngine) (size : Float) =>
          let t := e.shape "Area" size weight
          box t.fill ++ box t.strokes ++ [t.strokeWidth]
        near (m.width "Area" 36 weight) (3 * e.width "Area" 12 weight) &&
          (ink m 36).length == (ink e 12).length &&
          ((ink m 36).zip (ink e 12)).all fun (a, b) => near a (3 * b))]

/-- All checks of the module. -/
def checks : Array (String × Bool) := scaleChecks ++ edgeChecks ++ boundChecks

end PILeanTest.PngFiles
