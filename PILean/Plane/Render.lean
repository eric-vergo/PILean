/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Plane.Check

/-!
# Plane figures: output

A figure is written from the drawing of `Figure.autoPlaced`, that is, the figure with its
automatic labels placed. When it has none, this is the figure itself
(`Figure.autoPlaced_of_noAuto`). It
is written as SVG (`Figure.toSvg`) and as an image (`Figure.toImage`, `Figure.toPng`), from the
same SVG nodes. `Figure.checkMessages` gives the layout problems (`PILean.Plane.Check`) that the
`checks` level of the figure asks for.

* **One color space for the two outputs.** The image of a plane figure is composited in sRGB
  (`Raster.Space.srgb`). A translucent tint over the page, or over another tint, gets the color
  that a browser gives the `fill-opacity` of the SVG. Thus the PNG and the SVG agree. The
  contrast checks use the same mixing (`srgbOver`). Plots and graphs keep the linear light of the
  rasterizer.
* **Text as shapes by default** (`Figure.textAsShapes`). The SVG draws labels with the text
  engine of the style, that is, with the lettering that the layout measured. Thus all viewers
  show the same picture.
* **A narrow rendition** (`Figure.narrowWidth`, `Figure.narrow`). This is the same figure fitted
  to a second, narrower page, for small screens. Labels and markers keep their full pixel size.

## Main definitions

* `Figure.toSvg`, `Figure.toImage`, `Figure.toPng`, `Figure.svgNodes`, `Figure.narrow`,
  `Figure.checkMessages`.
-/

namespace PILean.Plane

namespace Figure

/-- The SVG nodes of the figure, with its `auto` labels placed. Text is SVG text in the family of
the style. It is shapes when `outlines`, or when the text engine of the style is not plain text.
-/
def svgNodes (fig : Figure) (outlines : Option Bool := none) : Array Svg.Node :=
  fig.autoPlaced.draw.render
    (.forSvg fig.style.text fig.style.fontFamily (outlines.getD fig.textAsShapes))

/-- The figure as an SVG document (see `svgNodes`). Text is shapes, unless `textAsShapes` is off
or the caller gives `outlines := false`. -/
def toSvg (fig : Figure) (outlines : Option Bool := none) : String :=
  let f := fig.autoPlaced.frame
  Svg.document f.width.round f.height.round (fig.svgNodes outlines)

/-- The figure as an RGB image of `scale` pixels to a pixel of the page. The text engine of the
style draws the text. The image is composited in sRGB, as browsers composite the SVG. It has no
pixels when they would be more than `Canvas.maxImagePixels`. -/
def toImage (fig : Figure) (scale : Nat := Canvas.pngScale) : Image :=
  let g := fig.autoPlaced
  Canvas.imageOfNodes (fun _ => g.draw.magnify scale fig.style.text) g.frame.width.round
    g.frame.height.round scale fig.style.background (space := .srgb)

/-- The figure as PNG bytes (deterministic), of `scale` pixels to a pixel of the page, or `none` for
an image of no pixels (`toImage`). -/
def toPng (fig : Figure) (scale : Nat := Canvas.pngScale) (md : Png.Metadata := {}) :
    Option ByteArray :=
  match (fig.toImage scale).writePng md with
  | .ok b => some b
  | .error _ => none

/-- The narrow rendition: the figure at its `narrowWidth` (height fitted again), if it has one. -/
def narrow (fig : Figure) : Option Figure :=
  fig.narrowWidth.map fun w => { fig with width := w, height := none, narrowWidth := none }

/-- The messages of the figure's layout problems, unless its `checks` level is `ignore`. -/
def checkMessages (fig : Figure) (o : CheckOptions := {}) : Array String :=
  if fig.checks == .ignore then #[] else (fig.problems o).map (·.message)

end Figure

end PILean.Plane
