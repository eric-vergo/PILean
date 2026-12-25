/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "The Canvas and Paths" =>
%%%
tag := "canvas"
%%%

```lean -show
namespace PILeanManual.CanvasGuide
```

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
```

```lean
open PILean
```

# Geometry
%%%
tag := "geometry"
%%%

PILean uses the coordinates of SVG and of raster images. The value of `x` increases to the
right, and the value of `y` increases downward. At the identity transform, one unit is one
pixel. {api}`PILean.Geometry` has the {name}`PILean.Point`, the affine transform
{name}`PILean.Affine` (SVG's `matrix(a b c d e f)`) and the axis-aligned {name}`PILean.Box`.

```lean (name := geomEx)
#eval (Affine.rotate (3.141592653589793 / 2)).apply ⟨1, 0⟩
#eval ((Affine.translate 10 0).comp (Affine.scale 2 2)).apply ⟨1, 1⟩
#eval (Box.ofSize 0 0 40 20).contains ⟨10, 10⟩
```

```leanResult geomEx
```

# Paths
%%%
tag := "paths"
%%%

A {name}`PILean.Outline` is a list of commands: move, line, quadratic and cubic Bézier, and close.
A path is a value. You can make a path in two ways:

* with {name}`PILean.Outline.moveTo`, {name}`PILean.Outline.lineTo`, {name}`PILean.Outline.quadTo`,
  {name}`PILean.Outline.cubicTo` and {name}`PILean.Outline.close`
* from the usual shapes: {name}`PILean.Outline.rect`, {name}`PILean.Outline.roundedRect`,
  {name}`PILean.Outline.ellipse`, {name}`PILean.Outline.polyline`, and the circular arcs
  {name}`PILean.Outline.arc` and {name}`PILean.Outline.arcTo`.

An arc is made of cubic pieces of a quarter turn or less. Each piece is in
{name}`PILean.Outline.arcError` of the circle, which is 0.0273 % of the radius or less.

You can transform a path ({name}`PILean.Outline.transform`). Béziers are affine invariant, so only
the points move. You can also get the bounds of a path, and flatten it:

```lean (name := pathEx)
def wave : Outline :=
  Outline.empty |>.moveTo ⟨0, 50⟩ |>.cubicTo ⟨30, 0⟩ ⟨70, 100⟩ ⟨100, 50⟩

#eval wave.controlBounds.map fun b => (b.x0, b.y0, b.x1, b.y1)
#eval wave.bounds.map fun b => (b.y0, b.y1)
#eval (wave.flatten 0.1).map (·.points.size)
#eval (wave.flatten 0.001).map (·.points.size)
```

```leanResult pathEx
```

{name}`PILean.Outline.controlBounds` is the box of all points, with the control points.
{name}`PILean.Outline.bounds` is the tight box, with the extrema of the curves.

Flattening cuts each curve into equal steps of its parameter. It uses the smallest number of
steps that keeps each point of the polyline in the tolerance of the curve. The second
differences of the curve give the number of steps. The number is never more than
{name}`PILean.Outline.maxPieces` for each curve. Thus a very large or non-finite curve uses a
limited amount of work.

# Drawings
%%%
tag := "shapes"
%%%

The vector canvas ({api}`PILean.Canvas`) is a small model of drawings that you can compose. A
{name}`PILean.Canvas.Shape` is one of these:

* a path with a fill and a stroke
* a line of text
* a group of shapes under a transformation, at an opacity, clipped to a path.

A fill is a color or a gradient ({name}`PILean.Raster.Paint`). A gradient is linear or radial,
and it is interpolated in linear light. A stroke ({name}`PILean.Canvas.Line`) has a color, a
width, caps, joins and dashes.

PILean writes a drawing as SVG ({name}`PILean.Canvas.Shape.toSvg`), or draws it as an image
({name}`PILean.Canvas.Shape.toImage`, {name}`PILean.Canvas.Shape.toPng`). The two outputs come
from the same SVG nodes ({name}`PILean.Canvas.Shape.render`), so they agree.

PILean applies the transformations to the geometry when it writes the drawing. Thus the SVG has
no `transform` attributes, except to rotate text, and all renderers draw it in the same way.
The ids of clips and gradients have numbers in the order of the drawing, so the output is
deterministic.

```lean
open PILean.Canvas in
/-- Paths, a gradient, a clipped group under a rotation, a dashed stroke and
text. -/
def drawShapes (st : Style) : Shape :=
  let c0 := st.palette[0]!
  let c1 := st.palette[1]!
  let c2 := st.palette[2]!
  .group #[
    .path (rect 0 0 480 200) (some (.solid st.background)),
    .path (Outline.roundedRect 20 30 120 120 14)
      (some (.paint (.linear ⟨20, 0⟩ ⟨140, 0⟩ #[⟨0, c0⟩, ⟨1, c2⟩]))),
    .group #[.path (circle ⟨240, 90⟩ 60) (some (.solid c1))]
      (transform := (Affine.translate 240 90).comp
        ((Affine.rotate 0.4).comp (Affine.translate (-240) (-90))))
      (clip := some (rect 180 60 120 60)),
    .path (wave.transform (Affine.translate 340 40))
      (line := some
        { ink := st.inkPrimary, width := 3, cap := "round",
          dash := #[8, 6] }),
    .text "a clipped, rotated disc" ⟨240, 180⟩ 12 st.inkSecondary .middle]

def shapesSvg (st : Style) : String :=
  (drawShapes st).toSvg 480 200 st.fontFamily
```

```lean -show
/-- The drawing `drawShapes` in the style of the page. -/
@[figure]
def shapes : PILeanManual.Drawing := { width := 480, height := 200, draw := drawShapes }
```

This is the drawing in the style of the theme of the page:

:::figure PILeanManual.CanvasGuide.shapes (alt := "From left to right, three shapes. First, a rounded square filled with a gradient from blue to green. Second, a band of an orange disc cut out by a rotated clip rectangle, with the caption 'a clipped, rotated disc' under it. Third, a dashed S-shaped curve.")
:::

A shape can have metadata ({name}`PILean.Canvas.ShapeInfo`, added with
{name}`PILean.Canvas.Shape.tagged`). The metadata is an accessible title and description, CSS
classes, an id and the name of a Lean declaration. SVG writes them as a `g` with `title` and
`desc` children and with `class`, `id` and `data-lean-decl` attributes. An image draws only the
shape. PILean removes all characters from ids and classes except ASCII letters, digits, `_`,
`-` and `.`.

Text in a drawing is a placeholder, and the output decides its form
({name}`PILean.Canvas.TextMode`). The form is SVG text in a font family, or shapes from a text
engine. Text gets into images as shapes from a text engine ({ref "text"}[Text Engines]).

# SVG
%%%
tag := "svg"
%%%

Each SVG document that PILean writes goes through one writer ({api}`PILean.Svg`). The writer
uses a typed tree of elements ({name}`PILean.Svg.Node`). {name}`PILean.Svg.render` writes the
tree, and it writes each number with one formatter ({name}`PILean.fmtNum`).

The formatter writes a fixed number of decimals and no exponent. It clamps magnitudes above 10¹², and it writes a
non-finite value as `0`. Thus the output is the same, byte for byte, on each run. The writer
escapes text and attribute values, and it removes the characters that XML cannot carry:

```lean (name := svgEx)
#eval escapeText "x < y & \"z\""
#eval fmtNum 1e21
#eval fmtNum (2 / 3)
#eval validName "on load"
```

```leanResult svgEx
```

{name}`PILean.Svg.isInert` tells if a web page can show an SVG document safely. A safe document
runs no script, loads nothing from outside the document, and has no event handlers. It is a strict, bounded
scan of the text, not an XML parser. It accepts what PILean writes: figures, graphs, animations
and files with a source record. It refuses all other text that can be active. The rules are in
`docs/TRUST.md`, "Inert SVG". This scan is tested against hostile documents written by hand,
but it is not proved.

```lean (name := inertEx)
#eval Svg.isInert (shapesSvg Style.light)
#eval Svg.inertProblem?
  "<svg xmlns=\"http://www.w3.org/2000/svg\"><script/></svg>"
```

```leanResult inertEx
```
