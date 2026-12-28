/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Drawing a Picture" =>
%%%
tag := "picture-drawing"
%%%

```lean -show
namespace PictureDrawingGuide
```

The picture core draws a picture as an SVG file, a PDF file and a PNG image. The three files
come from the same drawing. This page tells you how to write the files and how the size of the
page is found.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
```

```lean
open PILean PILean.Picture
```

# The Files
%%%
tag := "picture-drawing-files"
%%%

{name}`PILean.Picture.toSvg` gives the text of an SVG file. {name}`PILean.Picture.toPdf` gives
the bytes of a PDF file with one page. {name}`PILean.Picture.toPng` gives the bytes of a PNG
image. Each function has an optional argument of the type
{name}`PILean.Picture.DrawOptions`: the theme, the text engine and the scale of the PNG image.

Each function gives an error, and no file, if the drawing has an error. A problem of the picture
is an error. Thus the picture core does not write a picture with a part that is not there.

```lean
def square : Picture Rat where
  title := "A square and its diagonal"
  elems :=
    [ polygon [at(0, 0), at(2, 0), at(2, 2), at(0, 2)],
      segment at(0, 0) at(2, 2) |>.dashed,
      dot at(2, 2) |>.label "$P$" .aboveRight ]

def writeFiles : IO Unit := do
  let files := do
    let svg ← square.toSvg
    let dark ← square.toSvg { theme := .dark }
    let pdf ← square.toPdf
    let png ← square.toPng
    pure (svg, dark, pdf, png)
  match files with
  | .ok (svg, dark, pdf, png) =>
    IO.FS.writeFile "square.svg" svg
    IO.FS.writeFile "square-dark.svg" dark
    IO.FS.writeBinFile "square.pdf" pdf
    IO.FS.writeBinFile "square.png" png
  | .error e => throw (IO.userError e)
```

A PNG image has two pixels for each pixel of the canvas. Thus it is sharp on a dense display.
Set `pngScale` in the options to change this number.

The three files show the same drawing where each color is opaque. If a color is not opaque (an
opacity, a shadow), the PNG image and the other two files mix the colors in different ways, and
those areas have different colors. A fill that you make with `tint` or `fill` is opaque: it is a
mixture of its color and the color of the page.

The files of the sample pictures are in the folder `examples/` of the repository: for example
`picture-triangle.svg`, `picture-pullback.pdf` and `picture-automaton-dark.png`. The files
`picture-range-tips`, `picture-range-decorations` and `picture-range-fills` show each arrow tip,
each decoration, each pattern, each shading and each node shape.

# The Size of the Page
%%%
tag := "picture-drawing-size"
%%%

A length on the page is a number of points. A line width, the size of a text and the size of an
arrow tip are lengths on the page. They do not change with the scale of the picture.

* If the picture has no unit, the picture core fits it to its width
  ({name}`PILean.Picture.width`, 360 points if you give none). It finds the length of one world
  unit that makes the drawing as wide as the width. The drawing includes the labels and the line
  widths.
* If the picture has a unit ({name}`PILean.Picture.unit`), one world unit is that number of
  points.
* If the picture has a view ({name}`PILean.Picture.view`), the page shows the view.
* If {name}`PILean.Picture.scaleLengths` is true, the picture core draws the picture at its unit
  and then scales the full drawing to the width. Then the line widths and the texts change with
  the scale.

```lean (name := drawingSize)
#eval (square.drawing).layout.unit
#eval ({ square with unit := some 20 } : Picture Rat).drawing.layout.unit
```

```PILeanManual.leanResult drawingSize
```

# Where an Element Is Drawn
%%%
tag := "picture-drawing-places"
%%%

The picture core puts each exact position at one place. The place is the world point times the
unit, moved by the offset on the page of the position. The function
{name}`PILean.Picture.Layout.place` gives this place. No other function gives a place to an exact
position.

The style of an element then changes what you see of it. Rounded corners, `shorten`, `trim`, an
arrow tip, a decoration, a double line and a shadow draw a line that is not the path of the
element. The path of the element stays at its places.

{name}`PILean.Picture.placed` is the resolved picture with each exact position at its place.
The drawing reads only this value. The tests of the library examine the written files. They compare
the outline of each path with the places of its exact points.

```lean (name := drawingPlace)
#eval (⟨10⟩ : Layout).place
  ({ world := ((3 : Rat), (2 : Rat)), page := (0, 4) } : Pos Rat)
```

```PILeanManual.leanResult drawingPlace
```

Some positions are not exact. An arrow between two nodes stops at the borders of the nodes. An
intersection of two named paths is exact if the paths are lines, circles and arcs of circles without
rounded corners, and the field has the square root that the point needs. On a path with rounded
corners, an intersection and a label are on the line that you see, and their positions are not
exact. Another intersection has no exact point
({ref "pictures-meets"}[Intersections and Regions]). The picture core calculates a position without
an exact point in floating point when it draws the picture. {name}`PILean.Picture.inexact` lists
each part of the picture that has a floating position for a reason that is not a rule of drawing.

# Arrow Tips, Decorations and Fills
%%%
tag := "picture-drawing-styles"
%%%

An arrow tip, a decoration, a pattern and a shading are values in the style of an element.

```lean
def styled : Picture Rat where
  elems :=
    [ segment at(0, 0) at(3, 0) |>.tips { head := [{ kind := .stealth }] },
      segment at(0, 1) at(3, 1)
        |>.decorate { kind := .snake, amplitude := 2 },
      brace at(0, 2) at(3, 2) |>.label "$3$",
      rect at(4, 0) at(6, 2) |>.hatch (deg 45) 5,
      disk at(8, 1) 1 |>.shade (.ball (.accent 0)) ]
```

* The point of an arrow tip is at the end of the line of its path. If you shorten the path, the
  tip moves with the end. The line of the path stops in the tip. A tee barb is a bar behind the
  end of the line.
* An arrow between two nodes (`arrow`, `edge`) stops at the borders of the nodes. A `segment`
  to a node goes to the center of the node. If the nodes overlap, the arrow has no room, and the
  drawing has an error.
* A label on a path is at a fraction of the length of the full path, also if the path has more than
  one part. `shorten` and `trim` cut each part by itself.
* For a label along a path (`sloped`), the sides `left` and `right` are sides of the path, and the
  sides above and below are sides of the page.
* A decoration follows its path by the length of the path. A full number of periods is on the
  path.
* A pattern has lengths in points. The lines of a pattern are at fixed positions of the page.
* The union, the intersection and the difference of two paths are paths: `a ∪ b`, `a ∩ b` and
  `a \ b`. The picture core draws the result for all pairs of paths. Paths with more than 8,000
  sides together are an error, and so is a result whose sides do not join into closed polygons.

The path of an element is exact. The outline of a tip, of a decoration or of a pattern and the
colors of a shading are calculated in floating point.

# Themes and Text
%%%
tag := "picture-drawing-themes"
%%%

A theme ({name}`PILean.Picture.Theme`) gives the colors, the line widths and the sizes that a
picture does not give. {name}`PILean.Picture.Theme.light` and {name}`PILean.Picture.Theme.dark`
are the two themes of the library. A picture uses colors by their roles, for example the ink and
the accents. Thus one picture has a light drawing and a dark drawing.

A text engine measures each text and gives its shape. The built-in lettering reads a text as
plain text. It changes a text of simple LaTeX to plain text: `$q_0$` becomes the text q₀.

The drawing has a list of errors ({name}`PILean.Picture.Drawing.errors`): the problems of the
picture, a style without a definition, and a position that has no place. If the list is not
empty, the functions that give a file give these errors and no file.

```lean (name := drawingErrors)
#eval (square.drawing).errors
#eval (({ elems := [segment "A" at(1, 1)] } : Picture Rat).drawing).errors
```

```PILeanManual.leanResult drawingErrors
```

```lean -show
end PictureDrawingGuide
```
