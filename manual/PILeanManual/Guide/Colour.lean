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

#doc (Manual) "Colors and Styles" =>
%%%
tag := "colour"
%%%

```lean -show
namespace PILeanManual.Colour
```

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
```

```lean
open PILean
```

# Colors
%%%
tag := "colour-rgba"
%%%

A color is an {name}`PILean.Rgba`. It has four bytes: 8-bit sRGB with straight alpha, that is,
alpha that is not premultiplied. The arithmetic of colors ({api}`PILean.Color`) uses three spaces:

* the sRGB bytes
* linear light ({name}`PILean.LinearRgba`). In this space, light adds, so compositing and
  gradients occur in it.
* Björn Ottosson's OKLab and its polar form OKLCH ({name}`PILean.OkLab`,
  {name}`PILean.OkLch`). In these spaces, equal steps look approximately equally different.

```lean (name := colourHex)
#eval Rgba.hex ⟨0, 114, 178, 255⟩
#eval Rgba.hex ⟨0, 114, 178, 128⟩
#eval Rgba.ofHex? "#0072b2"
#eval Rgba.ofHex? "#08f"
#eval Rgba.ofHex? "javascript:alert(1)"
```

```leanResult colourHex
```

{name}`PILean.Rgba.ofHex?` reads untrusted text. It accepts the four CSS forms and nothing more.
It rejects a string of more than nine bytes before it reads the characters.

Use OKLCH to choose colors. Its coordinates are lightness, chroma and hue. It is possible that a
color in OKLCH is outside the colors that sRGB can show. {name}`PILean.Rgba.ofOkLch` moves such
a color inside with the gamut mapping of CSS Color 4. This mapping decreases the chroma at the
same lightness and hue until clipping changes the color by less than a just-noticeable
difference. Thus the result is always a valid color:

```lean (name := colourOklch)
#eval (Rgba.ofOkLch ⟨0.7, 0.1, 250⟩).hex
#eval (Rgba.ofOkLch ⟨0.7, 0.4, 250⟩).hex
#eval (Rgba.ofHex? "#0072b2").map fun c =>
  let l := c.toOkLch
  (l.l, l.c, l.h)
```

```leanResult colourOklch
```

The second color asks for more chroma than sRGB has at that lightness and hue. It gets the
maximum chroma that sRGB has there.

PILean measures contrast as WCAG 2 defines it ({name}`PILean.relLum`, {name}`PILean.contrast`,
from 1 to 21). Compositing is the source-over operation of Porter and Duff, in linear light
({name}`PILean.Rgba.over`). {name}`PILean.Rgba.mixOk` interpolates in OKLab.

```lean (name := colourContrast)
#eval contrast ⟨0, 0, 0, 255⟩ ⟨255, 255, 255, 255⟩
#eval contrast Style.light.inkMuted Style.light.background
#eval (Rgba.over ⟨255, 0, 0, 128⟩ ⟨0, 0, 255, 255⟩).hex
#eval (Rgba.mixOk ⟨255, 0, 0, 255⟩ ⟨0, 0, 255, 255⟩ 0.5).hex
```

```leanResult colourContrast
```

Each conversion from a floating-point channel to a byte first clamps the channel into `[0, 1]`.
Then it rounds half up, and it changes `NaN` to 0. Thus no input gives an invalid color.

# Styles
%%%
tag := "style"
%%%

Each visual constant of the plots and graphs of PILean is a field of one record,
{name}`PILean.Style`. The fields are:

* the page, and three steps of ink for text
* the colors of the axes and the grid
* the palette of the series
* the font family of SVG text, and the text engine
* the sizes of text, the margins and the gaps
* the line widths and the marker sizes
* the colors of graph nodes and edges.

To change the look, change the fields:

```lean
open PILean.Plot in
def bigTitles (fig : Figure) : Figure :=
  { fig with style := { fig.style with titleSize := 20, lineWidth := 3 } }
```

{name}`PILean.Style.light` is the default. {name}`PILean.Style.dark` is the matching style for
dark pages. The two styles follow the same rules:

* Text is never drawn in a series color.
* The axes are a mid gray. The grid is a hairline that is only a little darker (or lighter)
  than the page. Thus the data carry the contrast.
* The palette is the color-blind-safe set of Okabe and Ito. Its order keeps near colors
  different under the usual color-vision deficiencies. The dark style uses steps of these
  colors for the dark page.

A seventh series uses the first color again, with a dashed line ({name}`PILean.Style.seriesColor`):

```lean (name := colourSeries)
#eval (List.range 8).map fun i =>
  let (c, dashed) := Style.light.seriesColor i
  (c.hex, dashed)
```

```leanResult colourSeries
```

The two palettes, drawn from the styles. In this manual, each figure uses the style of the theme
of the page. Change the theme to see the other palette:

```lean
open PILean.Canvas in
/-- The series colors of a style, one swatch each, on the style's page
color. -/
def swatches (st : Style) : Shape :=
  .group (#[.path (rect 0 0 480 96) (some (.solid st.background))] ++
    st.palette.mapIdx fun i c =>
      .group #[
        .path (Outline.roundedRect (16 + 76 * i.toFloat) 16 64 40 6)
          (some (.solid c)),
        .text c.hex ⟨48 + 76 * i.toFloat, 78⟩ 11 st.inkSecondary .middle])
```

```lean -show
/-- The drawing `swatches` in the style of the page. -/
@[figure]
def palette : PILeanManual.Drawing := { width := 480, height := 96, draw := swatches }
```

:::figure PILeanManual.Colour.palette (alt := "Six rounded swatches in a row, each labeled with its hexadecimal value. They are the series colors of the style in order. In the light style, these are blue, orange, green, vermilion, reddish purple and sky blue.")
:::

The manual draws a light version and a dark version of each plot and graph that has the style
{name}`PILean.Style.light`. For the dark version, it puts the colors of {name}`PILean.Style.dark`
into the style (`PILeanVerso.Style.darkVariant?`, in the package `pilean-verso-manual`). A figure
with its own colors is shown without change in the two themes.
