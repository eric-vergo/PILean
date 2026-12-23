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

#doc (Manual) "Getting Started" =>
%%%
tag := "getting-started"
htmlSplit := .never
%%%

```lean -show
namespace PILeanManual.Start
```

PILean is a Lean library that makes pictures. It is written only in Lean. It has these parts:

* colors, geometry and vector paths
* a canvas for drawings
* plots, and graphs of nodes and edges
* animations
* an anti-aliased rasterizer
* pictures of geometry, algebra and topology, with exact coordinates
* writers for SVG, PNG, PDF, animated PNG, GIF, QuickTime and MP4.

`import PILean` uses only the Lean libraries `Init` and `Std`, and LeAnTeX, a Lean package that sets
the text and the formulas of the pictures. It does not use Mathlib. Thus any Lean program can use
PILean.

The build of the manual elaborates each Lean example on this page and in the guide. The results
under an example are the output of the build. PILean draws each picture from the declaration
that the page shows, when the manual is generated.

The build elaborates the examples of a page in sequence, in a namespace that the page does not
show. Thus an example can use the definitions of an earlier example. The whole program at the
end of this page is a separate file. That file does not use hidden text.

# Adding PILean to a Project
%%%
tag := "install"
%%%

In the `lakefile.lean` of the project, add the repository at a commit. Here `<commit>` is a full
commit hash. The command `git ls-remote https://github.com/eric-vergo/PILean refs/heads/main`
prints the newest commit.

```
require pilean from git "https://github.com/eric-vergo/PILean" @ "<commit>"
```

or, in a `lakefile.toml`:

```
[[require]]
name = "pilean"
git = "https://github.com/eric-vergo/PILean"
rev = "<commit>"
```

The `lean-toolchain` of the project must name the same toolchain as the `lean-toolchain` of the
repository at that commit. When this manual was built, that toolchain was {toolchain}[]. Then
write `import PILean` in a file of the project.

The attribute `@[figure]` and the commands of the trust layer ({ref "trust"}[Trust and Proofs])
are in `PILean.Trust.Attr`. That module imports `Lean`. Thus only the code that uses the
attribute or the commands imports it, with a separate `import`.

Each optional package of the repository is in its own folder. To add an optional package, write
its folder after the commit (`/ "verso/manual"`, `/ "mathlib"`, …). Refer to
{ref "packages"}[Optional Packages].

# A First Plot
%%%
tag := "first-plot"
%%%

A plot is a value of the type {name}`PILean.Plot.Figure`. It has a size, a title, a style and
panels. Each panel has two axes and a list of series. This plot has two series, and each series
is the graph of a function:

```lean (name := firstPlotEx)
open PILean PILean.Plot in
/-- The sine and the cosine on one period. -/
@[figure]
def trig : Figure where
  title := "Trigonometric functions"
  panels := #[{
    x := { label := "x" }, y := { label := "y" },
    series := #[.function "sin x" Float.sin (-3.14) 3.14,
      .function "cos x" Float.cos (-3.14) 3.14] }]

#eval trig.toSvg.length
#eval (trig.toSvg.splitOn "\n").take 2
```

```leanResult firstPlotEx
```

{name}`PILean.Plot.Figure.toSvg` writes the SVG document as a string. If you write the same
value again, you get the same bytes. The manual draws the figure from the declaration:

:::figure PILeanManual.Start.trig (alt := "Two curves on one plot: the sine and the cosine of x from -3.14 to 3.14, between -1 and 1. A legend names them.") (label := "first-plot")
:::

The line `@[figure]` is necessary only for pictures that a build collects
({ref "trust"}[Trust and Proofs]). Without that line, the definition is an ordinary Lean value.
A program writes the files itself:

```lean
open PILean PILean.Plot in
def writeTrig : IO Unit := do
  IO.FS.writeFile "trig.svg" trig.toSvg
  IO.FS.writeFile "trig-dark.svg" { trig with style := Style.dark }.toSvg
  match trig.toPng with
  | some png => IO.FS.writeBinFile "trig.png" png
  | none => IO.eprintln "the figure could not be drawn as PNG"
```

This plot has no theorem. {name}`PILean.Plot.Series.function` takes samples of a floating-point
function adaptively, and this method is tested, not proved. The plots that have a theorem are
the plots of exact functions on the rationals and of exact data
({ref "plot-exact"}[Exact Functions], {ref "proofs"}[What a Picture Proves]).

# A First PNG
%%%
tag := "first-png"
%%%

{name}`PILean.Raster.Draw` draws images pixel by pixel, as Pillow's `ImageDraw` does. Start
from a canvas with a size and a background. Then draw shapes with paints, and take the
{name}`PILean.Image`.

```lean (name := firstPngEx)
open PILean PILean.Raster in
def banner : Image :=
  let d := Draw.new 300 200
  let d := d.rectangle 20 20 280 60 (fill := some (.linear ⟨20, 0⟩ ⟨280, 0⟩
    #[⟨0, ⟨230, 30, 30, 255⟩⟩, ⟨1, ⟨20, 60, 220, 255⟩⟩]))
  let d := d.line #[⟨20, 100⟩, ⟨120, 160⟩, ⟨200, 90⟩]
    (.solid ⟨0, 0, 0, 255⟩) 6
    .round .round
  let d := d.ellipse 220 110 280 170
    (fill := some (.solid ⟨0, 158, 115, 255⟩))
  d.toImage

#eval (banner.width, banner.height, banner.getpixel 150 40)
#eval match banner.writePng with
  | .ok bytes =>
    s!"{bytes.size} bytes, starting {(bytes.extract 0 8).toList}"
  | .error e => e.toString
```

```leanResult firstPngEx
```

The first eight bytes are the PNG signature. To show the image on this page, the manual puts it
in a small type of its own that PILean can render ({name}`PILeanManual.Picture`). Your own
program does not use this type:

```lean
/-- The image of the first PNG example. -/
@[figure]
def bannerPicture : PILeanManual.Picture := ⟨banner⟩
```

:::figure PILeanManual.Start.bannerPicture (alt := "Three shapes on white. A horizontal bar fades from red to blue. A thick black line has round ends and a corner in it. The third shape is a green ellipse.") (format := "png") (width := "300px")
:::

To write the file, a program adds one more line:

```lean
def writeBanner : IO Unit := do
  match banner.writePng with
  | .ok bytes => IO.FS.writeBinFile "banner.png" bytes
  | .error e => IO.eprintln e.toString
```

# A Whole Program
%%%
tag := "first-program"
%%%

The examples above are parts of one program. This is that program as a separate file,
`Main.lean`, with no part left out:

```fileText "manual/FirstProgram/Main.lean"
```

In the `lakefile.lean` of the project, add these lines next to the `require` line. The TOML form
is below.

```
lean_exe «first-plot» where
  root := `Main
```

Then `lake exe first-plot` builds the program. The program writes `trig.svg`, `trig-dark.svg`,
`trig.png` and `banner.png` into the folder that it runs from.

The manual's `lake test` runs this file and makes sure that it writes those four files. The test
uses the toolchain that runs the test, and the library that is built in the same checkout.

In a `lakefile.toml`, the executable is `[[lean_exe]]` with `name =
"first-plot"` and `root = "Main"`.

# Where to Go Next
%%%
tag := "next"
%%%

* The {ref "guide"}[guide] describes the library part by part. It has chapters about colors
  and styles, the canvas and paths, each kind of plot, and graphs. Other chapters are about
  animations, {ref "motions"}[motions of plane figures], raster images and the readers, and text.
* {ref "trust"}[Trust and Proofs] tells what the source record, the fingerprint and the manifest
  of a picture show. It also tells what the theorems about pictures say, and where floating
  point starts.
* The {ref "api"}[API reference] lists each public declaration of the library with its
  docstring.
