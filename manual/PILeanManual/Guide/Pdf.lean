/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "PDF for Papers" =>
%%%
tag := "pdf"
%%%

```lean -show
namespace PILeanManual.PdfGuide
```

PILean can write each picture that it draws as a one-page vector PDF, for a paper or a slide:

* a plot ({name}`PILean.Plot.Figure.toPdf`)
* a plane figure or a diagram ({name}`PILean.Plane.Figure.toPdf`)
* a graph ({name}`PILean.Graph.toPdf`)
* a frame of an explorer ({name}`PILean.ExplorerFrame.toPdf`)
* the poster of an animation ({name}`PILean.Animation.posterPdf`).

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Plot
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

The writer ({api}`PILean.Pdf.Write`) is pure Lean, in the core library, and you do not install
anything for it. A build (`pilean-build`, and the Verso adapters) writes the PDF of a figure next
to its SVG and PNG, with the same source record.

```lean
/-- The integers from -3 to 3. -/
def ns : List Int := [-3, -2, -1, 0, 1, 2, 3]

/-- The points `(n, n²)`. -/
def squares : List (Int × Int) := ns.map fun n => (n, n ^ 2)

/-- The points `(n, n³)`. -/
def cubes : List (Int × Int) := ns.map fun n => (n, n ^ 3)

/-- The squares and the cubes of the integers from -3 to 3. -/
@[figure]
def powers : Figure where
  title := "Squares and cubes"
  width := 480
  height := 300
  panels := #[{
    x := { label := "n" }, y := { label := "value" },
    series := #[.ofIntPoints "n²" squares,
      .ofIntPoints "n³" cubes] }]
```

```lean (name := pdfEx)
#eval powers.toPdf.size
#eval (Pdf.check powers.toPdf).map (·.pages)
#eval powers.toSvg.length
```

```leanResult pdfEx
```

# The Page
%%%
tag := "pdf-page"
%%%

The page is the box of the picture. A picture of `w × h` pixels is a page of `0.75 w × 0.75 h`
points, because a CSS pixel is `1/96` inch and a point is `1/72` inch ({name}`PILean.Pdf.ptPerPx`).
A figure of the default width, 640 pixels, is a page 480 points (about 17 cm) wide. LaTeX scales
it to the width that it gets.

```
\usepackage{graphicx}
...
\begin{figure}
  \centering
  \includegraphics[width=0.8\linewidth]{figures/MyPaper/Figures/powers.pdf}
  \caption{Squares and cubes.}
\end{figure}
```

The text is drawn as outlines of the text engine of the style: the New Computer Modern of
LeAnTeX by default, or the built-in lettering. Thus the PDF contains no font, and it shows the
same letters in all viewers. The bytes are deterministic. The same picture gives the same file on
each run, with no date in it, and with a document ID calculated from its content.

# What Is Kept
%%%
tag := "pdf-kept"
%%%

The PDF is written from the same drawing as the PNG. That drawing is the SVG nodes of the
picture with its text as shapes. They are read as the rasterizer of PILean reads them.

* *Kept:* each path, with its fill (non-zero or even-odd) and its stroke (width, caps, joins,
  miter limit, dashes). Also colors and their opacities, the opacity of a group as a
  transparency group, and clipping paths. Also linear and radial gradients, as shadings through
  the same sampled stops as the SVG, and the background of the style.
* *Not kept:* text as text. You cannot select or search it, and a screen reader does not find
  it. Also not kept: the accessible names and descriptions of the elements and the links to
  declarations that an SVG has, and color profiles. The colors are the sRGB values of the file in
  `DeviceRGB`. A gradient whose stops have different opacities is drawn at their mean opacity.
  There are no fonts to embed, so no fonts are embedded.
* A PDF viewer mixes colors in the sRGB encoding, as a browser mixes an SVG. The PNG of a plot
  mixes them in linear light. Thus the edges of curves can be different by one or two levels.

A raster {name}`PILean.Image` is written as a separate page ({name}`PILean.Image.toPdf`). Its
pixels are an image compressed with the DEFLATE of PILean, and its alpha is a soft mask.

# Checking a PDF
%%%
tag := "pdf-check"
%%%

{name}`PILean.Pdf.check` reads a whole PDF and reports the first fault of its structure. It
examines these parts:

* the cross-reference table and its offsets
* each object and the lengths of its streams
* the page tree
* the operators of each content stream, and the resources that they name.

`lake test` runs it on the PDF of each picture of the gallery. It also plants a fault of each kind
that the check finds.

Two checks use software that is already on a Mac. `tools/pdf-compare.py` renders the PDFs of the
gallery with Ghostscript and with Quick Look, and compares them pixel by pixel with the PNGs of
PILean. With `--qpdf`, it also runs `qpdf --check` on each PDF when `qpdf` is installed.

# The Source and the Theorem
%%%
tag := "pdf-trust"
%%%

A PDF has the same source record as the other formats, in its document information dictionary.
There is one key for each field (`/PILean:module`, `/PILean:decl`, …), added to the finished
file by an incremental update. Thus `pilean-info` prints the record, `pilean-verify` checks it
against the manifest, and the manifest lists the PDF with its SHA-256, fingerprint and standing.

Its specification, which is the bytes that its fingerprint covers, is the SVG with text as shapes,
as for the PNG. Thus the PNG and the PDF of a figure have one fingerprint. The PDF does not change
what a picture proves. A theorem linked by `figure_links` is about the figure. The PDF, the SVG
and the PNG are three renderings of the figure, each tested, none proved.
