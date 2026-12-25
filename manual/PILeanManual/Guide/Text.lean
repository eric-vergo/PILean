/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Picture
import PILean.Text.TeXFull
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Text Engines" =>
%%%
tag := "text"
%%%

```lean -show
namespace PILeanManual.TextGuide
```

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
```

```lean
open PILean
```

Text goes into pictures through one interface, {name}`PILean.TextEngine`. An engine gives the
box of a text (its width, its height above the baseline and its depth below the baseline) and the
shape of the text ({name}`PILean.TextShape`). There are two kinds of engine:

* A typesetter gives an exact box, and it can refuse a text ({name}`PILean.TextEngine.set?`).
  LeAnTeX is the typesetter of PILean, and it is the default engine of all figures.
* An estimator gives a width ({name}`PILean.TextEngine.measure`) and a height and a depth as
  fractions of the size. It never refuses a text. The built-in lettering is an estimator.

An engine also has an identity ({name}`PILean.TextEngine.id`). The fingerprint of each figure
drawn with the engine includes this identity. An engine also tells if its strings are plain text
that SVG can keep as `text` elements ({name}`PILean.TextEngine.native`).

The engine of the style ({name}`PILean.Style.text`) measures each label for the layout. A picture
uses the engine of its options ({name}`PILean.Picture.DrawOptions`).

* In SVG, the text of a native engine is written as `text` elements in the font family of the
  style. The text of an engine that is not native (LeAnTeX) is written as shapes.
* In PNG and PDF, text is always the shapes of the engine.

# LaTeX Set by LeAnTeX
%%%
tag := "text-leantex"
%%%

{name}`PILean.TextEngine.tex` is the default engine. Each text is a short text of LaTeX, with
formulas in `$…$`. LeAnTeX sets it, and PILean draws the outlines of the glyphs of New Computer
Modern. The fonts are part of the program, so a figure needs no font file. The SVG, PDF and PNG
files have the glyphs as outlines, so they need no font either.

* The box is exact: the box of LeAnTeX in scaled points, divided by 65536. In a picture, the box
  is in points.
* Without a width, a text has its natural width. Its lines end only at `\\` and at the end of a
  paragraph. With a width (`textWidth` in a picture), the text is a paragraph of that width.
* The width of a box can be zero or negative (`a\hspace{-2em}b`). PILean then uses a width of
  zero for the layout.
* {name}`PILean.TextEngine.texSans` sets sans-serif text and sans-serif formulas.
  {name}`PILean.TextEngine.texFull` (`import PILean.Text.TeXFull`) can also set typewriter text.

```lean (name := texEx)
#eval TextEngine.tex.measure "$x^2 + y^2$" 10
#eval (TextEngine.tex.problem? "$x \\\\ y$" 10).isSome
#eval (TextEngine.tex.problem? "$x_1$" 10).isNone
```

```leanResult texEx
```

## Errors and Warnings
%%%
tag := "text-errors"
%%%

LeAnTeX can refuse a text. Some examples:

* a text that is longer or more complex than the limits of LeAnTeX
* a line that is wider than `\maxdimen`
* a formula that breaks its lines with `\\` outside an environment, such as `$x \\ y$`
* `_` or `^` outside a formula: write `$x_1$`, not `x_1`
* typewriter text with the default engine.

A text that LeAnTeX refuses is an error, wherever it is: a node, a label, a text along a path,
a marking, a title, a legend, a key of a motion. The figure is not written:
{name}`PILean.Picture.toSvg` gives the error, and `pilean-build` reports it. A text with a width
of lines that is not positive is an error of a picture too. Commands that link, load or style
something outside the text (`\href`, `\url`, `\includegraphics`, `\htmlClass`, `\htmlStyle`)
are errors.

A character that no font has is also an error: PILean does not draw a box in its place.

LeAnTeX also gives warnings: a line that is too wide, and a `%`
without a backslash (TeX starts a comment there, so the rest of the line is not set). Write `\%`
for a percent sign. A build reports the warnings of plots, plane figures, diagrams, graphs,
explorers, animations and motions. A picture has its warnings in its drawing
({name}`PILean.Picture.Drawing.warnings`).

## What a Theorem Can State
%%%
tag := "text-theorems"
%%%

The kernel of Lean cannot calculate a box of LeAnTeX: the measure of LeAnTeX is opaque. A theorem
about a figure is true for each measure. Thus a theorem can state the text of a node and the
positions that do not depend on a box. A theorem cannot state the size of a box, the glyphs, the
fonts or the pixels. The build of PILean checks that none of its theorems depends on the code
of LeAnTeX (`#assert_typesetter_opaque`). A package that uses PILean runs the same command on its
own modules to check its theorems.

## The Fonts
%%%
tag := "text-fonts"
%%%

Each program built with PILean contains 15 font files of New Computer Modern, and 4 more when it
imports `PILean.Text.TeXFull`. The fonts are distributed under the GUST Font License, which is
the LaTeX Project Public License. If you give such a program to other people, give them the
notice too ({name}`PILean.Text.TeX.fontNotice`, {name}`PILean.Text.TeX.writeFonts`). Run
`lake exe pilean-info --fonts` to show the notice and the license texts. Run
`lake exe pilean-info --fonts DIR` to also write the font files into the folder `DIR`.

# The Built-in Lettering
%%%
tag := "text-lettering"
%%%

{name}`PILean.TextEngine.lettering` is a single-stroke lettering drawn for PILean. It has 430
characters: ASCII, Latin-1, Greek, scripts, mathematical signs, arrows and typographic
punctuation. Its digits are tabular. Its stroke is 78/1000 of the size, and never thinner than a
pixel. It uses no font file. To select it, put `text := .lettering` in a style, or
`engine := .lettering` in the options of a picture. In a picture, the lettering reads simple
LaTeX as plain text. In the other kinds of figures, it draws each text as it is written, so a
label `$k$` shows its dollar signs.

```lean (name := letteringEx)
#eval TextEngine.lettering.measure "Lean 4" 12
#eval TextEngine.lettering.measure "0123456789" 12 ==
  TextEngine.lettering.measure "1111111111" 12
#eval (TextEngine.lettering.shape "αβγ → ∞" 20 1).strokes.cmds.size
```

```leanResult letteringEx
```

```lean
open PILean.Canvas in
/-- A line of lettering at three sizes, drawn as the engine's shapes. -/
def drawLettering (st : Style) : Shape :=
  let st := { st with text := TextEngine.lettering }
  let line (s : String) (size y : Float) : Shape :=
    let sh := st.text.shape s size 1
    .group #[.path sh.strokes none
        (some
          { ink := st.inkPrimary, width := sh.strokeWidth, cap := "round",
            join := "round" })]
      (Affine.translate 16 y)
  .group #[.path (rect 0 0 480 150) (some (.solid st.background)),
    line "Sphinx of black quartz, judge my vow." 22 40,
    line "∀ ε > 0, ∃ δ > 0 : |x − y| < δ → |f x − f y| < ε" 16 82,
    line "αβγδ ← → ⇒ ≤ ≥ ≠ ± × ÷ ∑ ∫ √ ∞ — “quoted” ½ ¼ ©" 13 120]
```

```lean -show
/-- The drawing `drawLettering` in the style of the page. -/
@[figure]
def lettering : PILeanManual.Drawing := { width := 480, height := 150, draw := drawLettering }
```

:::figure PILeanManual.TextGuide.lettering (alt := "Three lines of single-stroke lettering: the pangram 'Sphinx of black quartz, judge my vow.', the epsilon-delta definition of continuity in symbols, and a row of Greek letters, arrows and mathematical signs.")
:::

# Other Engines
%%%
tag := "text-engines"
%%%

You can put each value of {name}`PILean.TextEngine` into a style
(`{ Style.light with text := e }`). An engine whose strings are markup sets `native := false`.
Thus its text is never written as SVG text. It names its code and its data in `id`. Thus the
fingerprint of a figure changes when they change ({name}`PILean.Trust.rendererWith`).
