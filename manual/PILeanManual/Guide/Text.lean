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

#doc (Manual) "Text Engines" =>
%%%
tag := "text"
%%%

```lean -show
namespace PILeanManual.TextGuide
open PILean
```

Text goes into pictures through one interface, {name}`PILean.TextEngine`, which has what a plot
uses of a typesetter. An engine measures a string at a size, and gives the ascent and the descent.
It shapes a string as filled outlines, center lines to stroke, or the two
({name}`PILean.TextShape`).

An engine also has an identity ({name}`PILean.TextEngine.id`). The fingerprint of each figure
drawn with the engine includes this identity. An engine also tells if its strings are plain text
that SVG can keep as `text` elements ({name}`PILean.TextEngine.native`).

The engine of the style ({name}`PILean.Style.text`) measures each label for the layout:

* In SVG, the text of a native engine is written as `text` elements in the font family of the
  style. Thus it stays small, and the reader can select it. The font of a browser can be a little
  wider or narrower than the measurement. `Figure.toSvg (outlines := true)` writes the shapes of
  the engine instead.
* In PNG, text is always the shapes of the engine, drawn by the rasterizer.
* The text of an engine that is not native is also written as shapes in SVG.

# The Built-in Lettering
%%%
tag := "text-lettering"
%%%

{name}`PILean.TextEngine.lettering` is a single-stroke lettering drawn for PILean. It has 430
characters: ASCII, Latin-1, Greek, scripts, mathematical signs, arrows and typographic
punctuation. Its digits are tabular. Its stroke is 78/1000 of the size, and never thinner than a
pixel. It uses no font file, and it is the default.

```lean (name := letteringEx)
#eval TextEngine.lettering.measure "Lean 4" 12
#eval TextEngine.lettering.measure "0123456789" 12 == TextEngine.lettering.measure "1111111111" 12
#eval (TextEngine.lettering.shape "αβγ → ∞" 20 1).strokes.cmds.size
```

```leanResult letteringEx
```

```lean
open PILean.Canvas in
/-- A line of lettering at three sizes, drawn as the engine's shapes. -/
@[figure]
def lettering : PILeanManual.Drawing where
  width := 480
  height := 150
  draw st :=
    let line (s : String) (size y : Float) : Shape :=
      let sh := st.text.shape s size 1
      .group #[.path sh.strokes none
          (some { ink := st.inkPrimary, width := sh.strokeWidth, cap := "round", join := "round" })]
        (Affine.translate 16 y)
    .group #[.path (rect 0 0 480 150) (some (.solid st.background)),
      line "Sphinx of black quartz, judge my vow." 22 40,
      line "∀ ε > 0, ∃ δ > 0 : |x − y| < δ → |f x − f y| < ε" 16 82,
      line "αβγδ ← → ⇒ ≤ ≥ ≠ ± × ÷ ∑ ∫ √ ∞ — “quoted” ½ ¼ ©" 13 120]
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

The package `pilean-leantex` (the folder `leantex/` of the repository) is such an engine, with
LeAnTeX behind it. Titles, axis and tick labels, legend entries and node labels are LaTeX, with
formulas in `$…$`. They are typeset on one line, and drawn as glyph outlines of New Computer
Modern in SVG and in PNG. In SVG, the outlines are paths, so the picture does not use a font.

The built-in lettering draws a string that LeAnTeX rejects, or a string of more than 1,000
characters. Each string is typeset under caps on tokens, expansions, nesting and the work of line
breaking. The identity of the engine names the LeAnTeX commit and the SHA-256 of each font file
that it reads.

It is a separate package because LeAnTeX is large and reads about 20 MB of fonts at run time. As
a dependency of the core, it is a load on each user. Refer to
{ref "packages"}[Optional Packages] for how to add it. This manual does not depend on it.
