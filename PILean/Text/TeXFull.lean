/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeAnTeXFonts.Full
import PILean.Text.TeX

/-!
# Text set by LeAnTeX, with typewriter text

The engine of `PILean.Text.TeX` with all the fonts that LeAnTeX's loaders read
(`LeAnTeX.Fonts.builtinFull`): the fonts for figures and the typewriter faces of New Computer
Modern, so that `\texttt` and the typewriter family can be set. A program that imports this
module has the bytes of these fonts too (`LeAnTeX.Fonts.Full`); `import PILean` does not import
it.

## Main definitions

* `TextEngine.texFull`, `Text.TeX.fullFontNotice`.
-/

namespace PILean.TextEngine

/-- The engine of LeAnTeX with the fonts for figures and the typewriter fonts. -/
def texFull : TextEngine :=
  Text.TeX.engine LeAnTeX.Fonts.fullFiles .roman false "full; "

end PILean.TextEngine

/-- The statement that goes with the font files in a program that imports this module: the fonts
for figures and the typewriter fonts (`LeAnTeX.Fonts.fullFiles`). -/
def PILean.Text.TeX.fullFontNotice : String := LeAnTeX.Fonts.noticeFor LeAnTeX.Fonts.fullFiles
