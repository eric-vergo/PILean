/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The figures' stylesheet

One stylesheet for the figure blocks and the figures page. Colours come from the Blueprint's
tokens (`--bp-color-*`) when the page has them, with plain fallbacks for other Manual-genre
documents. A figure with a backdrop is laid over the backdrop's picture at the same size. The
dark picture of a figure (and of its backdrop) is shown when the page's root has
`data-theme="dark"`, or when the system prefers dark and the root does not have
`data-theme="light"`: the rules the Blueprint's and Verso's dark themes follow, without a script.
The fallback colours of the muted and faint text, rules and code panels, and the focus ring's
colour (`--pilean-focus`), follow the theme too: the muted and the faint text are at more than
4.5:1 against the page and the panel surface, and the focus ring at more than 3:1 against the
page, in the light and the dark theme; a code panel stays dark in the dark theme, where the code's
own text is light.
The `lean:` links are shown only when the root has `data-lean-links` (a viewer that handles them
sets it); otherwise the declaration is plain code. A caption and the figures page break a word
too long for the column anywhere rather than widen the page. A caption is the author's text,
shown as written: like every block of a page it is isolated from the text around it, so
direction controls in it reorder only the caption (the labels drawn in pictures drop them,
`Plane.labelText`).
The weaker standings `partial` and `conditional` are shown differently from `linked`: their
sections on a figure's page have a dashed rule, and their words there and the key in the source
line are in italics. Their labels tell them apart from each other. The key of a theorem not
checked (`uncheckedLabel`) is in italics too.
-/

namespace PILeanVerso

/-- The stylesheet of the figure blocks and the figures page. -/
def figureCss : String := include_str "../static/pilean-figure.css"

/-- The stylesheet of a figure's page (`PILeanVersoManual.Page`). The columns of a motion's grid of
stills take their least width from `--pilean-still-col`, which `PILeanVerso.stillColumnCss` sets
from the list's classes (`PILeanVerso.stillColumnClasses`). -/
def pageCss : String := include_str "../static/pilean-page.css"

end PILeanVerso
