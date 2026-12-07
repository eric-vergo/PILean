/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import ExampleTrustLib

/-!
# A figure whose only link the site's table refuses

The link of `Example.refusedTitle` (by `figure_links_weak`, so that `#assert_figures_pinned` does
not check it) trusts the root `ExampleTrustLib` of the package `pilean-example-trust`. Here, where that root is the package's only module root in scope, the link
is accepted. The site's table of figures also imports the package's second root,
`ExampleTrustMore`, which the clause does not name. There PILean refuses the link, so the figure is
an illustration whose page says that PILean accepted no linked theorem for it.
-/

namespace Example

open PILean PILean.Diagram

/-- A diagram with a title from the trusted library. -/
@[figure]
def refusedTitle : Diagram := { marks := [], title := ExampleTrustLib.title }

/-- The figure, written out down to the definition of the library. -/
theorem refusedTitle_spec : refusedTitle = { marks := [], title := ExampleTrustLib.title } := rfl

figure_links_weak refusedTitle refusedTitle_spec trusting ExampleTrustLib

end Example
