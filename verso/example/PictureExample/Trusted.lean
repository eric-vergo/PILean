/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import ExampleTrustLib
import ExampleTrustMore

/-!
# A figure drawn from a library that its link trusts

The title and the description of `Example.trustedTitle` come from the two roots of the package
`pilean-example-trust` (`tests/trustlib`). Its theorem does not state their values: the link trusts
the package with a clause `trusting ExampleTrustLib, ExampleTrustMore`, so the figure is linked,
and its page and records name the package beside each root.
-/

namespace Example

open PILean PILean.Diagram

/-- A diagram with a title and a description from a trusted library. -/
@[figure]
def trustedTitle : Diagram :=
  { marks := [], title := ExampleTrustLib.title, description := ExampleTrustMore.note }

/-- The figure, written out down to the definitions of the trusted library. -/
theorem trustedTitle_spec : trustedTitle =
    { marks := [], title := ExampleTrustLib.title, description := ExampleTrustMore.note } :=
  rfl

figure_links trustedTitle trustedTitle_spec trusting ExampleTrustLib, ExampleTrustMore

end Example
