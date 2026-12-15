/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import Helper.Title

/-! # A figure whose link trusts a library of another package -/

open PILean PILean.Trust PILean.Diagram

namespace Fig.Trusting

/-- A figure titled by a definition of another package. -/
@[figure] def fig : Diagram := { marks := [], title := Helper.title }

/-- Its equation, which does not state the title's value: the link trusts `Helper`. -/
theorem fig_spec : fig = { marks := [], title := Helper.title } := rfl

figure_links fig fig_spec trusting Helper

end Fig.Trusting
