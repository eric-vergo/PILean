/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import Helper.Fact
import Helper.Title

/-! # A figure whose theorem rests on a fact of a library that its link trusts -/

open PILean PILean.Trust PILean.Diagram

namespace Fig.TrustAxiom

/-- A figure titled by a definition of another package. -/
@[figure] def fig : Diagram := { marks := [], title := Helper.title }

/-- Its equation, whose proof uses `Helper.fact`. -/
theorem fig_spec : fig = { marks := [], title := Helper.title } :=
  (fun (_ : (1 : Nat) = 1) => rfl) Helper.fact

figure_links fig fig_spec trusting Helper

end Fig.TrustAxiom
