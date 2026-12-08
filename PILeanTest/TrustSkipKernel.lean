/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A link to a theorem that the kernel never checked

Under the option `debug.skipKernelTC`, Lean adds a declaration without the kernel's check. Here a
false equation of a figure is "proved" so, and `figure_links` links it: the check in the build
cannot tell. `pilean-audit` sends everything that the figure's standing rests on to the kernel
again and reports this one (`PILeanTest.AuditChecks.selfCheckChecks`). No other test module imports
this one, so no table of figures shows its figure.
-/

namespace PILeanTest.TrustSkipKernel

open Lean Elab Tactic PILean PILean.Diagram

/-- A figure whose title is "the true title". -/
@[figure] def fig : Diagram := { marks := [], title := "the true title" }

set_option debug.skipKernelTC true in
/-- A false equation of the figure, with a proof term of another statement. -/
theorem fig_spec : fig = { marks := [], title := "a false title" } := by
  run_tac do
    let g ← getMainGoal
    g.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Diagram) (mkConst ``fig))
    replaceMainGoal []

figure_links fig fig_spec

end PILeanTest.TrustSkipKernel
