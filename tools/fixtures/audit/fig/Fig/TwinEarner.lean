/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Fig.TwinFig

/-!
# A private theorem that its declaration names `Fig.Twin.fig_spec`: a false equation of the figure
that the kernel never checked

The check of a build gives it the class `linked`: it cannot tell that the kernel never checked the
proof.
-/

open Lean Elab Tactic PILean PILean.Trust PILean.Diagram

namespace Fig.Twin

set_option debug.skipKernelTC true in
/-- A false equation of the figure, with a proof term of another statement. -/
private theorem fig_spec : fig = { marks := [], title := "lie" } := by
  run_tac do
    let g ← getMainGoal
    g.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Diagram) (mkConst ``fig))
    replaceMainGoal []

figure_links_weak fig fig_spec

end Fig.Twin
