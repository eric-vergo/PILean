/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A link whose statement takes the classification almost forever

The statement unfolds to a recursion over `2 ^ 64` steps. The link is written into PILean's
extension directly, as an author can, so the build does not classify it; its proof is not checked
by the kernel.
-/

open Lean Elab Tactic PILean PILean.Trust PILean.Diagram

namespace Fig.Slow

/-- A figure. -/
@[figure] def fig : Diagram := { marks := [], title := "slow" }

/-- `d = d`, after `2 ^ 64` steps of a recursion. -/
def slowProp (d : Diagram) : Prop :=
  Nat.rec (motive := fun _ => Prop) (d = d) (fun _ p => p) (2 ^ 64)

set_option debug.skipKernelTC true in
/-- A statement about the figure, with a proof term of another statement. -/
theorem spec : slowProp fig := by
  run_tac do
    let g ← getMainGoal
    g.assign (mkConst ``True.intro)
    replaceMainGoal []

run_cmd do
  let renderer ← Command.liftTermElabM do
    match ← rendererInstance ``ToOutputs ``fig with
    | .ok inst => pure (instanceConstants (← getEnv) inst)
    | .error m => throwError m
  modifyEnv (weakTheoremExt.addEntry · { fig := ``fig, thm := ``spec, renderer })

end Fig.Slow
