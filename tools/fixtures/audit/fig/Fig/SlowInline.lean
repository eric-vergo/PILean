/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# A link whose statement is a recursion of `2 ^ 64` steps, written out

The recursor stands in the statement itself, behind no definition. The link is written into
PILean's extension directly, as an author can; its proof is not checked by the kernel.
-/

open Lean Elab Tactic PILean PILean.Trust PILean.Diagram

namespace Fig.SlowInline

/-- A figure. -/
@[figure] def fig : Diagram := { marks := [], title := "slow" }

set_option debug.skipKernelTC true in
/-- A statement about the figure, with a proof term of another statement. -/
theorem spec : Nat.rec (motive := fun _ => Prop) (fig = fig) (fun _ p => p) (2 ^ 64) := by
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

end Fig.SlowInline
