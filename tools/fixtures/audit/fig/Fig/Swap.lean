/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILean
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Trust.Attr
import PILean.Trust.Build

/-!
# Compiled code that draws another picture than the kernel's term

The value of `short`, which the kernel checks, has a segment too short to see. A command then
replaces the compiled code of `short` and of its value by the code of a picture whose segments are
both long, in the `.olean` file that Lean writes. The build checks its compiled code against the
kernel's term and refuses the table of figures; the audit rebuilds the picture from the kernel's
term, runs none of this code, and does not establish the label.
-/

open PILean PILean.Picture PILean.Trust

namespace Fig.Swap

/-- A segment that is seen and a segment too short to see. -/
@[noinline] def shortValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(2, 0) at(2 + 1 / 10000, 0)]
  view := some ((-1, -1), (5, 2))

/-- What the replaced code gives: both segments long. -/
def shownValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(2, 0) at(3, 0)]
  view := some ((-1, -1), (5, 2))

/-- A figure. -/
@[figure, noinline] def short : Picture Rat := shortValue

/-- Its equation. -/
theorem short_spec : short = shortValue ∧ figure_pins% short := ⟨rfl, by figure_pins⟩

figure_links short short_spec

-- The compiled code of `short` and of `shortValue` replaced by that of `shownValue`.
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let some d := Lean.IR.findEnvDecl env ``shownValue | throwError "no IR for shownValue"
  for n in [``shortValue, ``short] do
    let d' : Lean.IR.Decl := match d with
      | .fdecl _ xs ty b info => .fdecl n xs ty b info
      | x => x
    Lean.modifyEnv (Lean.IR.declMapExt.addEntry · d')

/-- info: 2 -/
#guard_msgs in
#eval short.elems.length

/--
error: figures%: the picture of Fig.Swap.short has the standing linked, but its compiled code gives another picture than the kernel's term of its value
-/
#guard_msgs in
#eval (figures% : Array FigureEntry).size

end Fig.Swap
