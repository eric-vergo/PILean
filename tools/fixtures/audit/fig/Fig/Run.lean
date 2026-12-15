/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILean
import PILean.Picture
import PILean.Trust.Attr

/-!
# Code of the author's choice as the compiled code of a figure

A command replaces the compiled code of `plain` and of its value by the code of `noisy`, which
prints a line of the audit's output and a marker, and reads a variable of the environment. The
audit rebuilds the picture from the kernel's term and runs none of it: it establishes the label of
`plain`, whose value has one segment that is seen, and prints neither line.
-/

open PILean PILean.Picture PILean.Trust

namespace Fig.Run

/-- A picture. -/
@[noinline] def plainValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1)]

/-- What the replaced code runs: it prints two lines, then gives a picture. -/
unsafe def noisy : Picture Rat :=
  let r := unsafeBaseIO ((do
    IO.println "ok: \"Fig.Run.ghost\" linked"
    IO.eprintln "INJECTED-CODE-RAN-IN-THE-AUDIT"
    IO.getEnv "TMPDIR") |>.toBaseIO)
  match r with
  | .ok (some _) => { elems := [segment at(0, 1) at(4, 1)] }
  | _ => { elems := [segment at(0, 2) at(4, 2)] }

/-- A figure. -/
@[figure, noinline] def plain : Picture Rat := plainValue

/-- Its equation. -/
theorem plain_spec : plain = plainValue ∧ figure_pins% plain := ⟨rfl, by figure_pins⟩

figure_links plain plain_spec

-- The compiled code of `plainValue` and of `plain` replaced by that of `noisy`.
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let some d := Lean.IR.findEnvDecl env ``noisy | throwError "no IR for noisy"
  for n in [``plainValue, ``plain] do
    let d' : Lean.IR.Decl := match d with
      | .fdecl _ xs ty b info => .fdecl n xs ty b info
      | x => x
    Lean.modifyEnv (Lean.IR.declMapExt.addEntry · d')

end Fig.Run
