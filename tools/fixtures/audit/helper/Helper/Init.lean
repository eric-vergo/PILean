/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# An initializer of a second package of the figure's author

It runs wherever its module is imported with initializers. When the variable
`PILEAN_AUDIT_MARKER_DIR` names a folder, it writes the file `init` there.
-/

initialize do
  if let some d ← IO.getEnv "PILEAN_AUDIT_MARKER_DIR" then
    IO.FS.writeFile (System.FilePath.mk d / "init") "the initializer ran"
