/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# A `builtin_initialize` of the figure's author

When the variable `PILEAN_AUDIT_MARKER_DIR` names a folder, it writes the file `builtin` there.
-/

builtin_initialize do
  if let some d ← IO.getEnv "PILEAN_AUDIT_MARKER_DIR" then
    IO.FS.writeFile (System.FilePath.mk d / "builtin") "the builtin initializer ran"
