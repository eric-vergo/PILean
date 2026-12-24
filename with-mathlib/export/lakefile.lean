/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lake

/-!
# The example code of `pilean-mathlib` for the manual

The manual shows code of `pilean-mathlib` and does not build Mathlib. `lake exe
pilean-mathlib-export` writes this code with the kinds of its words into `../examples/code/`, and
`lake exe pilean-mathlib-export --check` compares the files with the code. `lake test` in the folder
above runs this check.

This is a package of its own because it needs SubVerso, which reads the kinds of the words. A
project that uses `pilean-mathlib` does not get SubVerso. The packages are in the folder of
`pilean-mathlib`, so Mathlib is there once.
-/

open Lake DSL

-- the commit that the manual uses, so both read one form of the highlighted code
require subverso from git "https://github.com/eric-vergo/subverso" @
  "a977dd60cc07c0c52def483cdffe47614ab640e6"
require «pilean-mathlib» from ".."

package «pilean-mathlib-export» where
  packagesDir := "../.lake/packages"
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩]

/-- The form of the stored code, which the manual reads with the same module. -/
lean_lib PILeanManualStored where
  srcDir := "../../manual"
  roots := #[`PILeanManual.StoredCode]

lean_lib PILeanMathlibExport

/-- Writes the stored code, or checks it with `--check`. -/
@[default_target]
lean_exe «pilean-mathlib-export» where
  root := `Main
  supportInterpreter := true
