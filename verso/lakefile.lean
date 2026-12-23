/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lake

/-!
# PILean figures in Verso documents

The library `PILeanVerso` puts PILean figures into Verso Manual-genre documents and Verso
Blueprint sites: the directive `figure`, the figures page, and the generator wrapper that renders
every figure a document uses, writes the files with a manifest and checks them.

PILean in the parent directory requires LeAnTeX. This package adds Verso, SubVerso and
Verso Blueprint at fixed commits. What it shares with the adapter for plain Verso manuals
(rendering, light and dark outputs, the table of figures, the stylesheet, the records, checks and
HTML of a figure block) is the package `pilean-verso-manual` in the folder `manual/`.
-/

open Lake DSL

-- Verso Blueprint and the Verso and SubVerso revisions it is built against: the Lean 4.36.0 line
-- of each, at the revisions downstream projects use.
require subverso from git "https://github.com/eric-vergo/subverso" @
  "a977dd60cc07c0c52def483cdffe47614ab640e6"
require verso from git "https://github.com/eric-vergo/verso" @
  "9d7378959389dd1c2b5af27c95ba552feba8c36d"
require VersoBlueprint from git "https://github.com/eric-vergo/verso-blueprint.git" @
  "c9dc314cc0db0adf973583c4844c4db2bcd9d6c0"
require pilean from ".."
require «pilean-verso-manual» from "manual"

-- `warningAsError`: a warning in this package's own modules fails the build; `lake build
-- --wfail` would also fail on the deprecation warnings of the pinned Verso Blueprint.
package «pilean-verso» where
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

@[default_target]
lean_lib PILeanVerso
