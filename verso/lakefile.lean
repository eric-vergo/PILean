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
  "81e03c895050c0db85c1931d5b783c08bc612ae7"
require verso from git "https://github.com/eric-vergo/verso" @
  "4bcda3e76c851d9035cf4c59f62fff3e32834695"
require VersoBlueprint from git "https://github.com/eric-vergo/verso-blueprint.git" @
  "11afe5e30105914a412551f4e0c042710345c459"
require pilean from ".."
require «pilean-verso-manual» from "manual"

-- `warningAsError`: a warning in this package's own modules fails the build; `lake build
-- --wfail` would also fail on the deprecation warnings of the pinned Verso Blueprint.
package «pilean-verso» where
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

@[default_target]
lean_lib PILeanVerso
