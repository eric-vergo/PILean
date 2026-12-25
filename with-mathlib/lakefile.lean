/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lake

/-!
# Objects of Mathlib as pictures of PILean

The library `PILeanMathlib`: pictures of objects of Mathlib, with theorems that say what they show,
and theorems on how near a plot is to the graph of a real function. The figures of a subject are in
`PILeanMathlib.Examples`, and their theorems beside them. The gallery generator
`pilean-mathlib-gallery` writes `examples/`; `pilean-mathlib-show` draws your own pictures;
`lake test` runs the checks.

PILean in the parent directory requires LeAnTeX. This package adds Mathlib at a fixed commit.
-/

open Lake DSL

require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
require pilean from ".."

package «pilean-mathlib» where
  allowNonModules := true
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`autoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩, ⟨`weak.linter.mathlibStandardSet, true⟩,
    -- the files' header has a licence line and an authors line, and no copyright line
    ⟨`weak.linter.style.header, false⟩]

@[default_target]
lean_lib PILeanMathlib

lean_lib PILeanMathlibTest

/-- The modules of the tests that no program imports: the calls for the objects of Mathlib, the labels
in the drawings of a group, and the first picture and the calls of the manual, checked by their
build. -/
lean_lib PILeanMathlibCalls where
  globs := #[.one `PILeanMathlibTest.Topalg, .one `PILeanMathlibTest.FirstPicture,
    .one `PILeanMathlibTest.ChapterCalls, .one `PILeanMathlibTest.GroupLabels]

/-- Writes the gallery `examples/*.svg` and `*.png`. It imports no module that imports Mathlib; it
reads the compiled modules of the pictures of objects of Mathlib when it runs. -/
lean_exe «pilean-mathlib-gallery» where
  root := `PILeanMathlibTest.Gallery
  supportInterpreter := true
  needs := #[PILeanMathlib]

/-- The test driver: `lake test` runs it from this folder. -/
@[test_driver]
lean_exe «pilean-mathlib-test» where
  root := `PILeanMathlibTest.Main
  supportInterpreter := true
  needs := #[PILeanMathlib, PILeanMathlibCalls]

/-- Draws pictures of compiled modules that import Mathlib, without linking Mathlib:
`lake exe pilean-mathlib-show DIR MODULE NAME…`. -/
lean_exe «pilean-mathlib-show» where
  root := `PILeanMathlibTest.Show
  supportInterpreter := true
