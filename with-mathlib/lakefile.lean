/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lake

/-!
# PILean's plots against the real numbers

The library `PILeanMathlib`: what it means, over the real numbers, for the polyline that PILean
draws through the exact samples of a function to be near the graph of a real function, and
theorems that bound the distance. `PILeanMathlib.Examples.SineFigure` is a figure (it needs
PILean only); `PILeanMathlib.Examples.Sine` is the theorem about it. The gallery generator
`pilean-mathlib-gallery` writes `examples/`; `lake test` runs the checks.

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
  needs := #[PILeanMathlib]

/-- Draws the figures of modules that import Mathlib, without linking Mathlib. -/
lean_exe «pilean-mathlib-show» where
  root := `PILeanMathlibTest.Show
  supportInterpreter := true
