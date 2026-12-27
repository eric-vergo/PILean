/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lake

/-!
# A Verso Blueprint with PILean figures

A small Blueprint project whose chapters show figures made by PILean, each the value of a Lean
declaration, some with a theorem that is linked to it: function and data plots, graphs and diagrams,
explorers, an animation and motions of plane figures shown inline. `PictureExample` holds the
figures and theorems, `ExampleBlueprint` the document, `example-blueprint` the site's generator;
`example-no-explorer` builds a second document (`ExampleBlueprint.NoExplorer`) without explorers.
-/

open Lake DSL

require «pilean-verso» from ".."

-- A library of the test tree that two figures' links trust (`tests/trustlib`).
require «pilean-example-trust» from "tests/trustlib"

package «pilean-verso-example» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- The figures and the theorems that are linked to them. -/
@[default_target]
lean_lib PictureExample

/-- The Blueprint document. -/
lean_lib ExampleBlueprint where
  leanOptions := #[⟨`experimental.module, true⟩]

/-- The adapter's checks (`lake test`). -/
@[test_driver]
lean_exe «example-test» where
  root := `ExampleTest

/-- The site's generator: `lake exe example-blueprint --output _out/site`. -/
lean_exe «example-blueprint» where
  root := `ExampleMain
  supportInterpreter := true

/-- The generator of a site of the example's figures without an explorer, whose pages carry
neither the explorers' script nor their stylesheet:
`lake exe example-no-explorer --output _out/no-explorer`. -/
lean_exe «example-no-explorer» where
  root := `NoExplorerMain
  supportInterpreter := true
