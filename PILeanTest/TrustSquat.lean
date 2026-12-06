/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import Lake.CLI.Help

/-!
# A figure drawn by a module of Lean's own libraries

The figure's title is `Lake.usage`, a definition of the toolchain's module `Lake.CLI.Help`.
With the toolchain's file of that module, the module is trusted and the link is accepted. The test
driver also compiles this file with another `Lake/CLI/Help.olean` first on the search path, one
that no Lake package built and whose `Lake.usage` has `@[implemented_by]`
(`PILeanTest.TrustBoundary.squatChecks`). Then the module is not the toolchain's file, so it is not
trusted, the picture check walks it, and the link is refused.
-/

namespace PILeanTest.TrustSquat

open PILean PILean.Diagram

/-- A figure with a title from the toolchain. -/
@[figure] def fig : Diagram := { marks := [], title := Lake.usage }

/-- The figure, written out down to the toolchain's definition. -/
theorem fig_spec : fig = { marks := [], title := Lake.usage } := rfl

figure_links fig fig_spec

end PILeanTest.TrustSquat
