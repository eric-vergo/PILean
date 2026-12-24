/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The examples that the manual can show

Each entry names the picture of an example, the modules of its declarations and the declarations.
`lake exe pilean-mathlib-export` writes one file for each entry.
-/

namespace PILeanMathlibExport

open Lean (Name)

/-- An example of `pilean-mathlib` for the manual. -/
structure Entry where
  /-- The name of the example: its pictures are `../examples/NAME.svg` and `NAME-dark.svg`. -/
  name : String
  /-- The modules that have the declarations. -/
  modules : List Name
  /-- The declarations of the mathematical object, in the order in which the manual shows them. -/
  objects : List Name
  /-- The figure that draws the object. -/
  figure : Name
  /-- The theorem that `figure_links` links to the figure. The manual shows its statement. -/
  «theorem» : Name

/-- The examples. -/
def entries : List Entry := [
  { name := "dihedral-subgroups"
    modules := [`PILeanMathlib.Examples.AlgebraFigures, `PILeanMathlib.Examples.Algebra]
    objects := [`PILeanMathlib.Examples.d4Subgroups]
    figure := `PILeanMathlib.Examples.d4SubgroupsFigure
    «theorem» := `PILeanMathlib.Examples.d4SubgroupsFigure_spec }]

end PILeanMathlibExport
