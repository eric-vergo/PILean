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
  { name := "lie-e8"
    modules := [`PILeanMathlib.Examples.LieTheoryFigures, `PILeanMathlib.Examples.LieTheory]
    objects := [`PILeanMathlib.Examples.e8]
    figure := `PILeanMathlib.Examples.e8Figure
    «theorem» := `PILeanMathlib.Examples.e8Figure_spec },
  { name := "lie-g2-roots"
    modules := [`PILeanMathlib.Examples.LieTheoryFigures, `PILeanMathlib.Examples.LieTheory]
    objects := [`PILeanMathlib.Examples.g2]
    figure := `PILeanMathlib.Examples.g2RootsFigure
    «theorem» := `PILeanMathlib.Examples.g2RootsFigure_spec },
  { name := "permutohedron"
    modules := [`PILeanMathlib.Examples.FiniteFigures, `PILeanMathlib.Examples.Finite]
    objects := [`PILeanMathlib.Examples.swapGraph, `PILeanMathlib.Examples.corners,
      `PILeanMathlib.Examples.project]
    figure := `PILeanMathlib.Examples.permutohedronFigure
    «theorem» := `PILeanMathlib.Examples.permutohedronFigure_spec },
  { name := "subgroups-d6"
    modules := [`PILeanMathlib.Examples.LatticeFigures, `PILeanMathlib.Examples.Lattice]
    objects := [`PILeanMathlib.Examples.hexagonSubgroups]
    figure := `PILeanMathlib.Examples.hexagonSubgroupsFigure
    «theorem» := `PILeanMathlib.Examples.hexagonSubgroupsFigure_spec },
  { name := "gamma-3"
    modules := [`PILeanMathlib.Examples.ModularFigures, `PILeanMathlib.Examples.Modular]
    objects := [`PILeanMathlib.Examples.levelThree]
    figure := `PILeanMathlib.Examples.levelThreeFigure
    «theorem» := `PILeanMathlib.Examples.levelThreeFigure_spec },
  { name := "lie-dual-roots"
    modules := [`PILeanMathlib.Examples.LieTheoryFigures, `PILeanMathlib.Examples.LieTheory]
    objects := [`PILeanMathlib.Examples.b2]
    figure := `PILeanMathlib.Examples.dualRootsFigure
    «theorem» := `PILeanMathlib.Examples.dualRootsFigure_spec },
  { name := "divisors-360"
    modules := [`PILeanMathlib.Examples.LatticeFigures, `PILeanMathlib.Examples.Lattice]
    objects := [`PILeanMathlib.Examples.divisorLattice]
    figure := `PILeanMathlib.Examples.divisorLatticeFigure
    «theorem» := `PILeanMathlib.Examples.divisorLatticeFigure_spec },
  { name := "galois-cubic"
    modules := [`PILeanMathlib.Examples.GaloisFigures, `PILeanMathlib.Examples.Galois]
    objects := [`PILeanMathlib.Examples.rootSubgroups, `PILeanMathlib.Examples.cubicFieldNames,
      `PILeanMathlib.Examples.cubicFields]
    figure := `PILeanMathlib.Examples.galoisFigure
    «theorem» := `PILeanMathlib.Examples.galoisFigure_spec },
  { name := "dfa-multiples-of-three"
    modules := [`PILeanMathlib.Examples.ObjectFigures, `PILeanMathlib.Examples.Object]
    objects := [`PILeanMathlib.Examples.div3]
    figure := `PILeanMathlib.Examples.div3Figure
    «theorem» := `PILeanMathlib.Examples.div3Figure_spec },
  { name := "excluded-middle"
    modules := [`PILeanMathlib.Examples.LogicFigures, `PILeanMathlib.Examples.Logic]
    objects := [`PILeanMathlib.Examples.excludedMiddleProof]
    figure := `PILeanMathlib.Examples.excludedMiddleFigure
    «theorem» := `PILeanMathlib.Examples.excludedMiddleFigure_spec },
  { name := "linear-system"
    modules := [`PILeanMathlib.Examples.ObjectFigures, `PILeanMathlib.Examples.Object]
    objects := [`PILeanMathlib.Examples.systemMatrix, `PILeanMathlib.Examples.systemRight]
    figure := `PILeanMathlib.Examples.systemFigure
    «theorem» := `PILeanMathlib.Examples.systemFigure_spec },
  { name := "triangle-centers"
    modules := [`PILeanMathlib.Examples.TriangleFigures, `PILeanMathlib.Examples.Triangle]
    objects := [`PILeanMathlib.Examples.scalene]
    figure := `PILeanMathlib.Examples.centersFigure
    «theorem» := `PILeanMathlib.Examples.centersFigure_spec },
  { name := "finset-voronoi"
    modules := [`PILeanMathlib.Examples.PointSetFigures, `PILeanMathlib.Examples.PointSet]
    objects := [`PILeanMathlib.Examples.sites]
    figure := `PILeanMathlib.Examples.voronoiFigure
    «theorem» := `PILeanMathlib.Examples.voronoiFigure_spec },
  { name := "moebius-powers"
    modules := [`PILeanMathlib.Examples.MoebiusFigures, `PILeanMathlib.Examples.Moebius]
    objects := [`PILeanMathlib.Examples.slide, `PILeanMathlib.Examples.slideCenter,
      `PILeanMathlib.Examples.slideRim, `PILeanMathlib.Examples.slideStart,
      `PILeanMathlib.Examples.slideEnd, `PILeanMathlib.Examples.slideTile,
      `PILeanMathlib.Examples.slidePowers]
    figure := `PILeanMathlib.Examples.slideFigure
    «theorem» := `PILeanMathlib.Examples.slideFigure_spec },
  { name := "continued-fraction"
    modules := [`PILeanMathlib.Examples.FareyFigures, `PILeanMathlib.Examples.Farey]
    objects := [`PILeanMathlib.Examples.ratio]
    figure := `PILeanMathlib.Examples.continuedFractionFigure
    «theorem» := `PILeanMathlib.Examples.continuedFractionFigure_spec },
  { name := "monoid-object"
    modules := [`PILeanMathlib.Examples.ObjectFigures, `PILeanMathlib.Examples.Object]
    objects := [`PILeanMathlib.Examples.mulLeftHom, `PILeanMathlib.Examples.mulRightHom,
      `PILeanMathlib.Examples.oneMulHom, `PILeanMathlib.Examples.mulOneHom]
    figure := `PILeanMathlib.Examples.monoidObject
    «theorem» := `PILeanMathlib.Examples.monoidObject_spec },
  { name := "braid-words"
    modules := [`PILeanMathlib.Examples.ObjectFigures, `PILeanMathlib.Examples.Object]
    objects := [`PILeanMathlib.Examples.artinLeft, `PILeanMathlib.Examples.artinRight,
      `PILeanMathlib.Examples.threeGens]
    figure := `PILeanMathlib.Examples.braidWords
    «theorem» := `PILeanMathlib.Examples.braidWords_spec },
  { name := "sine-proved"
    modules := [`PILeanMathlib.Examples.SineFigure, `PILeanMathlib.Examples.Sine]
    objects := [`PILeanMathlib.Examples.sineTaylor, `PILeanMathlib.Examples.lo,
      `PILeanMathlib.Examples.hi, `PILeanMathlib.Examples.steps,
      `PILeanMathlib.Examples.sineSeries]
    figure := `PILeanMathlib.Examples.sineFigure
    «theorem» := `PILeanMathlib.Examples.sineFigure_spec }]

end PILeanMathlibExport
