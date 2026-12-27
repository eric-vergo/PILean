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

/-- The examples. -/
def entries : List Entry := [
  { name := "lie-e8"
    modules := [`PILeanMathlib.Examples.LieTheoryFigures]
    objects := [`PILeanMathlib.Examples.e8]
    figure := `PILeanMathlib.Examples.e8Figure },
  { name := "lie-g2-roots"
    modules := [`PILeanMathlib.Examples.LieTheoryFigures]
    objects := [`PILeanMathlib.Examples.g2]
    figure := `PILeanMathlib.Examples.g2RootsFigure },
  { name := "permutohedron"
    modules := [`PILeanMathlib.Examples.FiniteFigures]
    objects := [`PILeanMathlib.Examples.swapGraph, `PILeanMathlib.Examples.corners,
      `PILeanMathlib.Examples.project]
    figure := `PILeanMathlib.Examples.permutohedronFigure },
  { name := "subgroups-d6"
    modules := [`PILeanMathlib.Examples.LatticeFigures]
    objects := [`PILeanMathlib.Examples.hexagonSubgroups]
    figure := `PILeanMathlib.Examples.hexagonSubgroupsFigure },
  { name := "gamma-3"
    modules := [`PILeanMathlib.Examples.ModularFigures]
    objects := [`PILeanMathlib.Examples.levelThree]
    figure := `PILeanMathlib.Examples.levelThreeFigure },
  { name := "lie-dual-roots"
    modules := [`PILeanMathlib.Examples.LieTheoryFigures]
    objects := [`PILeanMathlib.Examples.b2]
    figure := `PILeanMathlib.Examples.dualRootsFigure },
  { name := "divisors-360"
    modules := [`PILeanMathlib.Examples.LatticeFigures]
    objects := [`PILeanMathlib.Examples.divisorLattice]
    figure := `PILeanMathlib.Examples.divisorLatticeFigure },
  { name := "galois-cubic"
    modules := [`PILeanMathlib.Examples.GaloisFigures]
    objects := [`PILeanMathlib.Examples.rootSubgroups, `PILeanMathlib.Examples.cubicFieldNames,
      `PILeanMathlib.Examples.cubicFields]
    figure := `PILeanMathlib.Examples.galoisFigure },
  { name := "dfa-multiples-of-three"
    modules := [`PILeanMathlib.Examples.ObjectFigures]
    objects := [`PILeanMathlib.Examples.div3]
    figure := `PILeanMathlib.Examples.div3Figure },
  { name := "excluded-middle"
    modules := [`PILeanMathlib.Examples.LogicFigures]
    objects := [`PILeanMathlib.Examples.excludedMiddleProof]
    figure := `PILeanMathlib.Examples.excludedMiddleFigure },
  { name := "linear-system"
    modules := [`PILeanMathlib.Examples.ObjectFigures]
    objects := [`PILeanMathlib.Examples.systemMatrix, `PILeanMathlib.Examples.systemRight]
    figure := `PILeanMathlib.Examples.systemFigure },
  { name := "triangle-centers"
    modules := [`PILeanMathlib.Examples.TriangleFigures]
    objects := [`PILeanMathlib.Examples.scalene]
    figure := `PILeanMathlib.Examples.centersFigure },
  { name := "finset-voronoi"
    modules := [`PILeanMathlib.Examples.PointSetFigures]
    objects := [`PILeanMathlib.Examples.sites]
    figure := `PILeanMathlib.Examples.voronoiFigure },
  { name := "moebius-powers"
    modules := [`PILeanMathlib.Examples.MoebiusFigures]
    objects := [`PILeanMathlib.Examples.slide, `PILeanMathlib.Examples.slideCenter,
      `PILeanMathlib.Examples.slideRim, `PILeanMathlib.Examples.slideStart,
      `PILeanMathlib.Examples.slideEnd, `PILeanMathlib.Examples.slideTile,
      `PILeanMathlib.Examples.slidePowers]
    figure := `PILeanMathlib.Examples.slideFigure },
  { name := "continued-fraction"
    modules := [`PILeanMathlib.Examples.FareyFigures]
    objects := [`PILeanMathlib.Examples.ratio]
    figure := `PILeanMathlib.Examples.continuedFractionFigure },
  { name := "monoid-object"
    modules := [`PILeanMathlib.Examples.ObjectFigures]
    objects := [`PILeanMathlib.Examples.mulLeftHom, `PILeanMathlib.Examples.mulRightHom,
      `PILeanMathlib.Examples.oneMulHom, `PILeanMathlib.Examples.mulOneHom]
    figure := `PILeanMathlib.Examples.monoidObject },
  { name := "braid-words"
    modules := [`PILeanMathlib.Examples.ObjectFigures]
    objects := [`PILeanMathlib.Examples.artinLeft, `PILeanMathlib.Examples.artinRight,
      `PILeanMathlib.Examples.threeGens]
    figure := `PILeanMathlib.Examples.braidWords },
  { name := "sine-plot"
    modules := [`PILeanMathlib.Examples.SineFigure]
    objects := [`PILeanMathlib.Examples.sineTaylor, `PILeanMathlib.Examples.lo,
      `PILeanMathlib.Examples.hi, `PILeanMathlib.Examples.steps,
      `PILeanMathlib.Examples.sineSeries]
    figure := `PILeanMathlib.Examples.sineFigure }]

end PILeanMathlibExport
