/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.Automaton
import PILeanMathlib.Braid
import PILeanMathlib.CartanMatrix
import PILeanMathlib.Category
import PILeanMathlib.ApproximantPlot
import PILeanMathlib.Coloring
import PILeanMathlib.Combinatorics
import PILeanMathlib.ConvexHull
import PILeanMathlib.Covering
import PILeanMathlib.Coxeter
import PILeanMathlib.Enumeration
import PILeanMathlib.ExactField
import PILeanMathlib.Examples.AlgebraFigures
import PILeanMathlib.Examples.AnalyticFigures
import PILeanMathlib.Examples.CategoryFigures
import PILeanMathlib.Examples.CombinatoricsFigures
import PILeanMathlib.Examples.Enumeration
import PILeanMathlib.Examples.FareyFigures
import PILeanMathlib.Examples.FiniteFigures
import PILeanMathlib.Examples.GaloisFigures
import PILeanMathlib.Examples.GeometryCalls
import PILeanMathlib.Examples.HyperbolicFigures
import PILeanMathlib.Examples.LatticeFigures
import PILeanMathlib.Examples.LieTheoryFigures
import PILeanMathlib.Examples.LogicCalls
import PILeanMathlib.Examples.LogicFigures
import PILeanMathlib.Examples.ModularFigures
import PILeanMathlib.Examples.MoebiusFigures
import PILeanMathlib.Examples.NewtonFigures
import PILeanMathlib.Examples.NumberTheoryFigures
import PILeanMathlib.Examples.ObjectFigures
import PILeanMathlib.Examples.PointSetFigures
import PILeanMathlib.Examples.RealFigures
import PILeanMathlib.Examples.SimplicialFigures
import PILeanMathlib.Examples.SineFigure
import PILeanMathlib.Examples.TopologyFigures
import PILeanMathlib.Examples.TriangleFigures
import PILeanMathlib.Farey
import PILeanMathlib.FiniteOrder
import PILeanMathlib.Galois
import PILeanMathlib.Grammar
import PILeanMathlib.Graph
import PILeanMathlib.Group
import PILeanMathlib.LinearSystem
import PILeanMathlib.MatrixTable
import PILeanMathlib.ModularDomain
import PILeanMathlib.MoebiusDrawings
import PILeanMathlib.MoebiusMap
import PILeanMathlib.NewtonPolygon
import PILeanMathlib.PictureNames
import PILeanMathlib.Quiver
import PILeanMathlib.RealCyc
import PILeanMathlib.RealCyc.Field
import PILeanMathlib.RealCyc.Polynomial
import PILeanMathlib.RealCyc.Sign
import PILeanMathlib.RealCyc.Sqrt
import PILeanMathlib.RealValue
import PILeanMathlib.RootSystem
import PILeanMathlib.SimplicialComplex
import PILeanMathlib.SpectralGrading
import PILeanMathlib.StringDiagram
import PILeanMathlib.StringDiagramRead
import PILeanMathlib.SubgroupLattice
import PILeanMathlib.Trees
import PILeanMathlib.Triangle
import PILeanMathlib.Voronoi

/-!
# The axioms of the library, checked by the build

`#assert_standard_axioms PILeanMathlib` goes through every declaration of every module of this
library and fails, and with it the build, if one of them is an axiom or depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` or a `native_decide` would add such
an axiom, and an `axiom` declared in one of the modules is reported whether anything uses it or not.
The check walks the modules, not a list of names, so a new declaration is covered without a change
here.

`#assert_modules_imported PILeanMathlib` fails unless every file below the folder
`PILeanMathlib` is one of the modules this file imports (or this file), so that no module of the
library is outside the check.

The commands are PILean's (`PILean.Trust.Attr`), the same that check PILean itself.
-/

open Lean Elab Command PILean.Trust

-- The checks are commands that run when this file is built; Mathlib's style keeps `#`-commands
-- out of its own sources, which are not checks of this kind.
set_option linter.hashCommand false

namespace PILeanMathlib

-- An axiom declared in a module of this library is reported even when nothing uses it, and so
-- is a theorem that uses one. The declarations are made and checked inside
-- `withoutModifyingEnv`, so they are not part of this module.
#guard_msgs in
run_cmd do
  let bad ← withoutModifyingEnv do
    let (bare, usesIt) :=
      (mkIdent `_root_.PILeanMathlib.Planted.bare, mkIdent `_root_.PILeanMathlib.Planted.usesIt)
    elabCommand (← `(axiom $bare : 1 = 2))
    elabCommand (← `(theorem $usesIt : 1 = 2 := $(mkIdent `PILeanMathlib.Planted.bare)))
    liftCoreM (nonStandardAxioms (`PILeanMathlib).isPrefixOf)
  for p in [(`PILeanMathlib.Planted.bare, `PILeanMathlib.Planted.bare),
      (`PILeanMathlib.Planted.usesIt, `PILeanMathlib.Planted.bare)] do
    unless bad.contains p do throwError "{p.2} was not reported for {p.1}"

#assert_modules_imported PILeanMathlib

#assert_standard_axioms PILeanMathlib

end PILeanMathlib
