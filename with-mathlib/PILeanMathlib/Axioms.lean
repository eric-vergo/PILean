/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILean.Trust.Opacity
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.Automaton
import PILeanMathlib.Braid
import PILeanMathlib.Cantor
import PILeanMathlib.CartanMatrix
import PILeanMathlib.Category
import PILeanMathlib.CertifiedPlot
import PILeanMathlib.CertifiedPlotBound
import PILeanMathlib.Coloring
import PILeanMathlib.Combinatorics
import PILeanMathlib.ConvexHull
import PILeanMathlib.Covering
import PILeanMathlib.Coxeter
import PILeanMathlib.Distribution
import PILeanMathlib.Enumeration
import PILeanMathlib.ExactField
import PILeanMathlib.ExactPlot
import PILeanMathlib.Examples.Algebra
import PILeanMathlib.Examples.AlgebraFigures
import PILeanMathlib.Examples.Analytic
import PILeanMathlib.Examples.AnalyticFigures
import PILeanMathlib.Examples.Category
import PILeanMathlib.Examples.CategoryFigures
import PILeanMathlib.Examples.Combinatorics
import PILeanMathlib.Examples.CombinatoricsFigures
import PILeanMathlib.Examples.Complex
import PILeanMathlib.Examples.Enumeration
import PILeanMathlib.Examples.Explorers
import PILeanMathlib.Examples.Farey
import PILeanMathlib.Examples.FareyFigures
import PILeanMathlib.Examples.Finite
import PILeanMathlib.Examples.FiniteFigures
import PILeanMathlib.Examples.Galois
import PILeanMathlib.Examples.GaloisFigures
import PILeanMathlib.Examples.GeometryCalls
import PILeanMathlib.Examples.Hyperbolic
import PILeanMathlib.Examples.HyperbolicFigures
import PILeanMathlib.Examples.Lattice
import PILeanMathlib.Examples.LatticeFigures
import PILeanMathlib.Examples.LieTheory
import PILeanMathlib.Examples.LieTheoryFigures
import PILeanMathlib.Examples.Logic
import PILeanMathlib.Examples.LogicCalls
import PILeanMathlib.Examples.LogicFigures
import PILeanMathlib.Examples.Modular
import PILeanMathlib.Examples.ModularFigures
import PILeanMathlib.Examples.Moebius
import PILeanMathlib.Examples.MoebiusFigures
import PILeanMathlib.Examples.Newton
import PILeanMathlib.Examples.NewtonFigures
import PILeanMathlib.Examples.NumberTheory
import PILeanMathlib.Examples.NumberTheoryFigures
import PILeanMathlib.Examples.Object
import PILeanMathlib.Examples.ObjectFigures
import PILeanMathlib.Examples.PointSet
import PILeanMathlib.Examples.PointSetFigures
import PILeanMathlib.Examples.Real
import PILeanMathlib.Examples.RealFigures
import PILeanMathlib.Examples.Simplicial
import PILeanMathlib.Examples.SimplicialFigures
import PILeanMathlib.Examples.Sine
import PILeanMathlib.Examples.TableCalls
import PILeanMathlib.Examples.SineFigure
import PILeanMathlib.Examples.Topology
import PILeanMathlib.Examples.TopologyFigures
import PILeanMathlib.Examples.Triangle
import PILeanMathlib.Examples.TriangleFigures
import PILeanMathlib.Farey
import PILeanMathlib.FiniteOrder
import PILeanMathlib.Galois
import PILeanMathlib.Grammar
import PILeanMathlib.Graph
import PILeanMathlib.Group
import PILeanMathlib.HyperbolicPlane
import PILeanMathlib.HyperbolicSides
import PILeanMathlib.Interpolation
import PILeanMathlib.Lattice
import PILeanMathlib.LinearSystem
import PILeanMathlib.MatrixTable
import PILeanMathlib.Meromorphic
import PILeanMathlib.ModularDomain
import PILeanMathlib.MoebiusDrawings
import PILeanMathlib.MoebiusMap
import PILeanMathlib.NaturalDeduction
import PILeanMathlib.NewtonPolygon
import PILeanMathlib.NumberTheory
import PILeanMathlib.Pascal
import PILeanMathlib.PathTrace
import PILeanMathlib.PeriodLattice
import PILeanMathlib.PictureNames
import PILeanMathlib.Polyline
import PILeanMathlib.PolynomialPlots
import PILeanMathlib.Quiver
import PILeanMathlib.RationalPlot
import PILeanMathlib.RealCyc
import PILeanMathlib.RealCyc.Field
import PILeanMathlib.RealCyc.Polynomial
import PILeanMathlib.RealCyc.Sign
import PILeanMathlib.RealCyc.Sqrt
import PILeanMathlib.RealValue
import PILeanMathlib.RootSystem
import PILeanMathlib.RootsOfUnity
import PILeanMathlib.SimplicialComplex
import PILeanMathlib.SortingNetwork
import PILeanMathlib.SpectralGrading
import PILeanMathlib.StringDiagram
import PILeanMathlib.StringDiagramRead
import PILeanMathlib.SubgroupLattice
import PILeanMathlib.SubgroupSearch
import PILeanMathlib.Trees
import PILeanMathlib.Triangle
import PILeanMathlib.Voronoi

/-!
# The axioms of the library, checked by the build

`#assert_standard_axioms PILeanMathlib` goes through every declaration (theorems, definitions,
opaque constants, inductive types with their constructors and recursors alike) of every module
of this library and fails, and with it the build, if
one of them is an axiom or depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`. A `sorry`, a `native_decide` or a `bv_decide` in a proof would add such an axiom,
and an `axiom` declared in one of the modules is reported whether anything uses it or not. The
check walks the modules, not a list of names, so a theorem added later is covered without anyone
remembering to list it.

`#assert_modules_imported PILeanMathlib` fails unless every file below the folder
`PILeanMathlib` is one of the modules this file imports (or this file), so that no module of the
library is outside the check.

`#assert_figures_pinned PILeanMathlib.Examples PILeanTest` fails unless every theorem linked to a
figure of the examples, or to a figure of the core's tests (which the examples state again in
Mathlib's terms), writes out the whole figure, with every definition of those modules it is built
from (`PILean.Trust.figurePinProblem?`); the definitions of the libraries and of Mathlib are its
vocabulary.

`#assert_typesetter_opaque PILeanMathlib` fails if a theorem of this library depends on how
LeAnTeX sets a text (`PILean.Trust.Opacity`): the measure of LeAnTeX stays opaque to every proof.

The commands are PILean's (`PILean.Trust.Attr`, `PILean.Trust.Opacity`), the same that check
PILean itself.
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

#assert_typesetter_opaque PILeanMathlib

-- Every theorem linked to a figure of the examples, or to a figure of the core's tests that the
-- examples state in Mathlib's terms, writes out the whole figure, with every definition of the
-- examples and of the core's tests it is built from.
#assert_figures_pinned PILeanMathlib.Examples PILeanTest

end PILeanMathlib
