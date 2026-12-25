/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.Automaton
import PILeanMathlib.Axioms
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
# Objects of Mathlib as pictures of PILean

This library draws objects of Mathlib with PILean, and proves with Mathlib's definitions what each
picture shows. It also proves how near a plot is to the graph of a real function.

The figures of a subject are in a module of `PILeanMathlib.Examples` whose name ends in `Figures`.
The module without this ending has their theorems.

## Names and numbers of a picture

* `PILeanMathlib.Enumeration`: the elements of a finite type listed and named, for a picture of a
  graph, an order, a group or an automaton on them. `PILeanMathlib.Examples.Enumeration` has the
  list and the names of each type that is supported.
* `PILeanMathlib.RealValue`: the real number that an exact number of a picture stands for, for the
  rational numbers, `QSqrt d` and `RealCyc m`, with the operations, the tests and the vectors.
* `PILeanMathlib.ExactField`: `ℚ(√d)` as a field of Mathlib.
* `PILeanMathlib.RealCyc`, `PILeanMathlib.RealCyc.Sqrt`: the field of the regular polygons
  (`PILean.Exact.RealCyc`) against the real numbers: its operations, its tests for zero and for a
  positive number, its unit vectors and its square roots (`PILeanMathlib.RealCyc.Polynomial`,
  `Field` and `Sign` hold the proofs).
* `PILeanMathlib.PictureNames`: a check that `PILean.Picture` and Mathlib can be open together.

## Plots of functions

* `PILeanMathlib.Polyline`: a polyline as a subset of the real plane, and what it means for it to
  be vertically within `δ` of the graph of a function.
* `PILeanMathlib.Interpolation`: the error of linear interpolation.
* `PILeanMathlib.ExactPlot`: the plot of an exact function is near the graph of the real function
  it approximates.
* `PILeanMathlib.CertifiedPlot`, `PILeanMathlib.CertifiedPlotBound`: certified plots of real
  functions as a kind (an exact approximant, an interval, a number of steps and a bound) and how
  to prove the bound (Taylor's theorem, the arctangent's series, checked squares).
* `PILeanMathlib.Examples.SineFigure`, `PILeanMathlib.Examples.Sine`: the sine.
* `PILeanMathlib.Examples.RealFigures`, `PILeanMathlib.Examples.Real`: the exponential, the cosine,
  the logarithm, the arctangent and the square root, each with its bound proved.

## Analysis

* `PILeanMathlib.AnalyticDrawings`: the drawings of the next modules, from exact numbers and without
  Mathlib.
* `PILeanMathlib.PolynomialPlots`: Chebyshev and Bernstein polynomials.
* `PILeanMathlib.Distribution`: the binomial distribution.
* `PILeanMathlib.Cantor`: the stages of the Cantor set.
* `PILeanMathlib.RootsOfUnity`: the roots of unity in `ℂ`.
* `PILeanMathlib.RationalPlot`, `PILeanMathlib.Meromorphic`: the zeros and the poles of a rational
  function, as roots of polynomials with their multiplicities and by `meromorphicOrderAt`.
* `PILeanMathlib.PeriodLattice`: the lattice of a `PeriodPair`.
* `PILeanMathlib.Examples.AnalyticFigures`, `PILeanMathlib.Examples.Analytic`: a figure for each,
  and Pascal's triangle.
* `PILeanMathlib.Examples.Complex`: the zeros and the poles of a figure of the core.

## Number theory and lattices

* `PILeanMathlib.NumberTheory`: plots of sequences, grids of numbers and lattices bound to
  Mathlib (a plot's points as the values of a function, counting as `Finset` counting, squares
  in `ZMod p`, primes of `GaussianInt` decided in both directions).
* `PILeanMathlib.Lattice`: a figure of a lattice draws exactly the points of
  `Submodule.span ℤ {ω₁, ω₂}` in its window, each once.
* `PILeanMathlib.Pascal`: Pascal's triangle modulo a number.
* `PILeanMathlib.Examples.NumberTheoryFigures`, `PILeanMathlib.Examples.NumberTheory`: the totient,
  the number of divisors, the prime-counting function, the Ulam spiral, quadratic residues and
  the Gaussian primes.

## Combinatorics and orders

* `PILeanMathlib.Combinatorics`: simple graphs and digraphs on `Fin n`, partial orders, Young
  diagrams, semistandard tableaux, permutations, Dyck words and finsets.
* `PILeanMathlib.Examples.CombinatoricsFigures`, `PILeanMathlib.Examples.Combinatorics`: a figure
  for each.
* `PILeanMathlib.Graph`: any `SimpleGraph` whose vertices are numbered and named.
* `PILeanMathlib.Quiver`: a `Quiver` with finitely many vertices and arrows.
* `PILeanMathlib.Trees`: a `BinaryTree`, and a `SimpleGraph` that is a tree.
* `PILeanMathlib.FiniteOrder`: any finite partial order, and the divisors of a number.
* `PILeanMathlib.Examples.FiniteFigures`, `PILeanMathlib.Examples.Finite`: graphs, a quiver and
  trees.
* `PILeanMathlib.Examples.LatticeFigures`, `PILeanMathlib.Examples.Lattice`: the divisors of 360,
  the subsets of a set with four elements, and the subgroups of the symmetry group of a hexagon.

## Groups and Galois theory

* `PILeanMathlib.Group`: Cayley tables and graphs of a group, its center and commutativity, and
  Hasse diagrams of a partial order through an enumeration.
* `PILeanMathlib.SubgroupSearch`, `PILeanMathlib.SubgroupLattice`: the lattice of all subgroups of a
  finite group, with the indices, the normal subgroups and the classes of conjugate subgroups.
* `PILeanMathlib.Galois`: the fields between the two fields of a finite Galois extension.
* `PILeanMathlib.Examples.AlgebraFigures`, `PILeanMathlib.Examples.Algebra`: the dihedral group of
  order 8 (table, Cayley graph, subgroups), a commutative square of types and a short exact
  sequence.
* `PILeanMathlib.Examples.GaloisFigures`, `PILeanMathlib.Examples.Galois`: the splitting field of
  `X³ - 2`.
* `PILeanMathlib.Examples.Explorers`: the explorers of the core for Cayley graphs and lattices.

## Lie theory and Coxeter groups

* `PILeanMathlib.CartanMatrix`: the Dynkin diagram of a Cartan matrix.
* `PILeanMathlib.Coxeter`: the diagram of a Coxeter matrix, and its numbers as orders in Mathlib's
  Weyl group.
* `PILeanMathlib.RootSystem`: the root system of a Cartan matrix with two rows, and the orbits of
  its Weyl group.
* `PILeanMathlib.Examples.LieTheoryFigures`, `PILeanMathlib.Examples.LieTheory`: E₈, the named
  matrices, H₄, G₂ and B₂.

## Categories

* `PILeanMathlib.Category`: commutative diagrams realised in a category: composites of paths,
  commutation, the marks of the arrows' styles (`Mono`, `Epi`, `IsIso`); a `CommSq`, a
  commutative triangle and a short exact sequence drawn.
* `PILeanMathlib.StringDiagram`: the value of a string diagram in a monoidal category, with a legend
  that says what the names stand for.
* `PILeanMathlib.StringDiagramRead`: the string diagram of a morphism, read off its term, with a
  proof that the value of the diagram is the morphism.
* `PILeanMathlib.SpectralGrading`: where the differentials of a page of Mathlib's
  `CohomologicalSpectralSequence` can be.
* `PILeanMathlib.Examples.CategoryFigures`, `PILeanMathlib.Examples.Category`: two laws of a Hopf
  object, a dual pair, the Yang–Baxter equation and the grading of two pages.

## Topology

* `PILeanMathlib.Covering`: coverings of a wedge of circles from permutations, from an action of a
  free group and from elements of a finite group, and the subgroup of the free group for each.
* `PILeanMathlib.Braid`: braids and polygons from elements of Mathlib's free groups. The braid group
  is defined there by the presentation of Artin.
* `PILeanMathlib.Coloring`: colorings of the arcs of a link diagram by a quandle.
* `PILeanMathlib.Examples.TopologyFigures`, `PILeanMathlib.Examples.Topology`: two coverings,
  relators and colorings.

## Logic, matrices and computation

* `PILeanMathlib.Automaton`: the state diagram of a `DFA`, an `NFA` or an `εNFA`.
* `PILeanMathlib.Grammar`: parse trees of a `ContextFreeGrammar`.
* `PILeanMathlib.NaturalDeduction`: derivations as inequalities in Heyting and Boolean algebras.
* `PILeanMathlib.MatrixTable`: a `Matrix` as a table.
* `PILeanMathlib.LinearSystem`: the elimination of a linear system, its solutions and the rank.
* `PILeanMathlib.SortingNetwork`: the output of a sorting network as `Tuple.sort`.
* `PILeanMathlib.Examples.LogicFigures`, `PILeanMathlib.Examples.Logic`: a figure for each.
  `PILeanMathlib.Examples.LogicCalls` has the short calls.
* `PILeanMathlib.Examples.ObjectFigures`, `PILeanMathlib.Examples.Object`: a `DFA`, a linear system,
  the laws of a monoid object and the braid relation.
* `PILeanMathlib.Examples.TableCalls`: the calls in the table of the manual.

## Plane geometry

* `PILeanMathlib.Triangle`: an `Affine.Triangle` with its centers and circles.
* `PILeanMathlib.ConvexHull`: convex hulls and Minkowski sums of finite sets of points.
* `PILeanMathlib.Voronoi`: Voronoi cells and Delaunay triangulations.
* `PILeanMathlib.NewtonPolygon`: Newton polygons and Newton polytopes.
* `PILeanMathlib.SimplicialComplex`: abstract and geometric simplicial complexes.
* `PILeanMathlib.Examples.TriangleFigures`, `PILeanMathlib.Examples.Triangle`,
  `PILeanMathlib.Examples.PointSetFigures`, `PILeanMathlib.Examples.PointSet`,
  `PILeanMathlib.Examples.NewtonFigures`, `PILeanMathlib.Examples.Newton`,
  `PILeanMathlib.Examples.SimplicialFigures`, `PILeanMathlib.Examples.Simplicial`: the figures.
  `PILeanMathlib.Examples.GeometryCalls` has short calls, and pictures that are refused.

## Hyperbolic geometry

* `PILeanMathlib.PathTrace`: the points that a drawn path consists of.
* `PILeanMathlib.HyperbolicSides`: the points of a drawn side of a hyperbolic polygon.
* `PILeanMathlib.HyperbolicPlane`: distances, segments, circles and bisectors in the metric of `ℍ`.
* `PILeanMathlib.MoebiusDrawings`, `PILeanMathlib.MoebiusMap`: the images of segments, circles,
  bisectors, polygons and tiles under Möbius maps, against Mathlib's action on `ℍ`.
* `PILeanMathlib.ModularDomain`: a fundamental domain of a subgroup of `SL(2, ℤ)`.
* `PILeanMathlib.Farey`: the Farey tessellation and continued fractions.
* `PILeanMathlib.Examples.HyperbolicFigures`, `PILeanMathlib.Examples.Hyperbolic`,
  `PILeanMathlib.Examples.MoebiusFigures`, `PILeanMathlib.Examples.Moebius`,
  `PILeanMathlib.Examples.ModularFigures`, `PILeanMathlib.Examples.Modular`,
  `PILeanMathlib.Examples.FareyFigures`, `PILeanMathlib.Examples.Farey`: the figures.

## The check of the axioms

* `PILeanMathlib.Axioms`: the axioms every theorem depends on, checked by the build.
-/
