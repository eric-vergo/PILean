/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.AnalyticDrawings
import PILeanMathlib.Automaton
import PILeanMathlib.Axioms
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
# Objects of Mathlib as pictures of PILean

This library draws objects of Mathlib with PILean: a function takes the object and gives the picture
or its data.

The figures of a subject are in a module of `PILeanMathlib.Examples` whose name ends in `Figures`.

## Names and numbers of a picture

* `PILeanMathlib.Enumeration`: the elements of a finite type listed and named, for a picture of a
  graph, an order, a group or an automaton on them. `PILeanMathlib.Examples.Enumeration` has the
  list and the names of each type that is supported.
* `PILeanMathlib.ExactField`: `ℚ(√d)` as a field of Mathlib.
* `PILeanMathlib.RealValue`, `PILeanMathlib.RealCyc`: the real number that an exact number of a
  picture stands for, for the rational numbers, `QSqrt d` and `RealCyc m`.
* `PILeanMathlib.PictureNames`: a check that `PILean.Picture` and Mathlib can be open together.

## Plots and analysis

* `PILeanMathlib.ApproximantPlot`: plots of real functions from an exact approximant, an interval
  and a number of steps.
* `PILeanMathlib.Examples.SineFigure`, `PILeanMathlib.Examples.RealFigures`: the sine, the
  exponential, the cosine, the logarithm, the arctangent and the square root.
* `PILeanMathlib.AnalyticDrawings`: roots of unity, Pascal's triangle, the Cantor set, the binomial
  distribution, and Chebyshev and Bernstein polynomials, from exact numbers and without Mathlib.
* `PILeanMathlib.Examples.AnalyticFigures`: a figure for each.

## Number theory

* `PILeanMathlib.Examples.NumberTheoryFigures`: the totient, the number of divisors, the
  prime-counting function, the Ulam spiral, quadratic residues, the Gaussian primes and a lattice.

## Combinatorics and orders

* `PILeanMathlib.Combinatorics`: simple graphs and digraphs on `Fin n`, partial orders, Young
  diagrams, semistandard tableaux, permutations, Dyck words and finsets.
* `PILeanMathlib.Graph`: any `SimpleGraph` whose vertices are numbered and named.
* `PILeanMathlib.Quiver`: a `Quiver` with finitely many vertices and arrows.
* `PILeanMathlib.Trees`: a `BinaryTree`, and a `SimpleGraph` that is a tree.
* `PILeanMathlib.FiniteOrder`: any finite partial order, and the divisors of a number.
* `PILeanMathlib.Examples.CombinatoricsFigures`, `PILeanMathlib.Examples.FiniteFigures`,
  `PILeanMathlib.Examples.LatticeFigures`: the figures.

## Groups and Galois theory

* `PILeanMathlib.Group`: the multiplication of a finite type, for Cayley tables and graphs.
* `PILeanMathlib.SubgroupLattice`: the lattice of all subgroups of a finite group.
* `PILeanMathlib.Galois`: the fields between the two fields of a finite Galois extension.
* `PILeanMathlib.Examples.AlgebraFigures`, `PILeanMathlib.Examples.GaloisFigures`: the figures.

## Lie theory and Coxeter groups

* `PILeanMathlib.CartanMatrix`: the Dynkin diagram of a Cartan matrix.
* `PILeanMathlib.Coxeter`: the diagram of a Coxeter matrix.
* `PILeanMathlib.RootSystem`: the root system of a Cartan matrix with two rows, and the orbits of
  its Weyl group.
* `PILeanMathlib.Examples.LieTheoryFigures`: E₈, the named matrices, H₄, G₂ and B₂.

## Categories

* `PILeanMathlib.Category`: a commutative square, a commutative triangle and a short exact sequence.
* `PILeanMathlib.StringDiagram`: the legend of a string diagram, which says what the names stand
  for.
* `PILeanMathlib.StringDiagramRead`: the string diagram of a morphism, read off its term.
* `PILeanMathlib.SpectralGrading`: where the differentials of a page of Mathlib's
  `CohomologicalSpectralSequence` can be.
* `PILeanMathlib.Examples.CategoryFigures`: the figures.

## Topology

* `PILeanMathlib.Covering`: coverings of a wedge of circles from permutations, from an action of a
  free group and from elements of a finite group.
* `PILeanMathlib.Braid`: braids and polygons from elements of Mathlib's free groups.
* `PILeanMathlib.Coloring`: colorings of the arcs of a link diagram by a quandle.
* `PILeanMathlib.Examples.TopologyFigures`: the figures.

## Logic, matrices and computation

* `PILeanMathlib.Automaton`: the state diagram of a `DFA`, an `NFA` or an `εNFA`.
* `PILeanMathlib.Grammar`: parse trees of a `ContextFreeGrammar`.
* `PILeanMathlib.MatrixTable`: a `Matrix` as a table.
* `PILeanMathlib.LinearSystem`: the elimination of a linear system and of a matrix.
* `PILeanMathlib.Examples.LogicFigures`, `PILeanMathlib.Examples.ObjectFigures`: the figures.
  `PILeanMathlib.Examples.LogicCalls` has the short calls.

## Plane geometry

* `PILeanMathlib.Triangle`: an `Affine.Triangle` with its centers and circles.
* `PILeanMathlib.ConvexHull`: convex hulls and Minkowski sums of finite sets of points.
* `PILeanMathlib.Voronoi`: Voronoi cells and Delaunay triangulations.
* `PILeanMathlib.NewtonPolygon`: Newton polygons and Newton polytopes.
* `PILeanMathlib.SimplicialComplex`: abstract and geometric simplicial complexes.
* `PILeanMathlib.Examples.TriangleFigures`, `PILeanMathlib.Examples.PointSetFigures`,
  `PILeanMathlib.Examples.NewtonFigures`, `PILeanMathlib.Examples.SimplicialFigures`: the figures.
  `PILeanMathlib.Examples.GeometryCalls` has short calls, and pictures that are refused.

## Hyperbolic geometry

* `PILeanMathlib.MoebiusDrawings`, `PILeanMathlib.MoebiusMap`: the images of segments, circles,
  bisectors, polygons and tiles under Möbius maps.
* `PILeanMathlib.ModularDomain`: a fundamental domain of a subgroup of `SL(2, ℤ)`.
* `PILeanMathlib.Farey`: the Farey tessellation and continued fractions.
* `PILeanMathlib.Examples.HyperbolicFigures`, `PILeanMathlib.Examples.MoebiusFigures`,
  `PILeanMathlib.Examples.ModularFigures`, `PILeanMathlib.Examples.FareyFigures`: the figures.

## The check of the axioms

* `PILeanMathlib.Axioms`: a build check that no declaration uses an axiom of its own.
-/
