# Objects of Mathlib as pictures of PILean

`pilean-mathlib` is an optional package beside PILean. It draws objects of
[Mathlib](https://github.com/leanprover-community/mathlib4). Define the object, and then draw it:

```lean
import PILean
import PILeanMathlib

open PILean PILean.Picture

/-- The Cartan matrix of type E₈. -/
def e8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

/-- Its Dynkin diagram. -/
def e8Figure : Picture ℚ where
  elems := [e8.dynkin]
```

![the Dynkin diagram of E₈](examples/lie-e8.svg)

PILean uses LeAnTeX to typeset text in figures. This package also requires Mathlib. Its
`lakefile.lean` pins Mathlib to a commit and uses PILean from the parent folder.

## Use

`lake new MyProject` makes a project with the name `MyProject`, with a `lakefile.toml`;
`lake new MyProject .lean` makes it with a `lakefile.lean`. In a project with another name, write that
name for `MyProject` below.

In a project's `lakefile.lean`:

```lean
require «pilean-mathlib» from git "https://github.com/eric-vergo/PILean" @ "<commit>" / "with-mathlib"
```

In a `lakefile.toml`, at the end:

```toml
[[require]]
name = "pilean-mathlib"
git = "https://github.com/eric-vergo/PILean"
rev = "<commit>"
subDir = "with-mathlib"
```

The `lean-toolchain` of the project must have the line `leanprover/lean4:v4.36.0`. If the project also
requires Mathlib itself, put that requirement first, at the tag of the same Lean version
(`v4.36.0`). Run `lake update`, and then `lake exe cache get`, which downloads Mathlib's compiled files.

Put the object and its picture in a module, the new file `MyProject/Pictures.lean`, and draw it:

```
lake build MyProject.Pictures
lake exe pilean-mathlib-show pictures MyProject.Pictures e8Figure
```

This writes the picture, light and dark, as SVG and PNG into the folder `pictures`. The last argument
is the full name of a `Picture`, a `Diagram` or a `Plot.Figure`, with its namespace, and there can be
more than one. A PNG has two pixels for each pixel of the SVG.
The program contains the compiled code of PILean and no code of Mathlib. `#eval` draws a picture too,
but it interprets the code of PILean, which is slow.

An object on a finite type needs the numbers and the names of the elements.
`PILeanMathlib/Enumeration.lean` has them for `Fin n`, `ZMod n`, products, `Finset`, permutations, the
dihedral groups and others. For a type of your own, write
`deriving DecidableEq, FinEnum, PILean.Diagram.PicName`. A drawing also needs the decidable relation or
sets of the object, for example the edges of a `SimpleGraph` or the accepting states of a `DFA`. Write
such an object with `abbrev`, so that Lean finds the instance in its definition, or give the instance.

[Drawing Mathlib Objects](https://eric-vergo.github.io/PILean/Guide/Drawing-Mathlib-Objects/), a chapter
of the manual, shows examples of each subject with their code, and has a table of all objects with their
calls.

## The gallery

The figures of a subject are in a module of `PILeanMathlib/Examples/` whose name ends in `Figures`.
In the tables below, a call with `…` has more arguments in the source.

### Graphs, orders and trees

`PILeanMathlib/Combinatorics.lean` gives, for each kind of `PILean.Diagram` whose object Mathlib
has, a function from the object to the data of the kind: a `SimpleGraph (Fin n)`, a `Digraph`, an
enumerated `PartialOrder`, a `YoungDiagram`, a `SemistandardYoungTableau`, an `Equiv.Perm (Fin n)`, a
`DyckWord` and a list of `Finset`s.

`PILeanMathlib/Graph.lean`, `Quiver.lean`, `Trees.lean` and `FiniteOrder.lean` do the same for objects
on a type of your own: `FinGraph.ofGraph G` for a `SimpleGraph`, `FinQuiver.ofQuiver V` for a
`Quiver`, `BinTree.ofBinaryTree t` and `Forest.ofTree G r` for trees, `FinPoset.of α` and
`IndexLattice.ofOrder α` for a finite order, and `IndexLattice.divisors n`.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| The Petersen graph | `kneserGraph.draw …`; for a `SimpleGraph (Fin n)`, `(FinGraph.ofSimpleGraph G names).draw …` | ![](examples/petersen.svg) | ![](examples/petersen-dark.svg) |
| The cube of dimension 4 | `SimpleGraph.hypercube 4`: `(FinGraph.ofGraph G).draw …` | ![](examples/tesseract.svg) | ![](examples/tesseract-dark.svg) |
| The permutohedron | `SimpleGraph.mulCayley` of three swaps: `(FinGraph.ofGraph G …).draw …` | ![](examples/permutohedron.svg) | ![](examples/permutohedron-dark.svg) |
| The Paley graph of 13 | a `SimpleGraph (ZMod 13)`: `(FinGraph.ofGraph G).figure` | ![](examples/paley-13.svg) | ![](examples/paley-13-dark.svg) |
| The Turán graph on 9 vertices | `turanGraph 9 3`: `(FinGraph.ofGraph G …).draw …` | ![](examples/turan-9-3.svg) | ![](examples/turan-9-3-dark.svg) |
| The product of a cycle and an edge | `cycleGraph 5 □ pathGraph 2`: `(FinGraph.ofGraph G …).draw …` | ![](examples/prism-5.svg) | ![](examples/prism-5-dark.svg) |
| The McKay quiver of the cyclic group of order 5 for the weights 1 and 2 | a `Quiver` on `ZMod 5`: `(FinQuiver.ofQuiver V …).figure` | ![](examples/mckay-5.svg) | ![](examples/mckay-5-dark.svg) |
| A binary tree | a `BinaryTree ℕ`: `(BinTree.ofBinaryTree t).figure` | ![](examples/binary-tree.svg) | ![](examples/binary-tree-dark.svg) |
| The numbers that come to 1 in at most eight steps of Collatz | a `SimpleGraph` that is a tree: `(Forest.ofTree G r).draw …` | ![](examples/collatz.svg) | ![](examples/collatz-dark.svg) |
| The divisors of 60 | `divisorOrder.figure`; for a partial order, `(FinPoset.of α).figure` | ![](examples/divisors-60.svg) | ![](examples/divisors-60-dark.svg) |
| The divisors of 360 | `(IndexLattice.divisors 360).draw` | ![](examples/divisors-360.svg) | ![](examples/divisors-360-dark.svg) |
| The subsets of `{0, 1, 2}` | `subsetOrder.figure`; for a partial order, `(FinPoset.of α).figure` | ![](examples/subsets.svg) | ![](examples/subsets-dark.svg) |
| The subsets of a set of four elements | `Finset (Fin 4)`: `(IndexLattice.ofOrder α …).draw …` | ![](examples/subsets-4.svg) | ![](examples/subsets-4-dark.svg) |
| The Young diagram of (5, 3, 3, 1) | `(YoungShape.mk [5, 3, 3, 1] .english).figure`; for a `YoungDiagram`, `YoungShape.ofYoungDiagram` | ![](examples/young.svg) | ![](examples/young-dark.svg) |
| The highest-weight tableau of (4, 3, 1) | `(Tableau.mk … .english).figure`; for a `SemistandardYoungTableau`, `Tableau.ofSSYT` | ![](examples/highest-weight.svg) | ![](examples/highest-weight-dark.svg) |
| The cycles of `(0 3)(2 4)` | `sigma.figure FinPerm.cycles`; for an `Equiv.Perm (Fin n)`, `FinPerm.ofPerm` | ![](examples/cycles.svg) | ![](examples/cycles-dark.svg) |
| Its wiring diagram | `sigma.figure FinPerm.wiring` | ![](examples/wiring.svg) | ![](examples/wiring-dark.svg) |
| The Dyck word `UUDUUDDDUD` | `(LatticePath.ofDyck …).figure`; for a `DyckWord`, `LatticePath.ofDyckWord` | ![](examples/dyck.svg) | ![](examples/dyck-dark.svg) |
| Multiples of 2, 3, 5 up to 12 | `multiples.vennFigure`; for `Finset`s, `SetSystem.ofFinsets` | ![](examples/venn.svg) | ![](examples/venn-dark.svg) |

### Groups and Galois theory

`PILeanMathlib/Group.lean` gives the table of a group through an enumeration `e : Fin n ≃ G`
(`FinMagma.ofMul`), and `FinMagma.of G` is the table of a group whose elements are numbered and named.

`(FinMagma.of G).subgroupLattice` has all subgroups of a finite group `G`, with the indices
(`PILeanMathlib/SubgroupLattice.lean`). A normal subgroup is in color, and a frame holds a class of
conjugate subgroups. A number without a free place is left out of the drawing, and
`IndexLattice.omittedDegrees` lists these. The pictures suit groups up to about the order 12.
`FinMagma.fieldLattice` has the fields between the two fields of a Galois extension
(`PILeanMathlib/Galois.lean`).

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| The Cayley table of `DihedralGroup 4` | `d4Table.tableFigure`; for a group, `(FinMagma.of G).tableFigure` | ![](examples/dihedral-table.svg) | ![](examples/dihedral-table-dark.svg) |
| Its Cayley graph for `r` and `s` | `d4Table.cayleyFigure generators places` | ![](examples/dihedral-cayley.svg) | ![](examples/dihedral-cayley-dark.svg) |
| Its subgroups | `d4Subgroups.figure` | ![](examples/dihedral-subgroups.svg) | ![](examples/dihedral-subgroups-dark.svg) |
| The subgroups of the symmetry group of a hexagon | `DihedralGroup 6`: `((FinMagma.of G).subgroupLattice …).draw …` | ![](examples/subgroups-d6.svg) | ![](examples/subgroups-d6-dark.svg) |
| The Galois correspondence of `X³ - 2` | `Equiv.Perm (Fin 3)`: `subgroupLattice` and `FinMagma.fieldLattice` | ![](examples/galois-cubic.svg) | ![](examples/galois-cubic-dark.svg) |

### Lie theory and Coxeter groups

`PILeanMathlib/CartanMatrix.lean`, `Coxeter.lean` and `RootSystem.lean`: `A.dynkin` draws a Cartan
matrix of any rank, `M.diagram` a Coxeter matrix, `A.drawRoots` the root system of a Cartan matrix
with two rows, and `A.drawOrbit x y` the orbit of the weight `x • ω₁ + y • ω₂`. An arrow of a Dynkin
diagram points to the shorter root.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| The Dynkin diagram of E₈ | `(CartanMatrix.E 8).dynkin` | ![](examples/lie-e8.svg) | ![](examples/lie-e8-dark.svg) |
| The Dynkin diagrams of the named Cartan matrices | `A.dynkin` for nine matrices `CartanMatrix.A 5`, … | ![](examples/lie-cartan.svg) | ![](examples/lie-cartan-dark.svg) |
| The roots of G₂ | `CartanMatrix.G₂.drawRoots .positive` | ![](examples/lie-g2-roots.svg) | ![](examples/lie-g2-roots-dark.svg) |
| An orbit of the Weyl group of G₂ | `CartanMatrix.G₂.drawOrbit 1 1` | ![](examples/lie-g2-orbit.svg) | ![](examples/lie-g2-orbit-dark.svg) |
| The root system of B₂ and its dual | `A.drawRoots` and `Aᵀ.drawRoots` for `CartanMatrix.B 2` | ![](examples/lie-dual-roots.svg) | ![](examples/lie-dual-roots-dark.svg) |
| The Coxeter diagram of H₄ | `CoxeterMatrix.H₄.diagram .generators` | ![](examples/lie-h4.svg) | ![](examples/lie-h4-dark.svg) |
| Nine Coxeter diagrams | `M.diagram` for nine matrices | ![](examples/lie-coxeter.svg) | ![](examples/lie-coxeter-dark.svg) |

### Categories

`PILeanMathlib/Category.lean` makes a square, a triangle and a short exact sequence from the names of
the objects and of the arrows: `CommDiagram.square`, `CommDiagram.triangle` and
`CommDiagram.shortExact`. Nothing checks that the morphisms with these names commute.

`string_diagram% f` reads the string diagram of a morphism `f` of a monoidal category from its term,
and `string_diagram d := f` also defines `d.legend`, the objects of the wires and the morphisms of the
pieces (`PILeanMathlib/StringDiagramRead.lean`).

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| A square of reductions in `Type` | `squareDiagram.figure`; from names, `(CommDiagram.square objects arrows).figure` | ![](examples/comm-square.svg) | ![](examples/comm-square-dark.svg) |
| `0 → A ↣ B ↠ C → 0` | `shortExactDiagram.figure`; from names, `(CommDiagram.shortExact objects f g).figure` | ![](examples/short-exact.svg) | ![](examples/short-exact-dark.svg) |
| The laws of a monoid object | morphisms with a `MonObj`: `string_diagram% f` | ![](examples/monoid-object.svg) | ![](examples/monoid-object-dark.svg) |
| Two laws of a Hopf object | `StringDiagram`s, written out | ![](examples/hopf-object.svg) | ![](examples/hopf-object-dark.svg) |
| A dual pair and the Yang–Baxter equation | `StringDiagram`s, written out | ![](examples/dual-braiding.svg) | ![](examples/dual-braiding-dark.svg) |
| Where the differentials of pages 2 and 3 of a spectral sequence can be | `(SpectralPage.cohomological r places).draw .dots` | ![](examples/spectral-grading.svg) | ![](examples/spectral-grading-dark.svg) |

### Topology

`PILeanMathlib/Covering.lean`, `Braid.lean` and `Coloring.lean` draw coverings of a wedge of circles
from permutations or a finite group, braids and polygons from elements of a `FreeGroup`, and link
diagrams colored by a `Quandle`.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| Coverings from two permutations and from `DihedralGroup 3` | `(RoseCover.ofPerms σ).draw` and `(RoseCover.ofGroup g).draw …` | ![](examples/group-coverings.svg) | ![](examples/group-coverings-dark.svg) |
| Three braids of words of `FreeGroup` | elements of a `FreeGroup`: `(BraidWord.ofFreeGroup w).draw …` | ![](examples/braid-words.svg) | ![](examples/braid-words-dark.svg) |
| Three relators as polygons | elements of `FreeGroup String`: `(EdgeWord.ofFreeGroup r).draw` | ![](examples/relators.svg) | ![](examples/relators-dark.svg) |
| Colorings of the trefoil and the figure-eight diagram | colors of a `Quandle.Dihedral n`: `d.drawColoring ink f` | ![](examples/knot-colorings.svg) | ![](examples/knot-colorings-dark.svg) |

### Logic, matrices and computation

`PILeanMathlib/Automaton.lean`, `Grammar.lean`, `MatrixTable.lean` and `LinearSystem.lean`:
`Automaton.ofDFA`, `ofNFA` and `ofεNFA` draw an automaton, `ParseTree.toSyntaxTree` a parse tree,
`Table.ofMatrix` writes a `Matrix`, and `Elimination.ofSystem A b` solves a linear system over `ℚ`.
Derivations and sorting networks are drawn by the core of PILean. In a large picture an arrow of an
automaton can go through a third state, and the name of a rule can reach over a neighbor.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| The multiples of three in binary | a `DFA`: `(Automaton.ofDFA M).picture` | ![](examples/dfa-multiples-of-three.svg) | ![](examples/dfa-multiples-of-three-dark.svg) |
| The third letter from the end is 1 | an `NFA`: `(Automaton.ofNFA M).picture …` | ![](examples/nfa-third-letter-from-the-end.svg) | ![](examples/nfa-third-letter-from-the-end-dark.svg) |
| Letters in order | an `εNFA`: `(Automaton.ofεNFA M).picture …` | ![](examples/epsilon-nfa-letters-in-order.svg) | ![](examples/epsilon-nfa-letters-in-order-dark.svg) |
| A parse tree of `x*(x+x)` | a `ParseTree` of a `ContextFreeGrammar`: `t.toSyntaxTree.picture` | ![](examples/parse-tree.svg) | ![](examples/parse-tree-dark.svg) |
| A derivation of `A → B → C` from `A ∧ B → C` | a `Derivation Formula`: `D.picture` | ![](examples/natural-deduction.svg) | ![](examples/natural-deduction-dark.svg) |
| A derivation of `A ∨ ¬A` by contradiction | a `Derivation Formula`: `D.picture` | ![](examples/excluded-middle.svg) | ![](examples/excluded-middle-dark.svg) |
| A linear system | `(Elimination.ofSystem A b).picture` | ![](examples/linear-system.svg) | ![](examples/linear-system-dark.svg) |
| A matrix of rank two | `(Elimination.ofMatrix A).picture` | ![](examples/matrix-rank.svg) | ![](examples/matrix-rank-dark.svg) |
| The Cartan matrix of E₈ | `(Table.ofMatrix (CartanMatrix.E 8)).picture` | ![](examples/cartan-matrix-e8.svg) | ![](examples/cartan-matrix-e8-dark.svg) |
| Rock, paper, scissors | a matrix over a type with names: `(Table.ofIndexed A).picture` | ![](examples/matrix-of-a-game.svg) | ![](examples/matrix-of-a-game-dark.svg) |
| A motion of the plane | a `Matrix.fromBlocks`: `(Table.ofBlocks A).picture` | ![](examples/block-matrix.svg) | ![](examples/block-matrix-dark.svg) |
| The sorting network of Batcher | `(SortingNetwork.batcher 3).picture values` | ![](examples/sorting-network.svg) | ![](examples/sorting-network-dark.svg) |

### Plane geometry

`PILeanMathlib/Triangle.lean`, `ConvexHull.lean`, `Voronoi.lean`, `NewtonPolygon.lean` and
`SimplicialComplex.lean` draw objects with exact coordinates, such as a `Finset (ℚ × ℚ)`.
A triangle is an `Affine.Triangle K (K × K)`, for `K = ℚ` or `K = QSqrt d` (`ℚ(√d)`).
A picture shows the vertices, edges and triangles of a simplicial complex, so a complex with a
larger face is a problem of the picture.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| The centers of a triangle | an `Affine.Triangle ℚ (ℚ × ℚ)`: `T.draw`, `T.toTri.incircle.draw`, … | ![](examples/triangle-centers.svg) | ![](examples/triangle-centers-dark.svg) |
| The excircles of an equilateral triangle | an `Affine.Triangle` over `ℚ(√3)`: `(T.toTri.excircle i).draw`, … | ![](examples/excircles.svg) | ![](examples/excircles-dark.svg) |
| The convex hull of 14 points | a `Finset (ℚ × ℚ)`: `s.drawHull`, `s.drawSites` | ![](examples/finset-hull.svg) | ![](examples/finset-hull-dark.svg) |
| A Minkowski sum | two `Finset (ℚ × ℚ)`: `s.drawMinkowski t` | ![](examples/finset-sum.svg) | ![](examples/finset-sum-dark.svg) |
| A Voronoi diagram | a `Finset (ℚ × ℚ)`: `s.drawVoronoi lo hi`, `s.drawDelaunay` | ![](examples/finset-voronoi.svg) | ![](examples/finset-voronoi-dark.svg) |
| The empty circles of a Delaunay triangulation | a `Finset (ℚ × ℚ)`: `s.drawEmptyCircles` | ![](examples/finset-empty-circles.svg) | ![](examples/finset-empty-circles-dark.svg) |
| A Newton polygon at 2 | a polynomial `P : ℚ[X]` with a `CoeffList P`: `coeffs.drawNewtonPolygon 2` | ![](examples/newton-polygon.svg) | ![](examples/newton-polygon-dark.svg) |
| A Newton polytope | an `MvPolynomial (Fin 2) ℚ` with a `TermList`: `terms.drawNewtonPolytope` | ![](examples/newton-polytope.svg) | ![](examples/newton-polytope-dark.svg) |
| The border of the octahedron | a `PreAbstractSimplicialComplex`: `K.draw position` | ![](examples/octahedron.svg) | ![](examples/octahedron-dark.svg) |
| A ring of triangles with a tail | a `SimplicialComplex` of PILean with exact points: `K.draw` | ![](examples/geometric-complex.svg) | ![](examples/geometric-complex-dark.svg) |

### Hyperbolic geometry

`m.segment`, `m.circle`, `m.bisector` and `m.polygon` draw the images under the Möbius map of a matrix
`m` with a positive determinant (`PILeanMathlib/MoebiusDrawings.lean`), and `Mob.ofSL g` is the matrix
of an element of `SL(2, ℤ)`. The points must be above the axis. A circle needs a point other than its
center, and a bisector two different points. A bisector also needs ends with coordinates in the field,
and a vertical bisector is cut at the height that you give. `Modular.drawDomain Γ` draws a fundamental
domain of a subgroup of `SL(2, ℤ)` (`PILeanMathlib/ModularDomain.lean`), and `Modular.drawConvergents q`
a continued fraction (`PILeanMathlib/Farey.lean`). A tile that goes to infinity is cut at the height
that you give.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| A fundamental domain of `Γ(3)` | `CongruenceSubgroup.Gamma 3`: `Modular.drawDomainDisk Γ` | ![](examples/gamma-3.svg) | ![](examples/gamma-3-dark.svg) |
| A fundamental domain of `Γ₀(11)` | `CongruenceSubgroup.Gamma0 11`: `Modular.drawDomain Γ …` | ![](examples/gamma0-11.svg) | ![](examples/gamma0-11-dark.svg) |
| An equilateral triangle in the hyperbolic plane | `UHP.circle o p`, `UHP.segment p q`, … | ![](examples/hyperbolic-triangle.svg) | ![](examples/hyperbolic-triangle-dark.svg) |
| The powers of a hyperbolic map | `(m.zpow k).circle o p`, `.segment p q`, `.polygon ps` | ![](examples/moebius-powers.svg) | ![](examples/moebius-powers-dark.svg) |
| The continued fraction of 5/8 | `Modular.drawFarey n`, `Modular.drawConvergents q` | ![](examples/continued-fraction.svg) | ![](examples/continued-fraction-dark.svg) |

### Number theory and lattices

The figures are plots of sequences, grids of numbers and lattices of the core. They compute with plain
functions on the natural numbers and the integers.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| Euler's totient, `1 ≤ n ≤ 100` | a `SeqPlot`: `plot.figure` | ![](examples/totient.svg) | ![](examples/totient-dark.svg) |
| The number of divisors, `1 ≤ n ≤ 100` | a `SeqPlot`: `plot.figure` | ![](examples/divisor-count.svg) | ![](examples/divisor-count-dark.svg) |
| The prime-counting function, `2 ≤ n ≤ 100` | a `SeqPlot` with a curve: `plot.figure` | ![](examples/prime-count.svg) | ![](examples/prime-count-dark.svg) |
| The Ulam spiral of `1, …, 441` | a `CellPlot`: `plot.figure` | ![](examples/ulam.svg) | ![](examples/ulam-dark.svg) |
| Quadratic residues modulo `3, 5, 7, 11, 13` | a `CellPlot`: `plot.figure` | ![](examples/residues.svg) | ![](examples/residues-dark.svg) |
| The Gaussian primes, `\|a\|, \|b\| ≤ 7` | a `PlaneLattice` with marked points: `lattice.figure` | ![](examples/gaussian-primes.svg) | ![](examples/gaussian-primes-dark.svg) |
| The odd binomial coefficients | `(pascalMod 32 2).figure` | ![](examples/pascal-mod-2.svg) | ![](examples/pascal-mod-2-dark.svg) |
| The lattice `ℤ(1, 0) + ℤ(1/2, 7/8)` | a `PlaneLattice`: `lattice.figure` | ![](examples/lattice.svg) | ![](examples/lattice-dark.svg) |
| A period lattice | a `PlaneLattice`: `lattice.figure` | ![](examples/period-lattice.svg) | ![](examples/period-lattice-dark.svg) |

### Analysis

The drawings of `PILeanMathlib/AnalyticDrawings.lean`, from exact numbers.

| Figure | Object and call | Light | Dark |
|---|---|---|---|
| The twelfth roots of unity | `drawRootsOfUnity 12` | ![](examples/roots-of-unity.svg) | ![](examples/roots-of-unity-dark.svg) |
| Zeros and poles of `z³ / (z⁴ - 1)²` | a `RationalPlot`: `plot.figure` | ![](examples/orders.svg) | ![](examples/orders-dark.svg) |
| Six stages of the Cantor set | `drawCantor 6` | ![](examples/cantor-set.svg) | ![](examples/cantor-set-dark.svg) |
| The binomial distribution, n = 12, p = 1/3 | `drawBinomial 12 (1 / 3)` | ![](examples/binomial.svg) | ![](examples/binomial-dark.svg) |
| Chebyshev polynomials of degree 1 to 5 | `chebyshevSeries n` | ![](examples/chebyshev.svg) | ![](examples/chebyshev-dark.svg) |
| Bernstein polynomials of degree 4 | `bernsteinSeries 4 k` | ![](examples/bernstein.svg) | ![](examples/bernstein-dark.svg) |

## Plots of real functions

An `ApproximantPlot` (`PILeanMathlib/ApproximantPlot.lean`) plots a real function by an exact function
`g : ℚ → ℚ`, for example a Taylor polynomial: the line goes through the exact samples `(x, g x)` on a
grid of the interval. The plot has the name of the function, the approximant, the interval
`[lo, hi]` and the number of steps. Its title gives the name, the interval and the number of
samples, and says that they are samples of an approximant.

**The plot does not say how far the line is from the graph of the function, and PILean does not
check it.** The samples are exact values of `g`, not of the real function.

The plot of `sin` below is written out as a figure of its own, not as an `ApproximantPlot`. Its title
names the Taylor polynomial.

For the plots below, `lake test` compares the points of the line and the middles of its segments with
the floating-point functions of the platform. The tolerance for the middles is in
`PILeanMathlibTest/Main.lean`; it is less than a tenth of a pixel at the gallery size. This is a
test at these points only.

| Figure | Approximant | Light | Dark |
|---|---|---|---|
| `sin` on `[−3, 3]`, 96 steps | Taylor polynomial of degree 15 | ![](examples/sine-plot.svg) | ![](examples/sine-plot-dark.svg) |
| `exp` on `[−2, 2]`, 128 steps | Taylor polynomial of degree 15 | ![](examples/exp-plot.svg) | ![](examples/exp-plot-dark.svg) |
| `cos` on `[−3, 3]`, 96 steps | Taylor polynomial of degree 16 | ![](examples/cos-plot.svg) | ![](examples/cos-plot-dark.svg) |
| `log` on `[1/2, 3/2]`, 64 steps | 20 terms of the series at 1 | ![](examples/log-plot.svg) | ![](examples/log-plot-dark.svg) |
| `arctan` on `[−3/4, 3/4]`, 48 steps | 20 terms of the series at 0 | ![](examples/arctan-plot.svg) | ![](examples/arctan-plot-dark.svg) |
| `√` on `[1/4, 4]`, 120 steps | square roots to 30 binary digits | ![](examples/sqrt-plot.svg) | ![](examples/sqrt-plot-dark.svg) |

## Axioms

The declarations of the package depend on `propext`, `Classical.choice` and `Quot.sound` only.
`PILeanMathlib/Axioms.lean` checks every declaration of the package's modules, without a list of names,
and fails the build if one depends on another axiom, or if the package declares an `axiom`. The build
and `lake test` both fail if a file of the package is left out of the check.

## Building

The package needs Mathlib at the commit named in `lakefile.lean` and `lake-manifest.json`, on the
Lean version of `lean-toolchain`. A built Mathlib takes several gigabytes of disk; if you do not
have one, Lake downloads Mathlib's sources and `lake exe cache get` downloads its compiled files.

```
cd with-mathlib
lake exe cache get   # only if Mathlib's compiled files are not already in .lake/packages
lake build           # the library
lake test            # the checks below
lake exe pilean-mathlib-gallery   # writes examples/
```

With a built Mathlib already in `.lake/packages`, only the package's own modules are compiled. The
gallery and test programs contain no code of Mathlib. When the module of a figure imports Mathlib,
they read the compiled module at run time (`PILeanMathlibTest/Pictures.lean`).

`lake test` builds the library and then checks: the files of `examples/` byte for byte, the layout of
the diagrams and pictures, that the calls give the data of the figures for some objects of Mathlib
(`PILeanMathlibTest/Converters.lean`), that the code in the manual's chapter compiles, that the
floating-point points of the plots lie where the exact ones do, the number of pixels per unit, and
that the lakefile and the manifest name the same Mathlib commit.

`export/` is a package of its own. `lake exe pilean-mathlib-export`, run there, writes the code of the
examples that the manual shows into `examples/code/`, and `lake test` checks that these files are
current. This package uses SubVerso, which Lake downloads the first time. A project that requires
`pilean-mathlib` does not get it.
