# Objects of Mathlib as pictures of PILean

`pilean-mathlib` is an optional package beside PILean. It draws objects of
[Mathlib](https://github.com/leanprover-community/mathlib4), and each figure has a theorem in
Mathlib's own terms that says what the picture shows. Define the object, and then draw it:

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

The package also proves how near a plot is to the graph of a real function ("Plots against the real
numbers" below). The core of PILean cannot say this, because it has no real numbers.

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

The figures of a subject are in a module of `PILeanMathlib/Examples/` whose name ends in `Figures`,
and their theorems in the module without this ending. `figure_links` ties each theorem to its figure.
`lake test` changes the objects and the figures in a copy, and requires each change to break the
theorem (`PILeanMathlibTest/Mutations.lean`).

### Graphs, orders and trees

`PILeanMathlib/Combinatorics.lean` gives, for each kind of `PILean.Diagram` whose object Mathlib
has, a function from the Mathlib object to the kind's data and a theorem, stated with Mathlib's
definitions, that what the diagram draws is that object: a `SimpleGraph (Fin n)`'s drawn pairs are
its edges, a `Digraph`'s its arcs, an enumerated `PartialOrder`'s drawn edges its covers
(`CovBy`), a `YoungDiagram`'s drawn cells its cells, a `SemistandardYoungTableau`'s written entries
its entries, an `Equiv.Perm (Fin n)`'s cycle arrows `a → σ a` and wiring crossings its inversions,
a `DyckWord`'s rising steps its `U`s, and a `Finset`'s members are written inside its circle of a
Venn diagram ([`docs/PROOFS.md`](../docs/PROOFS.md), "Combinatorics against Mathlib").

`PILeanMathlib/Graph.lean`, `Quiver.lean`, `Trees.lean` and `FiniteOrder.lean` do the same for objects
on a type of your own: `FinGraph.ofGraph G` for a `SimpleGraph`, `FinQuiver.ofQuiver V` for a
`Quiver`, `BinTree.ofBinaryTree t` and `Forest.ofTree G r` for trees, `FinPoset.of α` and
`IndexLattice.ofOrder α` for a finite order, and `IndexLattice.divisors n`.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The Petersen graph | the edges are those of a `SimpleGraph (Fin 10)`, disjointness of the 2-subsets of `Fin 5` | ![](examples/petersen.svg) | ![](examples/petersen-dark.svg) |
| The cube of dimension 4 | an edge joins two words of `Fin 4 → Fin 2` iff they differ in exactly one digit; 32 edges | ![](examples/tesseract.svg) | ![](examples/tesseract-dark.svg) |
| The permutohedron | the edges are those of `SimpleGraph.mulCayley` for the three swaps of neighbors; in color iff `Equiv.Perm.sign σ = 1` | ![](examples/permutohedron.svg) | ![](examples/permutohedron-dark.svg) |
| The Paley graph of 13 | an edge joins two elements of `ZMod 13` iff their difference is a square | ![](examples/paley-13.svg) | ![](examples/paley-13-dark.svg) |
| The Turán graph on 9 vertices | the edges are those of `turanGraph 9 3`, which is `IsTuranMaximal 3` | ![](examples/turan-9-3.svg) | ![](examples/turan-9-3-dark.svg) |
| The product of a cycle and an edge | the edges are those of `cycleGraph 5 □ pathGraph 2`; in color iff the second entry is 1; 15 edges | ![](examples/prism-5.svg) | ![](examples/prism-5-dark.svg) |
| The McKay quiver of the cyclic group of order 5 for the weights 1 and 2 | the arrows are those of a `Quiver` on `ZMod 5`: `x` from `a` to `a + 1` and `y` from `a` to `a + 2`; that this is the McKay quiver of the representation is not proved | ![](examples/mckay-5.svg) | ![](examples/mckay-5-dark.svg) |
| A binary tree | the data is the `BinaryTree ℕ`, with left and right children, and each left child is to the left of its parent | ![](examples/binary-tree.svg) | ![](examples/binary-tree-dark.svg) |
| The numbers that come to 1 in at most eight steps of Collatz | the lines are the edges of a `SimpleGraph` proved to be a tree (`IsTree`); the numbers are exactly those that come to 1 in at most eight steps | ![](examples/collatz.svg) | ![](examples/collatz-dark.svg) |
| The divisors of 60 | the elements are `Nat.divisors 60`; an edge joins `a` to `b` iff `a ∣ b` and `b / a` is prime | ![](examples/divisors-60.svg) | ![](examples/divisors-60-dark.svg) |
| The divisors of 360 | a line with the number `p` joins `a` to `b` iff `p` is prime and `b = a * p`; no number is left out | ![](examples/divisors-360.svg) | ![](examples/divisors-360-dark.svg) |
| The subsets of `{0, 1, 2}` | an edge joins `a` to `b` iff `subset a ⋖ subset b` in `Finset (Fin 3)` | ![](examples/subsets.svg) | ![](examples/subsets-dark.svg) |
| The subsets of a set of four elements | the lines are the covers `⋖` of `Finset (Fin 4)`; in color iff the set has two elements | ![](examples/subsets-4.svg) | ![](examples/subsets-4-dark.svg) |
| The Young diagram of (5, 3, 3, 1) | the cells are those of `YoungDiagram.ofRowLens [5, 3, 3, 1]` | ![](examples/young.svg) | ![](examples/young-dark.svg) |
| The highest-weight tableau of (4, 3, 1) | the entries are those of `SemistandardYoungTableau.highestWeight` | ![](examples/highest-weight.svg) | ![](examples/highest-weight-dark.svg) |
| The cycles of `(0 3)(2 4)` | an arrow `a → b` iff `σ a = b` | ![](examples/cycles.svg) | ![](examples/cycles-dark.svg) |
| Its wiring diagram | the crossings are its six inversions, and its sign is `(-1)` to their number | ![](examples/wiring.svg) | ![](examples/wiring-dark.svg) |
| The Dyck word `UUDUUDDDUD` | the steps are the path of the `DyckWord`, rising exactly at its `U`s | ![](examples/dyck.svg) | ![](examples/dyck-dark.svg) |
| Multiples of 2, 3, 5 up to 12 | each number is inside the circle of each `Finset` iff it belongs to it | ![](examples/venn.svg) | ![](examples/venn-dark.svg) |

### Groups and Galois theory

`PILeanMathlib/Group.lean` gives the table of a group through an enumeration `e : Fin n ≃ G`
(`FinMagma.ofMul`): cell `(a, b)` holds `e a * e b`, the table is a group by the core's decidable
check, it is symmetric exactly when the group is commutative, its centre is `Subgroup.center G`,
and the arrows of a Cayley graph join `g` to `g * s`.

`(FinMagma.of G).subgroupLattice` has all subgroups of a finite group `G`, with the indices
(`PILeanMathlib/SubgroupLattice.lean`). The theorems of the lattices are about the data of the
drawing: the subgroups, the lines, the numbers, the colors and the names. A number without a free
place is left out of the drawing, and `IndexLattice.omittedDegrees` lists these; the theorems of the
figures say that there are none. The pictures suit groups up to about the order 12.
`FinMagma.fieldLattice` has the fields between the two fields of a Galois extension
(`PILeanMathlib/Galois.lean`).

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The Cayley table of `DihedralGroup 4` | cell `(a, b)` holds `a * b`; a group, not commutative; the elements whose row equals their column are `Subgroup.center`, `{1, r 2}` | ![](examples/dihedral-table.svg) | ![](examples/dihedral-table-dark.svg) |
| Its Cayley graph for `r` and `s` | every arrow joins `g` to `g * r 1` or `g * sr 0`; twelve arrows; every element has both | ![](examples/dihedral-cayley.svg) | ![](examples/dihedral-cayley-dark.svg) |
| Its subgroups | the drawn elements are all the subgroups of `DihedralGroup 4`, each once; edges are `⋖`; a dot is in colour iff its subgroup is `Normal` | ![](examples/dihedral-subgroups.svg) | ![](examples/dihedral-subgroups-dark.svg) |
| The subgroups of the symmetry group of a hexagon | the members are all of `Subgroup (DihedralGroup 6)`, each once, with the covers and the indices, none left out; in color iff `Normal`; the frames are the classes of conjugate subgroups that are not normal | ![](examples/subgroups-d6.svg) | ![](examples/subgroups-d6-dark.svg) |
| The Galois correspondence of `X³ - 2` | the right side has every `IntermediateField` of the splitting field over `ℚ`, each once, with the covers and the degrees; field `i` is the fixed field of subgroup `i`; each name is proved | ![](examples/galois-cubic.svg) | ![](examples/galois-cubic-dark.svg) |

### Lie theory and Coxeter groups

`PILeanMathlib/CartanMatrix.lean`, `Coxeter.lean` and `RootSystem.lean`: `A.dynkin` draws a Cartan
matrix of any rank, `M.diagram` a Coxeter matrix, `A.drawRoots` the root system of a Cartan matrix
with two rows, and `A.drawOrbit x y` the orbit of the weight `x • ω₁ + y • ω₂`. The numbers of a
Coxeter diagram that comes from a Cartan matrix are proved to be the orders of the products of two
simple reflections in Mathlib's Weyl group. That these relations present the Weyl group is not
proved.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The Dynkin diagram of E₈ | the diagram of `CartanMatrix.E 8` joins the vertices whose entries are not zero, and no other finite Cartan matrix has it | ![](examples/lie-e8.svg) | ![](examples/lie-e8-dark.svg) |
| The Dynkin diagrams of the named Cartan matrices | the nine matrices are finite Cartan matrices of the types A₅, B₅, C₅, D₆, E₆, E₇, E₈, F₄ and G₂ | ![](examples/lie-cartan.svg) | ![](examples/lie-cartan-dark.svg) |
| The roots of G₂ | the arrows are the twelve roots of Mathlib's root system of `CartanMatrix.G₂` | ![](examples/lie-g2-roots.svg) | ![](examples/lie-g2-roots-dark.svg) |
| An orbit of the Weyl group of G₂ | the dots are the orbit of `ω₁ + ω₂` under Mathlib's Weyl group | ![](examples/lie-g2-orbit.svg) | ![](examples/lie-g2-orbit-dark.svg) |
| The root system of B₂ and its dual | the drawn combinations are the roots, and the coroots, of one root system | ![](examples/lie-dual-roots.svg) | ![](examples/lie-dual-roots-dark.svg) |
| The Coxeter diagram of H₄ | a line for each entry of `CoxeterMatrix.H₄` other than 2; generators without a line commute | ![](examples/lie-h4.svg) | ![](examples/lie-h4-dark.svg) |
| Nine Coxeter diagrams | for the types A, B, E and F the numbers are the orders of the products of two simple reflections in Mathlib's Weyl group; for I₂(5), H₃ and H₄ the lines are listed | ![](examples/lie-coxeter.svg) | ![](examples/lie-coxeter-dark.svg) |

### Categories

`PILeanMathlib/Category.lean` realises a commutative diagram of PILean in a category: an object
for each object and a morphism for each arrow, between the objects of its ends
(`CommDiagram.Realisation`). Its `Commutes` says that the two paths of every claim compose to the
same morphism, and its `StylesHold` that every mark of an arrow's style is true of its morphism:
`↣` and `↪` are `Mono`, `↠` is `Epi`, `≅` is `IsIso`, `=` is an identity. For three shapes the
condition is Mathlib's own: the square of `f`, `g`, `h`, `i` commutes exactly when
`CommSq f g h i` (`square_commutes_iff`), the triangle exactly when `f ≫ g = h`
(`triangle_commutes_iff`), and the drawing `0 → X₁ ↣ X₂ ↠ X₃ → 0` of a short complex has its
marks justified and the complex exact exactly when `S.ShortExact` (`shortExact_iff`).

`string_diagram% f` reads the string diagram of a morphism `f` of a monoidal category from its term,
with a proof that the value of the diagram is `f` (`PILeanMathlib/StringDiagramRead.lean`).

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| A square of reductions in `Type` | the square is a `CommSq` of `ZMod 12 → ZMod 6 → ZMod 2` and `ZMod 12 → ZMod 4 → ZMod 2` | ![](examples/comm-square.svg) | ![](examples/comm-square-dark.svg) |
| `0 → A ↣ B ↠ C → 0` | for every short complex of a preadditive category with a zero object, the marks hold and it is exact iff it is `ShortExact` | ![](examples/short-exact.svg) | ![](examples/short-exact-dark.svg) |
| The laws of a monoid object | the diagrams are read from morphisms of Mathlib and have their values, for every `MonObj`; the laws are `mul_assoc`, `one_mul`, `mul_one` | ![](examples/monoid-object.svg) | ![](examples/monoid-object-dark.svg) |
| Two laws of a Hopf object | the same for `BimonObj.mul_comul`, and for the antipode, `HopfObj.antipode_left` and `HopfObj.antipode_right`; the laws with the unit and the counit are not drawn | ![](examples/hopf-object.svg) | ![](examples/hopf-object-dark.svg) |
| A dual pair and the Yang–Baxter equation | the same for `ExactPairing.evaluation_coevaluation`, one of the two identities of a dual pair, and `BraidedCategory.yang_baxter` | ![](examples/dual-braiding.svg) | ![](examples/dual-braiding-dark.svg) |
| Where the differentials of pages 2 and 3 of a spectral sequence can be | an arrow joins two places iff the `ComplexShape` of that page of `CohomologicalSpectralSequence` relates them | ![](examples/spectral-grading.svg) | ![](examples/spectral-grading-dark.svg) |

### Topology

`PILeanMathlib/Covering.lean`, `Braid.lean` and `Coloring.lean` draw coverings of a wedge of circles
from permutations or a finite group, braids and polygons from elements of a `FreeGroup`, and link
diagrams colored by a `Quandle`. Mathlib has no braid group; the package defines it by Artin's
presentation. No theorem says that a drawn covering is an `IsCoveringMap`.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| Coverings from two permutations and from `DihedralGroup 3` | a lift goes from `x` to `y` iff the permutation (the multiplication by the generator on the left) takes `x` to `y`; the first subgroup of the free group has index 3, the second is a kernel | ![](examples/group-coverings.svg) | ![](examples/group-coverings-dark.svg) |
| Three braids of words of `FreeGroup` | the crossings are the letters of the words; the first two words are different and give one element of `BraidGroup 3`, a presentation defined in this package | ![](examples/braid-words.svg) | ![](examples/braid-words-dark.svg) |
| Three relators as polygons | the boundaries are the reduced words of three elements of `FreeGroup String` | ![](examples/relators.svg) | ![](examples/relators-dark.svg) |
| Colorings of the trefoil and the figure-eight diagram | the inks are colorings by `Quandle.Dihedral 3` and `Quandle.Dihedral 5`; the figure-eight diagram has only constant colorings by three colors | ![](examples/knot-colorings.svg) | ![](examples/knot-colorings-dark.svg) |

### Logic, matrices and computation

`PILeanMathlib/Automaton.lean`, `Grammar.lean`, `NaturalDeduction.lean`, `MatrixTable.lean`,
`LinearSystem.lean` and `SortingNetwork.lean`: `Automaton.ofDFA`, `ofNFA` and `ofεNFA` draw an automaton
that accepts the words of Mathlib's, `Table.ofMatrix` writes a `Matrix`, and
`Elimination.ofSystem A b` solves a linear system over `ℚ`.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The multiples of three in binary | the `DFA` accepts a word iff three divides its binary number | ![](examples/dfa-multiples-of-three.svg) | ![](examples/dfa-multiples-of-three-dark.svg) |
| The third letter from the end is 1 | the `NFA` accepts a word iff its third letter from the end is 1 | ![](examples/nfa-third-letter-from-the-end.svg) | ![](examples/nfa-third-letter-from-the-end-dark.svg) |
| Letters in order | the `εNFA` accepts a word iff its letters are in order | ![](examples/epsilon-nfa-letters-in-order.svg) | ![](examples/epsilon-nfa-letters-in-order-dark.svg) |
| A parse tree of `x*(x+x)` | the tree is a parse tree for a `ContextFreeGrammar`, and the word is in its language | ![](examples/parse-tree.svg) | ![](examples/parse-tree-dark.svg) |
| A derivation of `A → B → C` from `A ∧ B → C` | `(a ⊓ b ⇨ c) ≤ a ⇨ b ⇨ c` in every `HeytingAlgebra` | ![](examples/natural-deduction.svg) | ![](examples/natural-deduction-dark.svg) |
| A derivation of `A ∨ ¬A` by contradiction | it proves `a ⊔ aᶜ = ⊤` in every `BooleanAlgebra`; no valid derivation without the rule RAA and without open hypotheses ends in this formula | ![](examples/excluded-middle.svg) | ![](examples/excluded-middle-dark.svg) |
| A linear system | each matrix has exactly the solutions of `A *ᵥ x = b`; the only one is `![1, 2, 3]` | ![](examples/linear-system.svg) | ![](examples/linear-system-dark.svg) |
| A matrix of rank two | `Matrix.rank` is the number of rows with a leading entry in the last matrix | ![](examples/matrix-rank.svg) | ![](examples/matrix-rank-dark.svg) |
| The Cartan matrix of E₈ | the entries are those of `CartanMatrix.E 8` | ![](examples/cartan-matrix-e8.svg) | ![](examples/cartan-matrix-e8-dark.svg) |
| Rock, paper, scissors | the entries are those of a `Matrix Hand Hand ℤ` with `gameᵀ = -game` | ![](examples/matrix-of-a-game.svg) | ![](examples/matrix-of-a-game-dark.svg) |
| A motion of the plane | the entries are those of a `Matrix.fromBlocks`, which rotates and then translates | ![](examples/block-matrix.svg) | ![](examples/block-matrix-dark.svg) |
| The sorting network of Batcher | the values at the right end are `f ∘ Tuple.sort f` | ![](examples/sorting-network.svg) | ![](examples/sorting-network-dark.svg) |

### Plane geometry

`PILeanMathlib/Triangle.lean`, `ConvexHull.lean`, `Voronoi.lean`, `NewtonPolygon.lean` and
`SimplicialComplex.lean` draw objects with exact coordinates, such as a `Finset (ℚ × ℚ)`.
A triangle is an `Affine.Triangle K (K × K)`, for `K = ℚ` or `K = QSqrt d` (`ℚ(√d)`), and its
centers and circles are proved to be those that Mathlib defines for the triangle in the Euclidean
plane. Mathlib has no Voronoi diagram, no Delaunay triangulation and no Newton polygon, so their
theorems say what the picture shows with Mathlib's distance, circumsphere, valuation and convex
hull. No theorem says that the triangles of a Delaunay triangulation fill the hull of the sites.
A picture shows the vertices, edges and triangles of a simplicial complex, so a complex with a
larger face is a problem of the picture.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The centers of a triangle | the circles are `circumsphere`, `insphere` and `ninePointCircle` of the `Affine.Triangle`, and the dots its vertices and its `circumcenter`, `centroid`, `orthocenter`, `incenter` and the center of the nine-point circle | ![](examples/triangle-centers.svg) | ![](examples/triangle-centers-dark.svg) |
| The excircles of an equilateral triangle | over `ℚ(√3)`, the circles are `insphere` and the three `exsphere {i}`, and the dots their centers | ![](examples/excircles.svg) | ![](examples/excircles-dark.svg) |
| The convex hull of 14 points | the region of the polygon is `convexHull ℝ` of the `Finset` | ![](examples/finset-hull.svg) | ![](examples/finset-hull-dark.svg) |
| A Minkowski sum | the region of the polygon on the right is the pointwise sum of the two convex hulls | ![](examples/finset-sum.svg) | ![](examples/finset-sum-dark.svg) |
| A Voronoi diagram | each cell is the set of the points of the box for which its site is a nearest one, and the cells cover the box | ![](examples/finset-voronoi.svg) | ![](examples/finset-voronoi-dark.svg) |
| The empty circles of a Delaunay triangulation | no site is inside the `circumsphere` of a triangle | ![](examples/finset-empty-circles.svg) | ![](examples/finset-empty-circles-dark.svg) |
| A Newton polygon at 2 | the chain is the lower border of the convex hull of the points on or above `(i, padicValRat 2 (P.coeff i))`, `i ∈ P.support` (a definition of this package) | ![](examples/newton-polygon.svg) | ![](examples/newton-polygon-dark.svg) |
| A Newton polytope | the region is `convexHull ℝ` of the exponents in the support of an `MvPolynomial (Fin 2) ℚ` | ![](examples/newton-polytope.svg) | ![](examples/newton-polytope-dark.svg) |
| The border of the octahedron | the vertices, edges and triangles are the faces of the `PreAbstractSimplicialComplex`, which has no larger face | ![](examples/octahedron.svg) | ![](examples/octahedron-dark.svg) |
| A ring of triangles with a tail | the faces drawn are those of a `Geometry.SimplicialComplex ℝ (ℝ × ℝ)`, whose space is the union of the facets | ![](examples/geometric-complex.svg) | ![](examples/geometric-complex-dark.svg) |

### Hyperbolic geometry

`PILeanMathlib/HyperbolicPlane.lean` proves that the drawn segments, circles and perpendicular
bisectors are those of the metric of `ℍ`. `m.segment`, `m.circle`, `m.bisector` and `m.polygon` draw the
images under the Möbius map of a matrix `m`, and are proved to be the images under Mathlib's action on
`ℍ` when the determinant is positive (`PILeanMathlib/MoebiusMap.lean`). The points must be above the
axis. A circle needs a point other than its center, and a bisector two different points. A bisector
also needs ends with coordinates in the field, and a vertical bisector is cut at the
height that you give. `Modular.drawDomain Γ` draws a fundamental domain of a
subgroup of `SL(2, ℤ)` (`PILeanMathlib/ModularDomain.lean`), and `Modular.drawConvergents q` a
continued fraction (`PILeanMathlib/Farey.lean`). The theorems of the domains are about the outlines
of the tiles, not about the filled region or the index of the group.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| A fundamental domain of `Γ(3)` | twelve tiles `g • 𝒟`, one for each coset up to the sign, form a fundamental domain of `CongruenceSubgroup.Gamma 3`; the drawn outlines are the borders `g • (𝒟 \ 𝒟ᵒ)` | ![](examples/gamma-3.svg) | ![](examples/gamma-3-dark.svg) |
| A fundamental domain of `Γ₀(11)` | twelve tiles `g • 𝒟` form a fundamental domain of `CongruenceSubgroup.Gamma0 11`; the drawn outlines are their borders, cut at the height 3/2 | ![](examples/gamma0-11.svg) | ![](examples/gamma0-11-dark.svg) |
| An equilateral triangle in the hyperbolic plane | the circles are `Metric.sphere`s of `ℍ`, the sides are the points with `dist p z + dist z q = dist p q`, the three sides are equal | ![](examples/hyperbolic-triangle.svg) | ![](examples/hyperbolic-triangle-dark.svg) |
| The powers of a hyperbolic map | the circles, segments and outlines are the images of one circle, one segment and one outline under the powers `g ^ k` of an element of `GL(2, ℝ)` acting on `ℍ`; the centers of neighboring circles are at a distance equal to the sum of the radii | ![](examples/moebius-powers.svg) | ![](examples/moebius-powers-dark.svg) |
| The continued fraction of 5/8 | the thick sides join each convergent of `GenContFract.of (5 / 8)` to the next; every side is the image of the imaginary axis under an element of `SL(2, ℤ)` | ![](examples/continued-fraction.svg) | ![](examples/continued-fraction-dark.svg) |

### Number theory and lattices

`PILeanMathlib/NumberTheory.lean` and `PILeanMathlib/Lattice.lean` tie the plots of sequences,
grids of numbers and lattices of the core to Mathlib. The figures compute with plain functions on
the natural numbers and the integers, and lemmas prove those equal to Mathlib's for every argument
(`totient'_eq`, `divisorCount_eq`, `isPrime'_iff`, `primeCount_eq`, `harmonic'_eq`,
`legendre'_eq`), so no theorem rests on a long computation by the kernel. A figure of a lattice of
independent periods draws exactly the points of `Submodule.span ℤ {ω₁, ω₂}` in its window, each
once (`PlaneLattice.mem_dots_iff`, `nodup_dots`).

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| Euler's totient, `1 ≤ n ≤ 100` | the points are exactly `(n, Nat.totient n)` | ![](examples/totient.svg) | ![](examples/totient-dark.svg) |
| The number of divisors, `1 ≤ n ≤ 100` | the points are exactly `(n, σ 0 n)` | ![](examples/divisor-count.svg) | ![](examples/divisor-count-dark.svg) |
| The prime-counting function, `2 ≤ n ≤ 100` | the points are exactly `(n, Nat.primeCounting n)`; the curve passes through `(n, n / (harmonic n - 1))` | ![](examples/prime-count.svg) | ![](examples/prime-count-dark.svg) |
| The Ulam spiral of `1, …, 441` | the cells are `1, …, 441` on a spiral, each next to the one before, no two at one place; filled iff `Nat.Prime` | ![](examples/ulam.svg) | ![](examples/ulam-dark.svg) |
| Quadratic residues modulo `3, 5, 7, 11, 13` | a cell is marked iff `a` is a nonzero square in `ZMod p` and shows `legendreSym p a`; no other cells | ![](examples/residues.svg) | ![](examples/residues-dark.svg) |
| The Gaussian primes, `|a|, |b| ≤ 7` | the dots are exactly the `a + b i` of the window, in colour iff `Prime (⟨a, b⟩ : GaussianInt)` (both directions proved) | ![](examples/gaussian-primes.svg) | ![](examples/gaussian-primes-dark.svg) |
| The odd binomial coefficients | a cell is filled iff `Odd (n.choose k)`, `n < 32` | ![](examples/pascal-mod-2.svg) | ![](examples/pascal-mod-2-dark.svg) |
| The lattice `ℤ(1, 0) + ℤ(1/2, 7/8)` | the dots are exactly the points of `Submodule.span ℤ {ω₁, ω₂}` in `[-3, 3] × [-2, 2]`, each once; the parallelogram `0, ω₁, ω₁ + ω₂, ω₂` | ![](examples/lattice.svg) | ![](examples/lattice-dark.svg) |
| A period lattice | the dots are the points of `PeriodPair.lattice` in the window; the coloured ones are the sublattice of `ω₁ + ω₂` and `ω₁ - ω₂` | ![](examples/period-lattice.svg) | ![](examples/period-lattice-dark.svg) |

### Analysis

`PILeanMathlib/RootsOfUnity.lean`, `Cantor.lean`, `Distribution.lean`, `PolynomialPlots.lean` and
`Meromorphic.lean`. The theorems of the polynomials are about the points that a line goes through,
not about the straight segments between them.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The twelfth roots of unity | the dots are the `z : ℂ` with `z ^ 12 = 1`, in colour iff `IsPrimitiveRoot z 12` | ![](examples/roots-of-unity.svg) | ![](examples/roots-of-unity-dark.svg) |
| Zeros and poles of `z³ / (z⁴ - 1)²` | `meromorphicOrderAt` is the written order at a circle, its opposite at a cross, and 0 at every other point of `ℂ` | ![](examples/orders.svg) | ![](examples/orders-dark.svg) |
| Six stages of the Cantor set | the drawn points of row `n` are `preCantorSet n` | ![](examples/cantor-set.svg) | ![](examples/cantor-set-dark.svg) |
| The binomial distribution, n = 12, p = 1/3 | the height given to the bar at `k` is `Bin(12, p).real {k}` | ![](examples/binomial.svg) | ![](examples/binomial-dark.svg) |
| Chebyshev polynomials of degree 1 to 5 | each of the 129 points of line `n` is on the graph of `Polynomial.Chebyshev.T ℝ n` | ![](examples/chebyshev.svg) | ![](examples/chebyshev-dark.svg) |
| Bernstein polynomials of degree 4 | each of the 129 points of line `k` is on the graph of `bernsteinPolynomial ℝ 4 k` | ![](examples/bernstein.svg) | ![](examples/bernstein-dark.svg) |

## Plots against the real numbers

PILean plots an exact function `g : ℚ → ℚ` as the polyline through its exact samples
`(x, g x)`, `x` on the grid `lo + k (hi - lo) / n`, `k = 0, …, n` (`PILean.Exact.samples`, in the
core). The package reads those samples as points of the real plane.

**The specification** (`PILeanMathlib/Polyline.lean`).

* `PILean.polyline ps` is the union of the closed segments joining consecutive points of the
  list `ps`.
* `PILean.IsVerticallyWithin S f s δ` says that the set `S` of the plane is *vertically within
  `δ`* of the graph of `f` over `s`: every point of `S` has its abscissa in `s`; above every
  abscissa of `s` there is a point of `S`; and every point `(x, y)` of `S` has `|y - f x| ≤ δ`.

The distance is measured vertically, above each abscissa, because that is how a plot is read:
at `x`, how far is the curve from `f x`? It is the stronger of the two usual notions.
`IsVerticallyWithin.hausdorffDist_le` proves that a set vertically within `δ` of a graph is
within Hausdorff distance `δ` of it as a subset of the plane (for the maximum metric). The
converse is false: where a graph is steep, the same graph moved sideways a little stays close to
it as a set and is far from it above each abscissa.

**The general theorem** (`PILeanMathlib/Interpolation.lean`, `PILeanMathlib/ExactPlot.lean`).

* `PILean.abs_chord_sub_le`: if `f` is continuous on `[u, v]` and twice differentiable on the
  open interval `(u, v)` with `|f''| ≤ M` there, the chord through `(u, f u)` and `(v, f v)` is
  within `M (v - u)² / 8` of `f` on `[u, v]`. An example beside it shows that `1 / 8` cannot be
  improved.
* `PILean.Exact.isVerticallyWithin_plot`: let `g : ℚ → ℚ` be plotted with `n ≥ 1` steps on
  `[lo, hi]`, `lo < hi`, and let `f : ℝ → ℝ` be continuous on `[lo, hi]` and twice differentiable
  on `(lo, hi)` with `|f''| ≤ M` there. If `|g x - f x| ≤ ε` at every point `x` of the grid, then
  the polyline through the exact samples of `g` is vertically within `ε + M h² / 8` of the graph
  of `f` over `[lo, hi]`, where `h = (hi - lo) / n`.

The hypotheses on `f` are stated with named derivatives: functions `f'` and `f''` such that
`HasDerivAt f (f' x) x` and `HasDerivAt f' (f'' x) x` at every `x` of the open interval.
Nothing is assumed at the two ends beyond the continuity of `f`. `abs_chord_sub_le_of_deriv` and
`isVerticallyWithin_plot_of_deriv` are the same theorems with `deriv f` and `deriv (deriv f)`.

**The example** (`PILeanMathlib/Examples/SineFigure.lean`, `PILeanMathlib/Examples/Sine.lean`).

![the sine from 97 exact samples](examples/sine-proved.svg)

The figure `sineFigure` plots `sineTaylor`, the Taylor polynomial of the sine at 0 of degree 15
(an exact function on the rationals), on the grid of 96 steps from −3 to 3. The theorem
`sineFigure_spec` says:

* the figure has one panel, whose only series is `sineSeries`;
* the points of that series are the 97 exact samples of `sineTaylor` on that grid,
  converted one by one to floating point (the core's theorem about exact function plots);
* the polyline through those exact samples is vertically within **δ = 1/2000** of the graph of
  the real sine over `[−3, 3]`.

The bound is `3¹⁷ / 17! + (1/16)² / 8`, rounded up: about `3.6 · 10⁻⁷` for the polynomial at the
grid points (`PILeanMathlib.abs_sin_sub_taylor_le`, from Mathlib's Taylor theorem with the Lagrange
remainder) and `1/2048` for joining samples `1/16` apart by straight segments, the second
derivative of the sine being at most 1 in absolute value. At the gallery size, 640 × 400, one
unit of the ordinate is 142.5 pixels, so δ is 0.071 pixel.

The theorem is stated about the figure and the definitions it is built from (`sineFigure`,
`sineSeries`, `sineTaylor`, `lo`, `hi`, `steps`). Changing the polynomial, the interval, the
number of steps or the series the figure plots changes what must be proved, and the build fails
until it is. `figure_links sineFigure sineFigure_spec` checks, when the package is built, that
the theorem is proved from the standard axioms and that its statement names the figure itself
(a statement about `sineSeries` alone is refused); it does not judge what the statement says.

**Certified plots of real functions** (`PILeanMathlib/CertifiedPlot.lean`,
`PILeanMathlib/CertifiedPlotBound.lean`; figures in `PILeanMathlib/Examples/RealFigures.lean`,
theorems in `PILeanMathlib/Examples/Real.lean`).

The sine's theorem as a kind. A `CertifiedPlot` holds the function's name, the exact rational
approximant drawn, the interval `[lo, hi]`, the number of steps and the bound `delta`; its figure
writes the name, the interval, the number of samples and the bound in its title (this module
needs PILean only). `CertifiedPlot.Certifies c f` is `IsVerticallyWithin` of the polyline through
the exact samples and the graph of `f` over `[lo, hi]` at `delta`; `CertifiedPlot.certifies_of`
proves it from an error `ε` at the grid points, `|f''| ≤ M` on the open interval and
`ε + M h² / 8 ≤ delta`. Three tools bound `ε`: `abs_sub_taylor_le` (Taylor at `0` with the
Lagrange remainder, for a function with derivatives of every order), `abs_arctan_sub_arctanSumR_le`
(the arctangent's series to `n` terms is within `r²ⁿ |x|` for `|x| ≤ r`, by the mean value
theorem) and `abs_sub_sqrt_le` (`|r - √x| ≤ |r² - x| / √x`, so squares checked by the kernel
bound a square root); the logarithm uses Mathlib's `Real.abs_log_sub_add_sum_range_le`. Each
figure's theorem names the function, the interval, the number of steps and the bound, pins the
title and the one curve, and proves `Certifies`.

| Figure | Approximant | Bound | Pixels at the gallery size | Light | Dark |
|---|---|---|---|---|---|
| `sin` on `[−3, 3]`, 96 steps | Taylor polynomial of degree 15 | `1/2000` | 0.071 | ![](examples/sine-proved.svg) | ![](examples/sine-proved-dark.svg) |
| `exp` on `[−2, 2]`, 128 steps | Taylor polynomial of degree 15 | `1/1000` | 0.036 | ![](examples/exp-proved.svg) | ![](examples/exp-proved-dark.svg) |
| `cos` on `[−3, 3]`, 96 steps | Taylor polynomial of degree 16 | `1/2000` | 0.071 | ![](examples/cos-proved.svg) | ![](examples/cos-proved-dark.svg) |
| `log` on `[1/2, 3/2]`, 64 steps | 20 terms of the series at 1 | `1/8000` | 0.025 | ![](examples/log-proved.svg) | ![](examples/log-proved-dark.svg) |
| `arctan` on `[−3/4, 3/4]`, 48 steps | 20 terms of the series at 0 | `1/5000` | 0.029 | ![](examples/arctan-proved.svg) | ![](examples/arctan-proved-dark.svg) |
| `√` on `[1/4, 4]`, 120 steps | square roots to 30 binary digits (squares checked by the kernel at the 121 grid points) | `1/4000` | 0.048 | ![](examples/sqrt-proved.svg) | ![](examples/sqrt-proved-dark.svg) |

Each bound is the approximant's error at the grid points (at most about `10⁻⁵`, and `10⁻⁸` for
the square root) plus `M h² / 8` with `M` the maximum of `|f''|` on the whole interval: that
second term is nearly all of it, and it is loose where `|f''|` is smaller (the exponential near
`−2`, the logarithm near `3/2`, the square root near `4`, the arctangent near `0`). The pixels
are those of the ordinate at the gallery size, computed by `lake test` in floating point (tested,
not proved). The intervals are where these approximants converge fast enough: the series of the
logarithm at 1 and of the arctangent at 0 converge slowly near the ends of their discs, and a
rational approximant cannot use the irrational constants (`log 2`, `π`) that would widen them.

## The field of the regular polygons

`PILean.Exact.RealCyc m` is a field of numbers of a picture: the rational combinations of the numbers
`cos (2πk/m)`. The package proves it against the real numbers (`PILeanMathlib/RealCyc.lean`, with
`RealCyc.val : RealCyc m → ℝ` for the value of a number and `RealCyc.Normal` for the lists in normal
form, which are those that the operations give):

* the operations have the values that their names say (`val_scalar_add`, `val_scalar_mul`,
  `val_scalar_div` and the others), and two numbers in normal form with one value are equal
  (`val_injective`);
* for a number in normal form, `isZero` holds exactly when the value is zero (`isZero_iff`) and `pos`
  exactly when it is positive (`pos_iff`);
* `unit? t` is `(cos 2πt, sin 2πt)` (`val_unit?`), it is defined for every multiple of the turn
  `1 / m` when 4 divides `m` (`unit?_isSome`), and `Picture.vertex n k` is the vertex `k` of the
  regular `n`-gon (`val_vertex`);
* a root that `sqrt?` gives is the square root (`val_sqrt?`), and `sqrt?` gives the root of `r² P`
  for each rational `r` and each product `P` of different primes that divide `m`, with the prime 2
  only when 8 divides `m` (`sqrt?_isSome`, in `PILeanMathlib/RealCyc/Sqrt.lean`).

## What is not proved

What no theorem of PILean covers is how the exact marks are drawn: floating point, the frame, text,
colors and the rasterizer. The places of the labels are choices of the drawing. For the plots of
real functions this means:

* **From the exact numbers to the pixels.** The theorem is about the exact samples, which are
  rational numbers, and the polyline through them in the real plane. PILean then converts each
  sample to a floating-point number, maps it to the page and rasterises the line; that last step
  is floating point and tested, not proved. So the statement is not "the pixels are within 0.071
  pixel of the sine"; it is "the exact polyline is within 1/2000 of the sine, and the picture is
  drawn from the exact polyline by tested floating-point code".
* The curve drawn is a line of a certain width; nothing is said about its width or its ends.
* Each function needs a rational approximation with a proved error at the grid points and a
  bound on the second derivative; the sine and the five certified plots above have them.

## Axioms

Every theorem depends on `propext`, `Classical.choice` and `Quot.sound` only.
`PILeanMathlib/Axioms.lean` checks every declaration of the package's modules (theorems and
definitions alike, without a list of names) and fails the build if one depends on another axiom,
or if the package declares an `axiom`, used or not; the build and `lake test` both fail if a file
of the package is left out of the check.
There is no `sorry`, no `native_decide`, and no definition the compiler replaces under a
theorem's subject.

## Building

The package needs Mathlib at the commit named in `lakefile.lean` and `lake-manifest.json`, on the
Lean version of `lean-toolchain`. A built Mathlib takes several gigabytes of disk; if you do not
have one, Lake downloads Mathlib's sources and `lake exe cache get` downloads its compiled files.

```
cd with-mathlib
lake exe cache get   # only if Mathlib's compiled files are not already in .lake/packages
lake build           # the library, with every theorem
lake test            # the checks below
lake exe pilean-mathlib-gallery   # writes examples/
```

With a built Mathlib already in `.lake/packages`, only the package's own modules are compiled. The
gallery and test programs contain no code of Mathlib. When the module of a figure imports Mathlib,
they read the compiled module at run time (`PILeanMathlibTest/Pictures.lean`).

`lake test` builds the library and then checks what the theorems do not cover: the files of
`examples/` byte for byte, the layout of the diagrams and pictures, that each change to a figure or an
object breaks its theorem, that the code in the manual's chapter compiles, that the floating-point points of the plots lie where the exact ones do,
the number of pixels per unit used above, and that the lakefile and the manifest name the same
Mathlib commit. The changes take most of the time; `PILeanMathlibTest/Main.lean` says how to run
them in parts.

`export/` is a package of its own. `lake exe pilean-mathlib-export`, run there, writes the code of the
examples that the manual shows into `examples/code/`, and `lake test` checks that these files are
current. This package uses SubVerso, which Lake downloads the first time. A project that requires
`pilean-mathlib` does not get it.

## Next steps

Not in this package:

* interval arithmetic, to obtain the approximation `g` and its error bound mechanically instead
  of by a hand-chosen Taylor polynomial (existing Lean libraries for it track other Mathlib
  versions or use `native_decide` in places);
* certified plots of functions other than the sine, the cosine, the exponential, the logarithm, the
  arctangent and the square root;
* exact geometry: carrying the bound through the axis scales and the rasteriser, so that a
  statement can be made about pixels;
* grids that are not uniform, and bounds from a Lipschitz derivative instead of a second
  derivative.
