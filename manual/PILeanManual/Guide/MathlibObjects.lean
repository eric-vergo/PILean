/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open PILeanManual

#doc (Manual) "Drawing Mathlib Objects" =>
%%%
tag := "mathlib-objects"
%%%

The package `pilean-mathlib` draws objects of Mathlib. You define the object, and one call draws
it. Each picture of this chapter also has a theorem, which says in the terms of Mathlib what the
picture shows.

:::mathlibExample "lie-e8" (alt := "The Dynkin diagram of type E8: seven vertices in a row, numbered 1, 3, 4, 5, 6, 7 and 8, and the vertex 2 above the vertex 4.")
The Dynkin diagram of `CartanMatrix.E 8`. The lines are the entries that are not zero, and the
diagram determines the matrix.
:::

:::mathlibExample "lie-g2-roots" (alt := "Twelve arrows from one point, six short and six long. The two simple roots are thick, the positive roots have names, and one chamber is blue.")
The arrows are the twelve roots of the root system that Mathlib makes from `CartanMatrix.G₂`.
:::

:::mathlibExample "permutohedron" (alt := "Twenty-four permutations as the vertices of a polyhedron with squares and hexagons. Half of the vertices are in color.")
A Cayley graph of the symmetric group. You choose the places of the vertices, and Mathlib's
`SimpleGraph` gives the edges. The even permutations are in color.
:::

:::mathlibExample "subgroups-d6" (alt := "The sixteen subgroups of the dihedral group of order 12 in four rows, with lines and indices between them. Seven are in color, and dashed frames hold the other ones.")
All subgroups of `DihedralGroup 6`, with the index at each line. The normal subgroups are in
color, and a dashed frame holds a class of conjugate subgroups.
:::

:::mathlibExample "gamma-3" (alt := "Twelve tiles of the modular tessellation in the disk, around one corner. Together they are a region with curved sides.")
A fundamental domain of the congruence subgroup `Gamma 3`: twelve images of Mathlib's domain `𝒟`.
:::

# Your First Picture
%%%
tag := "mathlib-objects-start"
%%%

Add the package to the `lakefile.lean` of a project with Lean 4.36.0. Here `<commit>` is a full
commit hash of PILean ({ref "install"}[Adding PILean to a Project]).

```leanText
require mathlib from
  git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"
require «pilean-mathlib» from
  git "https://github.com/eric-vergo/PILean" @ "<commit>" / "with-mathlib"
```

In a `lakefile.toml`:

```tomlText
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.36.0"

[[require]]
name = "pilean-mathlib"
git = "https://github.com/eric-vergo/PILean"
subDir = "with-mathlib"
rev = "<commit>"
```

Then get the packages and the compiled files of Mathlib:

```shellText
lake update
lake exe cache get
```

Put the object and its picture into a module of the project, for example
`MyProject/Pictures.lean`:

```leanText
import PILean
import PILeanMathlib

open PILean PILean.Picture

/-- The Cartan matrix of type E₈. -/
def e8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

/-- Its Dynkin diagram. -/
def e8Figure : Picture ℚ where
  elems := [e8.dynkin]
```

Build the module and draw the picture:

```shellText
lake build MyProject.Pictures
lake exe pilean-mathlib-show pictures MyProject.Pictures e8Figure
```

This writes the picture as SVG and PNG, light and dark, into the folder `pictures`. Open
`pictures/e8Figure.svg` in a browser. You can also use `#eval`
({ref "first-picture"}[A First Picture]), but here it is slow.

A graph, an order, a group or an automaton is drawn from a finite type. The type needs a numbering
(`FinEnum`) and names (`PicName`). The package has them for `Fin n`, `ZMod n`, permutations,
dihedral groups, finite sets and products. For your own type, write
`deriving DecidableEq, FinEnum, PILean.Diagram.PicName`.

Lean checks the theorems of this chapter when `pilean-mathlib` is built. This manual shows their
statements from the source files.

# Lie Theory
%%%
tag := "mathlib-objects-lie"
%%%

`dynkin` draws a Cartan matrix of each rank, and `diagram` draws a Coxeter matrix. `drawRoots`
and `drawOrbit` need a Cartan matrix with two rows.
{ref "algebra-pictures"}[Roots, Strings and Spectral Sequences] has the options.

:::mathlibExample "lie-dual-roots" (alt := "Two root systems side by side, each with eight arrows. The long simple root on the left has the short simple coroot on the right.")
The roots of `CartanMatrix.B 2`, and the coroots, which are the roots of the transposed matrix.
:::

# Graphs and Orders
%%%
tag := "mathlib-objects-graphs"
%%%

`FinGraph.ofGraph` draws a `SimpleGraph`. The name can be one of Mathlib, such as `cycleGraph 5`
or `turanGraph 9 3`, and the graph can be your own. `FinPoset.of` and `IndexLattice.ofOrder`
draw a partial order by its covers `⋖`. Refer also to
{ref "combinatorics"}[Combinatorics and Order].

:::mathlibExample "divisors-360" (alt := "The twenty-four divisors of 360 in seven rows, from 1 to 360. Each line has the number 2, 3 or 5.")
A line with the number `p` goes from `a` up to `b` exactly when `p` is prime and
`b = a * p`.
:::

# Groups and Fields
%%%
tag := "mathlib-objects-groups"
%%%

`FinMagma.of` is the table of a finite group. From it come the Cayley table, a Cayley graph and
the lattice of the subgroups. A lattice is easy to read for a group with at most about twelve
elements.

:::mathlibExample "galois-cubic" (alt := "On the left, the six subgroups of the symmetric group on three letters with their indices. On the right, the six fields between the rational numbers and the splitting field, with the degrees.")
The Galois correspondence of the splitting field of `X³ - 2`. Field `i` on the right is the
fixed field of subgroup `i` on the left. The package proves the isomorphism with the Galois
group.
:::

# Automata and Logic
%%%
tag := "mathlib-objects-logic"
%%%

`Automaton.ofDFA`, `ofNFA` and `ofεNFA` draw the automata of Mathlib. A derivation of natural
deduction becomes a statement about all Heyting algebras or all Boolean algebras.
{ref "logic-pictures"}[Matrices, Proofs and Machines] has more pictures of this kind.

:::mathlibExample "dfa-multiples-of-three" (alt := "A state diagram with the states 0, 1 and 2 in a row and arrows for the digits 0 and 1. State 0 has the start arrow and a double ring.")
This `DFA` accepts a word of binary digits exactly when three divides the number.
:::

:::mathlibExample "excluded-middle" (alt := "A tree of rules of natural deduction that ends in A or not A. Each hypothesis is in brackets.")
The derivation proves `a ⊔ aᶜ = ⊤` in each `BooleanAlgebra`. No valid derivation without the rule
RAA and without open hypotheses ends in this formula.
:::

# Linear Algebra
%%%
tag := "mathlib-objects-linear"
%%%

`Table.ofMatrix` writes a `Matrix`. `Elimination.ofSystem A b` solves `A *ᵥ x = b` over `ℚ`
and shows each step.

:::mathlibExample "linear-system" (alt := "Six matrices in a row with arrows between them. The row operations are over the arrows, and the last matrix has the identity on the left and 1, 2, 3 on the right.")
Each matrix has the same solutions as `A *ᵥ x = b`, and the only solution is `![1, 2, 3]`.
:::

# Plane Geometry
%%%
tag := "mathlib-objects-plane"
%%%

The points have exact coordinates in `ℚ` or `ℚ(√d)`. The theorems are about the same points in
the Euclidean plane of Mathlib. {ref "constructions"}[Constructions of Plane Geometry] and
{ref "computational-geometry"}[Computational Geometry] have the constructions.

:::mathlibExample "triangle-centers" (alt := "A triangle with its circumcircle, incircle and nine-point circle. A dashed line goes through the points O, G, N and H.")
The circles are the `circumsphere`, the `insphere` and the `ninePointCircle` of an
`Affine.Triangle`, and the dots are its centers.
:::

:::mathlibExample "finset-voronoi" (alt := "Nine points in a box, the cells of their Voronoi diagram with one cell filled, and the triangles of a Delaunay triangulation.")
Mathlib has no Voronoi diagram. The theorem says it with the distance of Mathlib: in the cell of a
point, no other point of the set is nearer.
:::

# The Hyperbolic Plane and Number Theory
%%%
tag := "mathlib-objects-hyperbolic"
%%%

These pictures are in `ℍ` or in the disk. A matrix `m` draws the images under its Möbius map
with `m.segment`, `m.circle` and `m.polygon`. {ref "hyperbolic-plane"}[The Hyperbolic Plane]
has the segments, circles and tiles themselves.

:::mathlibExample "moebius-powers" (alt := "Eleven circles in a chain along an arc from the point -1 to the point 1 of the real line, each in a tile with four curved sides. The middle circle and tile are in another color.")
One circle, one segment and one tile, and their images under the powers of a matrix, which acts on
`ℍ` as in Mathlib. Neighboring circles touch.
:::

:::mathlibExample "continued-fraction" (alt := "The Farey tessellation between 0 and 1 as half circles on a line. A thick path goes from 0 over 1, 1/2 and 2/3 to 5/8.")
The thick sides go from each convergent of `GenContFract.of (5 / 8)` to the next one.
:::

# Categories and Topology
%%%
tag := "mathlib-objects-categories"
%%%

`string_diagram% f` reads the string diagram from a morphism `f` of a monoidal category, and
proves that the diagram has the value `f`.
{ref "algebra-pictures"}[Roots, Strings and Spectral Sequences] and
{ref "topology"}[Knots, Surfaces and Complexes] have the drawings without Mathlib.

:::mathlibExample "monoid-object" (alt := "Two equations of string diagrams. In the first one, two ways to join three wires are equal. In the second one, a small circle on either side of a wire can be removed.")
The laws of a monoid object. The theorem is about each `MonObj M` in each monoidal category.
:::

:::mathlibExample "braid-words" (alt := "Two braids on three strands with an equals sign between them, and a braid on four strands with five crossings.")
Three elements of a `FreeGroup` as braids. The first two are different words, and they are equal
in the braid group. Mathlib has no braid group, so the package defines it by the relations of
Artin.
:::

# Plots of Exact Data
%%%
tag := "mathlib-objects-plots"
%%%

A plot can show a function of Mathlib at exact points. For a real function, a theorem can give a
bound for the distance from the graph
({ref "number-theory-certified"}[Certified Plots of Real Functions]).

:::mathlibExample "sine-proved" (alt := "The graph of the sine from -3 to 3.")
The line through 97 exact points is at most `1 / 2000` from the graph of `Real.sin`, measured
vertically.
:::

# All Objects
%%%
tag := "mathlib-objects-table"
%%%

The name of an object is a link to a picture of it on GitHub. The
[gallery](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/README.md#the-gallery) has
all pictures of the package.

The last column says what the theorem is about:

* *lines*: the lines, regions or points of the drawing, at their exact places
* *data*: the values that the drawing reads, such as the list of the subgroups or the entries of a
  matrix. That the drawing shows them correctly is tested, not proved.

In both cases, no theorem is about the pixels or the places of the labels. A star marks an object
that Mathlib does not define. There the definition is one of PILean.

The calls use this line:

```leanText
open PILean PILean.Picture PILean.Diagram PILean.Algebra PILean.Logic
  PILean.Exact PILean.Topology PILean.Hyperbolic
```

:::table +header
*
  * Object
  * Call
  * Theorem
  * About
*
  * [`Matrix (Fin n) (Fin n) ℤ` as a Cartan matrix](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/lie-cartan.svg)
  * `A.dynkin`
  * The bonds are the entries that are not zero. A finite Cartan matrix is determined by them.
  * data
*
  * [`CoxeterMatrix (Fin n)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/lie-coxeter.svg)
  * `M.diagram`
  * The bonds are the entries other than 2. They determine the matrix. That the relations with
    these numbers present the Weyl group is not proved.
  * data
*
  * [Root system of a Cartan matrix with two rows](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/lie-g2-roots.svg)
  * `A.drawRoots`
  * The arrows are the roots of a `RootPairing` with this matrix.
  * data
*
  * [Orbit of its Weyl group](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/lie-g2-orbit.svg)
  * `A.drawOrbit x y`
  * The dots are the orbit of `x • ω₁ + y • ω₂`.
  * data
*
  * [`SimpleGraph V`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/petersen.svg)
  * `(FinGraph.ofGraph G).figure`
  * A line joins `a` and `b` exactly when `G.Adj a b`.
  * lines
*
  * [`SimpleGraph.hypercube n`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/tesseract.svg) \*
  * `(FinGraph.ofGraph (.hypercube n)).figure`
  * A line joins two words of digits exactly when they differ in one digit.
  * lines
*
  * `Digraph (Fin n)`
  * `(FinGraph.ofDigraph G).figure`
  * An arrow goes from `a` to `b` exactly when `G.Adj a b`.
  * data
*
  * [`Quiver V`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/mckay-5.svg)
  * `(FinQuiver.ofQuiver V).figure`
  * The arrows are those of the quiver, with their names.
  * lines
*
  * [`BinaryTree α`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/binary-tree.svg)
  * `(BinTree.ofBinaryTree t).figure`
  * The lines go from each node to its children.
  * lines
*
  * [`SimpleGraph V` with `IsTree`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/collatz.svg)
  * `(Forest.ofTree G r).figure`
  * The lines are the edges, and they go down from the root `r`.
  * lines
*
  * [`PartialOrder α`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/subsets.svg)
  * `(FinPoset.of α).figure`
  * A line goes up from `a` to `b` exactly when `a ⋖ b`.
  * lines
*
  * [`PartialOrder α`, with numbers at the lines](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/subsets-4.svg)
  * `(IndexLattice.ofOrder α).draw`
  * The covers `⋖`, and the number that you give to each.
  * data
*
  * [Divisors of `n`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/divisors-360.svg)
  * `(IndexLattice.divisors n).draw`
  * The covers of divisibility, each with its prime quotient.
  * data
*
  * [`YoungDiagram`, `Nat.Partition n`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/young.svg)
  * `(YoungShape.ofYoungDiagram μ).figure`, `(YoungShape.ofPartition p).figure`
  * The cells of `μ`, and the parts of `p` as the lengths of the rows.
  * data
*
  * [`SemistandardYoungTableau μ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/highest-weight.svg)
  * `(Tableau.ofSSYT T).figure`
  * The entries are those of `T`.
  * data
*
  * [`Equiv.Perm (Fin n)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/cycles.svg)
  * `(FinPerm.ofPerm σ).figure FinPerm.cycles`, `(FinPerm.ofPerm σ).figure FinPerm.wiring`
  * The arrows go from `a` to `σ a`. The crossings are the inversions.
  * data
*
  * [`DyckWord`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/dyck.svg)
  * `(LatticePath.ofDyckWord w).figure`
  * A step goes up exactly at a letter `U`.
  * data
*
  * [`Finset`s, as a Venn diagram](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/venn.svg)
  * `(SetSystem.ofFinsets sets).vennFigure`
  * A number is written in a circle exactly when it is in that set.
  * data
*
  * [`Group G`, finite](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/dihedral-table.svg)
  * `(FinMagma.of G).tableFigure`, `(FinMagma.of G).cayleyFigure gens places`
  * The entries are the products. The arrows go from `g` to `g * s`.
  * data
*
  * [`Subgroup G`, all of them](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/subgroups-d6.svg)
  * `((FinMagma.of G).subgroupLattice "G").draw`
  * Each subgroup once, the covers, the indices, the normal subgroups and the conjugates.
  * data
*
  * [`IntermediateField F E` of a Galois extension](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/galois-cubic.svg)
  * `(FinMagma.fieldLattice G).draw`
  * The same for the fields and the degrees. You supply the isomorphism of `G` with the Galois
    group.
  * data
*
  * [`DFA`, `NFA`, `εNFA`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/nfa-third-letter-from-the-end.svg)
  * `(Automaton.ofDFA M).picture`, `(Automaton.ofNFA M).picture`, `(Automaton.ofεNFA M).picture`
  * The automaton of the drawing accepts the same words.
  * data
*
  * [`ContextFreeGrammar`, a parse tree](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/parse-tree.svg) \*
  * `t.toSyntaxTree.picture`
  * A word is in the language exactly when it has a parse tree. The leaves are its letters.
  * data
*
  * [`HeytingAlgebra`, `BooleanAlgebra`: a derivation](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/natural-deduction.svg) \*
  * `derivation.picture`
  * The open hypotheses are below the conclusion in each such algebra.
  * data
*
  * [`Matrix m n R`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/cartan-matrix-e8.svg)
  * `(Table.ofMatrix A).picture`, `(Table.ofIndexed A).picture`, `(Table.ofBlocks A).picture`
  * The entries are those of `A`.
  * data
*
  * [`A *ᵥ x = b` over `ℚ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/linear-system.svg)
  * `(Elimination.ofSystem A b).picture`
  * Each matrix has the same solutions.
  * data
*
  * [`Matrix.rank` over `ℚ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/matrix-rank.svg)
  * `(Elimination.ofMatrix A).picture`
  * The rank is the number of the leading entries in the last matrix.
  * data
*
  * [`Tuple.sort`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/sorting-network.svg)
  * `(SortingNetwork.batcher 3).picture (List.ofFn f)`
  * The values at the right are `f ∘ Tuple.sort f`.
  * data
*
  * [`Affine.Triangle K (K × K)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/excircles.svg)
  * `T.draw`, `T.toTri.incircle.draw`, …
  * The centers and circles are those of Mathlib.
  * data
*
  * [`convexHull ℝ` of a `Finset (ℚ × ℚ)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/finset-hull.svg)
  * `s.drawHull`, `s.drawMinkowski t`
  * The polygon is the border of the hull, or of the sum of the two hulls.
  * lines
*
  * [Voronoi diagram of a `Finset (ℚ × ℚ)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/finset-voronoi.svg) \*
  * `s.drawVoronoi lo hi`
  * The cell of `p` has the points of the box that have `p` as a nearest point of `s`.
  * lines
*
  * [Delaunay triangulation](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/finset-empty-circles.svg) \*
  * `s.drawDelaunay`, `s.drawEmptyCircles`
  * No point of `s` is inside the `circumsphere` of a triangle.
  * lines
*
  * [Newton polygon of `P : ℚ[X]`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/newton-polygon.svg) \*
  * `coeffs.drawNewtonPolygon p`
  * The lower border of the hull of the points above the `p`-adic valuations. `coeffs :
    CoeffList P` is the list of the coefficients.
  * lines
*
  * [Newton polytope of `P : MvPolynomial (Fin 2) ℚ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/newton-polytope.svg) \*
  * `terms.drawNewtonPolytope`
  * The hull of the exponents. `terms : TermList P` is the list of the terms.
  * lines
*
  * [`PreAbstractSimplicialComplex α`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/octahedron.svg)
  * `K.draw position`
  * The vertices, edges and triangles are the faces of `K`.
  * lines
*
  * [`Geometry.SimplicialComplex ℝ (ℝ × ℝ)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/geometric-complex.svg)
  * `K.draw`, then `K.toGeometry h`
  * From the picture to Mathlib: the faces drawn are those of `K.toGeometry h`.
  * lines
*
  * [Segments and spheres of `ℍ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/hyperbolic-triangle.svg)
  * `UHP.segment p q`, `UHP.circle o p`
  * The drawn points are those that the distance of `ℍ` gives.
  * lines
*
  * [Action of `GL (Fin 2) ℝ` on `ℍ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/moebius-powers.svg)
  * `m.segment p q`, `m.circle o p`, `m.polygon ps`, for `m : Mob K`
  * The drawing is the image of the drawing without `m`.
  * lines
*
  * [Subgroup `Γ` of `SL(2, ℤ)`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/gamma0-11.svg)
  * `Modular.drawDomain Γ`, `Modular.drawDomainDisk Γ`
  * The lines are the borders of tiles `g • 𝒟` that form a fundamental domain.
  * lines
*
  * [`GenContFract.of q`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/continued-fraction.svg)
  * `Modular.drawConvergents q`, `Modular.drawFarey n`
  * The thick sides join the convergents. Each side is an image of the imaginary axis.
  * lines
*
  * [Morphism of a `MonoidalCategory`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/hopf-object.svg)
  * `(string_diagram% f).draw`
  * The value of the diagram is `f`.
  * data
*
  * [`CommSq`, triangles, `ShortComplex.ShortExact`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/comm-square.svg)
  * `(CommDiagram.square objects arrows).figure`, …
  * The square commutes exactly when `CommSq f g h i`. The other two are similar.
  * data
*
  * [Page `r` of a `CohomologicalSpectralSequence`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/spectral-grading.svg)
  * `(SpectralPage.cohomological r places).draw`
  * The arrows show where a differential can be different from zero.
  * data
*
  * [Action of a `FreeGroup`, as a covering of circles](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/group-coverings.svg)
  * `(RoseCover.ofPerms σ).draw`, `(RoseCover.ofGroup g).draw`
  * The arrows are those of `Quiver.SchreierGraph`. That the drawing is a covering space is not
    proved.
  * data
*
  * [`FreeGroup`, as a braid](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/braid-words.svg) \*
  * `(BraidWord.ofFreeGroup w).draw`
  * The crossings are the letters of `w`.
  * data
*
  * [`FreeGroup String`, as a polygon](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/relators.svg)
  * `(EdgeWord.ofFreeGroup r).draw`
  * The border is the reduced word of `r`.
  * data
*
  * [`Quandle Q`: a coloring of a knot diagram](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/knot-colorings.svg)
  * `d.drawColoring ink f`
  * The law of the quandle holds at each crossing. That the colorings are an invariant of the
    knot is not proved.
  * data
*
  * [`z ^ n = 1` in `ℂ`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/roots-of-unity.svg)
  * `drawRootsOfUnity n`
  * The dots are the roots, in color when `IsPrimitiveRoot z n`.
  * lines
*
  * [`preCantorSet n`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/cantor-set.svg)
  * `drawCantor stages`
  * Row `n` has the points of `preCantorSet n`.
  * lines
*
  * [`Nat.choose` modulo `m`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/pascal-mod-2.svg)
  * `(pascalMod rows m).figure`
  * A cell is filled exactly when `m` does not divide the coefficient.
  * data
*
  * [Binomial distribution](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/binomial.svg)
  * `drawBinomial n p`
  * The heights are the probabilities.
  * data
*
  * [`Polynomial.Chebyshev.T`, `bernsteinPolynomial`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/chebyshev.svg)
  * `chebyshevSeries n`, `bernsteinSeries n k`
  * The points that a line goes through are on the graph. Nothing is said about the points
    between them.
  * data
*
  * [`meromorphicOrderAt` of a rational function](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/orders.svg)
  * `plot.figure`, for `plot : RationalPlot`
  * The orders at the marked zeros and poles, and the order 0 elsewhere.
  * data
*
  * [`Submodule.span ℤ {ω₁, ω₂}`, `PeriodPair.lattice`](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/lattice.svg)
  * `lattice.figure`, for `lattice : PlaneLattice`
  * The dots are the points of the lattice in the window.
  * lines
*
  * [`Nat.totient`, `Nat.primeCounting`, `legendreSym` and others](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/totient.svg)
  * `plot.figure`, for a `SeqPlot` or a `CellPlot`
  * Each figure has a theorem that its values are those of the function.
  * data
*
  * [`Real.sin`, `Real.exp`, `Real.log` and others](https://github.com/eric-vergo/PILean/blob/main/with-mathlib/examples/exp-proved.svg)
  * `plot.figure`, for `plot : CertifiedPlot`
  * The line through the exact points is near the graph, with a bound.
  * data
:::

Some known facts about the objects with a star are not proved: that the Delaunay triangles fill the
convex hull, that the sides of a Newton polygon give the valuations of the roots, and that
`BraidGroup n` is the group of the braids in space.

# Not Supported
%%%
tag := "mathlib-objects-missing"
%%%

There is no call for a root system of rank 3 or more, the multiplicities of weights, the
differentials of a spectral sequence, a closed surface, or a complex function shown by colors. No
theorem says that a drawn covering is an `IsCoveringMap`. For the Coxeter diagram of type D, start
from the Cartan matrix: `CoxeterMatrix.D` of this version of Mathlib has another diagram.
