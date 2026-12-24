# Gallery

Each picture here is a Lean value. The pictures are in order of field:

* [Analysis and data](#analysis-and-data)
* [Geometry](#geometry): constructions, computational geometry, the hyperbolic plane
* [Topology](#topology)
* [Algebra and categories](#algebra-and-categories)
* [Combinatorics and order](#combinatorics-and-order)
* [Number theory](#number-theory)
* [Matrices, proofs and machines](#matrices-proofs-and-machines)
* [Graphs](#graphs)
* [Several figures in one picture](#several-figures-in-one-picture)
* [Animations](#animations)
* [Features of the drawing language](#features-of-the-drawing-language), [raster](#raster-pictures),
  [PDF](#pdf)
* [Pictures with a theorem](#pictures-with-a-theorem)
* [A case study: two disks](#a-case-study-two-disks)

Each table gives the name of the file in `code`, and each section the Lean file that has the source.
Most pictures are here as SVG files, light and dark (`-dark`), and as a PNG file. `lake test` makes each file again and
compares it byte for byte. `lake exe pilean-gallery` and the update options of `lake exe pilean-test`
write the files.

Every text is LaTeX set by LeAnTeX and drawn as the outlines of the glyphs of New Computer Modern,
in SVG, PNG and PDF alike, so the files look the same everywhere and need no font. The built-in
single-stroke lettering ([specimen](lettering-specimen.png)) is selectable:
`lake exe pilean-gallery --lettering DIR` writes the plots, plane figures and graphs with it.

## Analysis and data

Plots are in [`PILeanTest/Examples.lean`](../PILeanTest/Examples.lean), the two with formulas in
their labels in [`PILeanTest/TeXExamples.lean`](../PILeanTest/TeXExamples.lean), and the pictures of
complex analysis in [`PILeanTest/ComplexDiagrams.lean`](../PILeanTest/ComplexDiagrams.lean).

| Picture | Light | Dark |
|---|---|---|
| **Functions** — `sin x`, `cos x`, `sin x / x`, sampled adaptively in floating point; this picture has no theorem (`function-plot`) | ![](function-plot.svg) | ![](function-plot-dark.svg) |
| **Poles and jumps** — `tan x`, `1 / x`, `⌊x⌋ / 2`: broken at poles and jumps, no line across them (`poles`) | ![](poles.svg) | ![](poles-dark.svg) |
| **Band and area** — fill between two curves with its middle line, an area, a reference line (`band-area-plot`) | ![](band-area-plot.svg) | ![](band-area-plot-dark.svg) |
| **Logarithmic axis** — `n³`, `2ⁿ`, `n!` (`log-axis`) | ![](log-axis.svg) | ![](log-axis-dark.svg) |
| **Normal densities** (`leantex-densities`) | ![](leantex-densities.svg) | ![](leantex-densities-dark.svg) |
| **The Basel problem** (`leantex-basel`) | ![](leantex-basel.svg) | ![](leantex-basel-dark.svg) |
| **Equal axes** — a unit circle and its inscribed regular hexagon, one scale on both axes, a horizontal band `\|y\| ≤ 1/2` and a vertical band `x ≥ 1/2` (`equal-axes`) | ![](equal-axes.svg) | ![](equal-axes-dark.svg) |
| **The area under a parabola** — one quadratic curve, a hatched rectangle clipped to the region, a brace (`picture-parabola`) | ![](picture-parabola.svg) | ![](picture-parabola-dark.svg) |
| **Line with markers and a labeled point** — Collatz stopping times (`collatz-data-plot`) | ![](collatz-data-plot.svg) | ![](collatz-data-plot-dark.svg) |
| **Scatter** — two clusters (`scatter-plot`) | ![](scatter-plot.svg) | ![](scatter-plot-dark.svg) |
| **Error bars** and a fitted line (`error-bars`) | ![](error-bars.svg) | ![](error-bars-dark.svg) |
| **Histogram** — 2000 values (`histogram`) | ![](histogram.svg) | ![](histogram-dark.svg) |
| **Grouped bars** (`grouped-bars`) | ![](grouped-bars.svg) | ![](grouped-bars-dark.svg) |
| **Stacked bars**, with a negative part (`stacked-bars`) | ![](stacked-bars.svg) | ![](stacked-bars-dark.svg) |
| **Small multiples** — four panels sharing both axes (`small-multiples`) | ![](small-multiples.svg) | ![](small-multiples-dark.svg) |
| **Awkward data** — no data, a constant, huge values, NaN and ∞ (`awkward-data`) | ![](awkward-data.svg) | ![](awkward-data-dark.svg) |
| **Zeros and poles** — of `f(z) = (z² + 1)(z − 1/2)² / ((z² − 2z + 2)(z + 3/2))`, the multiplicity `2` written beside `1/2`; the multiplicities are checked by the kernel in Gaussian rational arithmetic (`diagram-zeros-poles`, `PILeanTest/ComplexDiagrams.lean`) | ![](diagram-zeros-poles.svg) | ![](diagram-zeros-poles-dark.svg) |
| **Domain coloring** — the same `f`, painted in floating point; an illustration (`@[figure illustration]`) with no theorem, PNG only (`domain-colouring`) | ![](domain-colouring.png) | |

## Geometry

**Constructions.** Points are exact, in ℚ or in a field with square roots. Most are pictures of
`PILean.Euclid` ([`PILeanTest/GeometrySamples.lean`](../PILeanTest/GeometrySamples.lean)); after each
one over an exact field, a theorem states the property that the picture shows and which parts are not
exact. The first two are in [`PILeanTest/PictureSamples.lean`](../PILeanTest/PictureSamples.lean),
and the last three are plane figures (`PILeanTest/Examples.lean`, `PILeanTest/PlaneExact.lean`).

| Picture | Light | Dark |
|---|---|---|
| **A triangle** — its circumcircle, an altitude and the right angle at its foot; every point rational (`picture-triangle`) | ![](picture-triangle.svg) | ![](picture-triangle-dark.svg) |
| **Four copies of a petal** — scopes turned by quarter turns, named styles, a layer behind (`picture-rosette`) | ![](picture-rosette.svg) | ![](picture-rosette-dark.svg) |
| **The nine-point circle** — the middles of the sides, the feet of the altitudes and the Euler points on one circle (`geometry-nine-point`) | ![](geometry-nine-point.svg) | ![](geometry-nine-point-dark.svg) |
| **Incircle and excircles** — the triangle with the sides 13, 14 and 15; the bisectors go through the four centers (`geometry-touching`) | ![](geometry-touching.svg) | ![](geometry-touching-dark.svg) |
| **A perpendicular bisector** — by compass and straightedge, with the marks of equal lengths and of a right angle; over ℚ(√3) (`geometry-compass`) | ![](geometry-compass.svg) | ![](geometry-compass-dark.svg) |
| **Four constructions with a compass** — perpendicular bisector, perpendicular, bisector of an angle, parallel (`geometry-traces`) | ![](geometry-traces.svg) | ![](geometry-traces-dark.svg) |
| **The golden section** — by compass and straightedge; over ℚ(√5) (`geometry-golden`) | ![](geometry-golden.svg) | ![](geometry-golden-dark.svg) |
| **Tangents and a polar** — the two tangents from a point, and the polar through the points of contact (`geometry-tangents`) | ![](geometry-tangents.svg) | ![](geometry-tangents-dark.svg) |
| **The radical center** — the three radical axes of three circles meet in one point (`geometry-radical`) | ![](geometry-radical.svg) | ![](geometry-radical-dark.svg) |
| **A chain in the arbelos** — touching circles between two half circles, by an inversion (`geometry-chain`) | ![](geometry-chain.svg) | ![](geometry-chain-dark.svg) |
| **A chain of Steiner** — six touching circles between two circles, by an inversion of a regular ring; over ℚ(√3) (`geometry-steiner`) | ![](geometry-steiner.svg) | ![](geometry-steiner-dark.svg) |
| **A parabola** — focus, directrix, and the tangent that bisects the angle; the curve is exact (`geometry-parabola`) | ![](geometry-parabola.svg) | ![](geometry-parabola-dark.svg) |
| **Three conics** — one focus and one directrix, with the eccentricities 1/2, 1 and 2; exact points, and the curve between them is an illustration (`geometry-eccentricities`) | ![](geometry-eccentricities.svg) | ![](geometry-eccentricities-dark.svg) |
| **Conic and locus** — the conic through five points, and the middles of the chords through a point; the curves are illustrations (`geometry-loci`) | ![](geometry-loci.svg) | ![](geometry-loci-dark.svg) |
| **Marks that the data satisfy** — parallel sides, equal angles, a filled angle and a dimension line (`geometry-marks`) | ![](geometry-marks.svg) | ![](geometry-marks-dark.svg) |
| **The theorem of Pythagoras** — by rearrangement of four triangles (`geometry-pythagoras`) | ![](geometry-pythagoras.svg) | ![](geometry-pythagoras-dark.svg) |
| **The inscribed angle** — the equal angles of two triangles with equal sides (`geometry-inscribed`) | ![](geometry-inscribed.svg) | ![](geometry-inscribed-dark.svg) |
| **The theorem of Desargues** — the three points where corresponding sides meet are on one line (`geometry-desargues`) | ![](geometry-desargues.svg) | ![](geometry-desargues-dark.svg) |
| **The Fano plane** — seven points, six lines and one circle; over ℚ(√3) (`geometry-fano`) | ![](geometry-fano.svg) | ![](geometry-fano-dark.svg) |
| **The circles of Ford** — the circles at neighbors of the Farey sequence touch (`geometry-ford`) | ![](geometry-ford.svg) | ![](geometry-ford-dark.svg) |
| **The reflection principle** — a walk reflected in a level after its first visit (`geometry-reflection`) | ![](geometry-reflection.svg) | ![](geometry-reflection-dark.svg) |
| **The table of two on a circle** — the chords from `k` to `2 k` touch a cardioid; the points are in floating point (`geometry-times-table`) | ![](geometry-times-table.svg) | ![](geometry-times-table-dark.svg) |
| **The elements** — a line and a ray clipped to the frame, a dashed circle, an arc with an arrowhead, a sector, a regular pentagon, a tinted triangle, a polyline, arrows, angle marks both ways, labels on four sides of a point (`plane-constructions`) | ![](plane-constructions.svg) | ![](plane-constructions-dark.svg) |
| **Exact points of ℤ[ζ₅]** — the unit steps `ζʲ` and a window disk; the steps in the window are decided exactly in ℚ(√5), and `zetaSteps_spec` says where each point is drawn (`plane-exact`) | ![](plane-exact.svg) | ![](plane-exact-dark.svg) |
| **A graph among other geometry** — vertices at given exact points, a window disk over some of them, each vertex clear of the disk's boundary (`plane-graph`) | ![](plane-graph.svg) | ![](plane-graph-dark.svg) |

**Computational geometry**, with certificates (`PILean.CompGeom`).

| Picture | Light | Dark |
|---|---|---|
| **A convex hull** — of thirteen rational points, with a certificate (`geometry-hull`) | ![](geometry-hull.svg) | ![](geometry-hull-dark.svg) |
| **A Minkowski sum** — of a triangle and a square, with a certificate (`geometry-minkowski`) | ![](geometry-minkowski.svg) | ![](geometry-minkowski-dark.svg) |
| **A Voronoi diagram and its Delaunay triangulation** — of nine rational points, each with a certificate (`geometry-delaunay`) | ![](geometry-delaunay.svg) | ![](geometry-delaunay-dark.svg) |
| **Empty circles** — the circle of each Delaunay triangle has no point inside (`geometry-empty-circles`) | ![](geometry-empty-circles.svg) | ![](geometry-empty-circles-dark.svg) |
| **A Newton polygon** — of a polynomial in one variable at the prime 2 (`geometry-newton`) | ![](geometry-newton.svg) | ![](geometry-newton-dark.svg) |
| **A Newton polytope** — of a polynomial in two variables (`geometry-newton-two`) | ![](geometry-newton-two.svg) | ![](geometry-newton-two-dark.svg) |

**The hyperbolic plane** (`PILean.Hyperbolic`).

| Picture | Light | Dark |
|---|---|---|
| **The upper half-plane** — a segment, a bisector, a circle, a geodesic and an ideal triangle (`geometry-half-plane`) | ![](geometry-half-plane.svg) | ![](geometry-half-plane-dark.svg) |
| **The hyperbolic disk** — an ideal hexagon, two circles about a point and two geodesics; over ℚ(√3) (`geometry-disk`) | ![](geometry-disk.svg) | ![](geometry-disk-dark.svg) |
| **The modular domain** — and its translates by words of at most four letters; every vertex in ℚ(√3) (`geometry-modular`) | ![](geometry-modular.svg) | ![](geometry-modular-dark.svg) |
| **The modular tiling in the disk** — words of at most five letters (`geometry-modular-disk`) | ![](geometry-modular-disk.svg) | ![](geometry-modular-disk-dark.svg) |
| **The Farey tessellation** — all geodesics between neighbors from 0 to 1 with denominators up to 5 (`geometry-farey`) | ![](geometry-farey.svg) | ![](geometry-farey-dark.svg) |

## Topology

The pictures of `PILean.Topology`
([`PILeanTest/TopologyPictures.lean`](../PILeanTest/TopologyPictures.lean)), each with a theorem that
writes it out and states what its data is, or marked as an illustration.

| Picture | Light | Dark |
|---|---|---|
| **The trefoil and the figure-eight knot** — two diagrams of the table; the strand below is cut at each crossing (`picture-topology-knots`) | ![](picture-topology-knots.svg) | ![](picture-topology-knots-dark.svg) |
| **The table of knots and links** — the 14 prime knots with at most seven crossings and 18 links, in layouts of PILean's own; an illustration (`picture-topology-knot-table`) | ![](picture-topology-knot-table.svg) | ![](picture-topology-knot-table-dark.svg) |
| **Torus knots** — the types (2, 5), (3, 4), (3, 5) and the link (3, 3), all crossings positive (`picture-topology-torus-knots`) | ![](picture-topology-torus-knots.svg) | ![](picture-topology-torus-knots-dark.svg) |
| **The Reidemeister moves** — each a pair of diagrams with the same ends (`picture-topology-moves`) | ![](picture-topology-moves.svg) | ![](picture-topology-moves-dark.svg) |
| **A braid and its closure** — the word `(σ₁ σ₂⁻¹)²`, whose closure has the Jones polynomial of the figure-eight knot (`picture-topology-braid`) | ![](picture-topology-braid.svg) | ![](picture-topology-braid-dark.svg) |
| **Polygons with identified edges** — the torus, the Klein bottle, the projective plane and the surface of genus 2 (`picture-topology-polygons`) | ![](picture-topology-polygons.svg) | ![](picture-topology-polygons-dark.svg) |
| **Closed surfaces** — the sphere, the torus with a meridian and a longitude, genus 2, and a handle with a crosscap (`picture-topology-surfaces`) | ![](picture-topology-surfaces.svg) | ![](picture-topology-surfaces-dark.svg) |
| **The Frobenius relation** — three cobordisms from two circles to two circles, of the genus 0 (`picture-topology-cobordisms`) | ![](picture-topology-cobordisms.svg) | ![](picture-topology-cobordisms-dark.svg) |
| **Two coverings of a wedge of two circles** — one with six sheets that is regular, one with three sheets that is not (`picture-topology-coverings`) | ![](picture-topology-coverings.svg) | ![](picture-topology-coverings-dark.svg) |
| **Coverings of the circle and an evenly covered disk** — an illustration (`picture-topology-circle-covers`) | ![](picture-topology-circle-covers.svg) | ![](picture-topology-circle-covers-dark.svg) |
| **The star and the link of a vertex** — in a complex whose facets do not overlap (`picture-topology-star-link`) | ![](picture-topology-star-link.svg) | ![](picture-topology-star-link-dark.svg) |
| **A complex and its barycentric subdivision** — with the same Euler characteristic (`picture-topology-subdivision`) | ![](picture-topology-subdivision.svg) | ![](picture-topology-subdivision-dark.svg) |

## Algebra and categories

**Diagrams of categories.** The first is in `PILeanTest/PictureSamples.lean`, the next two are panels
([`PILeanTest/PanelCommDiagrams.lean`](../PILeanTest/PanelCommDiagrams.lean)), and the others are
drawn from plain data by `PILean.Diagram`
([`PILeanTest/AlgebraDiagrams.lean`](../PILeanTest/AlgebraDiagrams.lean)), each with a specification
that writes out its arrows, labels or cells. The package `pilean-mathlib` states these against
Mathlib's categories and groups ([`with-mathlib/README.md`](../with-mathlib/README.md)).

| Picture | Light | Dark |
|---|---|---|
| **A pullback square** — objects on a grid, arrows cut at the borders of the objects, labels on the left of their arrows, the corner mark (`picture-pullback`) | ![](picture-pullback.svg) | ![](picture-pullback-dark.svg) |
| **The snake lemma** — a grid that sizes itself, with a true gap where one arrow goes over another (`panel-commutative-snake`) | ![](panel-commutative-snake.svg) | ![](panel-commutative-snake-dark.svg) |
| **The arrow styles of commutative diagrams** (`panel-commutative-arrows`) | ![](panel-commutative-arrows.svg) | ![](panel-commutative-arrows-dark.svg) |
| **A commutative square** — the square of reductions (`diagram-square`) | ![](diagram-square.svg) | ![](diagram-square-dark.svg) |
| **A short exact sequence** (`diagram-exact`) | ![](diagram-exact.svg) | ![](diagram-exact-dark.svg) |
| **A commutative cube** — the cube of reductions (`diagram-reduction-cube`) | ![](diagram-reduction-cube.svg) | ![](diagram-reduction-cube-dark.svg) |
| **A 2-cell** — two functors and a natural transformation (`diagram-two-cell`) | ![](diagram-two-cell.svg) | ![](diagram-two-cell-dark.svg) |

**Groups and quivers** (`PILeanTest/AlgebraDiagrams.lean`; the lattice is a graph with formulas as
labels, `PILeanTest/TeXExamples.lean`).

| Picture | Light | Dark |
|---|---|---|
| **Cayley table** — of `S₃`, a color for each element (`diagram-cayley-table`) | ![](diagram-cayley-table.svg) | ![](diagram-cayley-table-dark.svg) |
| **Cayley graph** — of `S₃` for the generators `(1 2)` and `(1 2 3)`, a color for each generator (`diagram-cayley-graph`) | ![](diagram-cayley-graph.svg) | ![](diagram-cayley-graph-dark.svg) |
| **Quiver** — with its dimension vector (`diagram-quiver`) | ![](diagram-quiver.svg) | ![](diagram-quiver-dark.svg) |
| **Subgroups of ℤ/12ℤ** (`leantex-subgroups`) | ![](leantex-subgroups.svg) | ![](leantex-subgroups-dark.svg) |

**Roots, strings, lattices of subgroups and spectral sequences.** The pictures of `PILean.Algebra`
([`PILeanTest/AlgebraPictures.lean`](../PILeanTest/AlgebraPictures.lean)), each with a theorem that
writes it out and states what its data is, or marked as an illustration.

| Picture | Light | Dark |
|---|---|---|
| **Dynkin diagrams of the finite types** — A₅, B₅, C₅, D₆, E₆, E₇, E₈, F₄ and G₂, with the numbers of the simple roots (`picture-algebra-finite-types`) | ![](picture-algebra-finite-types.svg) | ![](picture-algebra-finite-types-dark.svg) |
| **Affine Dynkin diagrams** — with the marks of the null root and the affine vertex in color (`picture-algebra-affine-types`) | ![](picture-algebra-affine-types.svg) | ![](picture-algebra-affine-types-dark.svg) |
| **Diagrams of other matrices** — a twisted type, a bond with two numbers, a triangle, E₁₀, crossed and filled vertices (`picture-algebra-other-diagrams`) | ![](picture-algebra-other-diagrams.svg) | ![](picture-algebra-other-diagrams-dark.svg) |
| **Coxeter diagrams** — I₂(5), H₃, H₄, D₅ and a triangle group, each with the numbers of its lines (`picture-algebra-coxeter`) | ![](picture-algebra-coxeter.svg) | ![](picture-algebra-coxeter-dark.svg) |
| **Root systems of rank 2** — A₂, B₂ and G₂ with the dominant chamber and the lines of the reflections (`picture-algebra-root-systems`) | ![](picture-algebra-root-systems.svg) | ![](picture-algebra-root-systems-dark.svg) |
| **Three more root systems** — A₁ × A₁ with its fundamental weights, C₂ and BC₂ (`picture-algebra-more-root-systems`) | ![](picture-algebra-more-root-systems.svg) | ![](picture-algebra-more-root-systems-dark.svg) |
| **Weight diagrams** — two of A₂ and one of G₂, with rings or numbers for the multiplicities (`picture-algebra-weights`) | ![](picture-algebra-weights.svg) | ![](picture-algebra-weights-dark.svg) |
| **The laws of a monoid** — as equations of string diagrams (`picture-algebra-monoid-laws`) | ![](picture-algebra-monoid-laws.svg) | ![](picture-algebra-monoid-laws-dark.svg) |
| **Duals, a trace and the Yang–Baxter equation** — string diagrams with arrows and with colored wires (`picture-algebra-duals-braids`) | ![](picture-algebra-duals-braids.svg) | ![](picture-algebra-duals-braids-dark.svg) |
| **The Galois correspondence of X⁴ − 2** — the subgroups of the dihedral group of order 8, and the fields upside down below them (`picture-algebra-galois`) | ![](picture-algebra-galois.svg) | ![](picture-algebra-galois-dark.svg) |
| **Lattices of subgroups** — of Q₈, C₁₂ and A₄, with the indices, the normal subgroups and the classes (`picture-algebra-subgroups`) | ![](picture-algebra-subgroups.svg) | ![](picture-algebra-subgroups-dark.svg) |
| **The subgroups of S₄ up to conjugation** — eleven classes; an illustration (`picture-algebra-symmetric-group`) | ![](picture-algebra-symmetric-group.svg) | ![](picture-algebra-symmetric-group-dark.svg) |
| **A circle bundle** — the two pages of the spectral sequence of the 5-sphere over the complex projective plane (`picture-algebra-circle-bundle`) | ![](picture-algebra-circle-bundle.svg) | ![](picture-algebra-circle-bundle-dark.svg) |
| **The path fibration over K(ℤ, 3)** — two pages, with generators and with groups (`picture-algebra-path-fibration`) | ![](picture-algebra-path-fibration.svg) | ![](picture-algebra-path-fibration-dark.svg) |
| **Two other gradings** — a page in the grading of Adams with products, and a homological spectral sequence with an extension (`picture-algebra-gradings`) | ![](picture-algebra-gradings.svg) | ![](picture-algebra-gradings-dark.svg) |

## Combinatorics and order

Drawn from plain data by `PILean.Diagram`
([`PILeanTest/Diagrams.lean`](../PILeanTest/Diagrams.lean)). Each has a specification linked by
`figure_links` that writes out what it draws, read back from its marks, and the theorem of its kind
that the drawn parts are exactly the parts of the data ([`docs/PROOFS.md`](../docs/PROOFS.md),
"Combinatorial diagrams").

| Picture | Light | Dark |
|---|---|---|
| **Petersen graph** — the Kneser graph K(5, 2) on a pentagon and a pentagram; the fifteen edges are the disjoint pairs (`diagram-petersen`) | ![](diagram-petersen.svg) | ![](diagram-petersen-dark.svg) |
| **Hasse diagram** — the subsets of {1, 2, 3}; the twelve covers, nothing else (`diagram-cube`) | ![](diagram-cube.svg) | ![](diagram-cube-dark.svg) |
| **Young diagram** — of (5, 3, 3, 1), English notation: cell (i, j) iff j < λᵢ (`diagram-young`) | ![](diagram-young.svg) | ![](diagram-young-dark.svg) |
| **Semistandard tableau** — of shape (4, 3, 1), French notation (`diagram-tableau`) | ![](diagram-tableau.svg) | ![](diagram-tableau-dark.svg) |
| **Two-line notation** — of the permutation 42513 (`diagram-perm-two-line`) | ![](diagram-perm-two-line.svg) | ![](diagram-perm-two-line-dark.svg) |
| **Permutation matrix** — of 42513: the cells (i, σ i) (`diagram-perm-matrix`) | ![](diagram-perm-matrix.svg) | ![](diagram-perm-matrix-dark.svg) |
| **Cycle diagram** — of 42513: the arrows i → σ i, the fixed point a loop (`diagram-perm-cycles`) | ![](diagram-perm-cycles.svg) | ![](diagram-perm-cycles-dark.svg) |
| **Wiring diagram** — of 42513: the crossings are the six inversions (`diagram-perm-wiring`) | ![](diagram-perm-wiring.svg) | ![](diagram-perm-wiring-dark.svg) |
| **Rooted tree** — in the tidy layout of Reingold and Tilford (`diagram-tree`) | ![](diagram-tree.svg) | ![](diagram-tree-dark.svg) |
| **Binary search tree** — of 1, …, 9, a lone child to its side (`diagram-binary-tree`) | ![](diagram-binary-tree.svg) | ![](diagram-binary-tree-dark.svg) |
| **Venn diagram** — the multiples of 2, 3 and 5 up to 12: each number inside exactly the circles of its sets (`diagram-venn`) | ![](diagram-venn.svg) | ![](diagram-venn-dark.svg) |
| **Incidence drawing** — the points and lines of the Fano plane (`diagram-fano`) | ![](diagram-fano.svg) | ![](diagram-fano-dark.svg) |
| **Dyck path** — UUDUUDDDUD (`diagram-dyck`) | ![](diagram-dyck.svg) | ![](diagram-dyck-dark.svg) |
| **Ferrers board** — of (4, 3, 1) (`diagram-ferrers`) | ![](diagram-ferrers.svg) | ![](diagram-ferrers-dark.svg) |

## Number theory

Drawn from plain data by `PILean.Diagram`
([`PILeanTest/NumberDiagrams.lean`](../PILeanTest/NumberDiagrams.lean)); each has a specification that
writes out its values, marked numbers or lattice points ([`docs/PROOFS.md`](../docs/PROOFS.md), "Plots
of sequences, grids of numbers and lattices"). The step plot is in `PILeanTest/Examples.lean`. The
package `pilean-mathlib` draws the same kinds, with theorems in Mathlib's terms.

| Picture | Light | Dark |
|---|---|---|
| **Euler's totient** — φ(n) for 1 ≤ n ≤ 100, the points exactly (n, φ(n)) (`diagram-totient`) | ![](diagram-totient.svg) | ![](diagram-totient-dark.svg) |
| **A sieve** — 1, …, 100 in rows of ten, the 25 primes marked (`diagram-sieve`) | ![](diagram-sieve.svg) | ![](diagram-sieve-dark.svg) |
| **Gaussian primes** — a + bi with \|a\|, \|b\| ≤ 4, the 32 primes in color (`diagram-gaussian-primes`) | ![](diagram-gaussian-primes.svg) | ![](diagram-gaussian-primes-dark.svg) |
| **A skew lattice** — ℤ(3/2, 1/2) + ℤ(1/2, 3/2) with its fundamental parallelogram (`diagram-skew-lattice`) | ![](diagram-skew-lattice.svg) | ![](diagram-skew-lattice-dark.svg) |
| **Step and dashed function** — π(n) as a step line against `n / ln n` (`primes-step-plot`) | ![](primes-step-plot.svg) | ![](primes-step-plot-dark.svg) |

## Matrices, proofs and machines

The pictures of `PILean.Logic` ([`PILeanTest/LogicPictures.lean`](../PILeanTest/LogicPictures.lean)),
each with a theorem that writes it out and states what its data is. The first automaton is drawn by
hand (`PILeanTest/PictureSamples.lean`).

| Picture | Light | Dark |
|---|---|---|
| **An automaton** — two states placed border to border, bent edges, loops, an accepting state, a frame that fits around the states (`picture-automaton`) | ![](picture-automaton.svg) | ![](picture-automaton-dark.svg) |
| **A matrix, a bracket matrix with labels, arrows between entries, and a table** (`picture-logic-matrices`) | ![](picture-logic-matrices.svg) | ![](picture-logic-matrices-dark.svg) |
| **A block matrix** (`picture-logic-block-matrix`) | ![](picture-logic-block-matrix.svg) | ![](picture-logic-block-matrix-dark.svg) |
| **Row operations** (`picture-logic-elimination`) | ![](picture-logic-elimination.svg) | ![](picture-logic-elimination-dark.svg) |
| **Natural deduction** (`picture-logic-natural-deduction`) | ![](picture-logic-natural-deduction.svg) | ![](picture-logic-natural-deduction-dark.svg) |
| **Derivations of sequents, with a part left out** (`picture-logic-sequents`) | ![](picture-logic-sequents.svg) | ![](picture-logic-sequents-dark.svg) |
| **Syntax trees, one with the empty word** (`picture-logic-syntax-trees`) | ![](picture-logic-syntax-trees.svg) | ![](picture-logic-syntax-trees-dark.svg) |
| **Two deterministic automata, with the path of a word** (`picture-logic-machines`) | ![](picture-logic-machines.svg) | ![](picture-logic-machines-dark.svg) |
| **An automaton with silent transitions, with the path of a word** (`picture-logic-silent-moves`) | ![](picture-logic-silent-moves.svg) | ![](picture-logic-silent-moves-dark.svg) |
| **Sorting networks, one with a comparator that puts the greater value up** (`picture-logic-sorting`) | ![](picture-logic-sorting.svg) | ![](picture-logic-sorting-dark.svg) |
| **The divisors of 60** (`picture-logic-divisors`) | ![](picture-logic-divisors.svg) | ![](picture-logic-divisors-dark.svg) |
| **A Venn diagram of three sets** (`picture-logic-venn-three`) | ![](picture-logic-venn-three.svg) | ![](picture-logic-venn-three-dark.svg) |
| **A law of De Morgan** (`picture-logic-venn-two`) | ![](picture-logic-venn-two.svg) | ![](picture-logic-venn-two-dark.svg) |

## Graphs

Graphs are Lean values (`PILeanTest/Examples.lean`, `GraphFigures`), laid out by
`PILean.Graph` and drawn on the vector canvas, so the SVG and the PNG (through the rasterizer,
text as shapes) show the same picture. Each is written light and dark (`-dark`).

| Graph | SVG | PNG |
|---|---|---|
| **Modules of a small compiler** — a layered layout with two clusters and a labeled edge (`compiler`) | ![compiler modules, SVG](graph-compiler.svg) | ![compiler modules, PNG](graph-compiler.png) |
| **A module graph of 120 nodes** — layers, long edges as straight runs of dummy nodes (`modules`) | ![120 modules, SVG](graph-modules.svg) | ![120 modules, PNG](graph-modules.png) |
| **A ring of seven nodes** — the circular layout of an undirected graph (`ring`) | ![ring, SVG](graph-ring.svg) | ![ring, PNG](graph-ring.png) |
| **A tree** — the tree layout (`tree`) | ![tree, SVG](graph-tree.svg) | ![tree, PNG](graph-tree.png) |
| **The compiler, bundled** — the same graph with bundled orthogonal edges (`compiler-bundled`) | ![compiler bundled, SVG](graph-compiler-bundled.svg) | ![compiler bundled, PNG](graph-compiler-bundled.png) |
| **120 modules, bundled** — the module graph with bundled orthogonal edges (`modules-bundled`) | ![modules bundled, SVG](graph-modules-bundled.svg) | ![modules bundled, PNG](graph-modules-bundled.png) |
| **Given positions** — a hub and a ring of four at fixed points, with edges bent around the nodes they would cross (`fixed`) | ![fixed, SVG](graph-fixed.svg) | ![fixed, PNG](graph-fixed.png) |

`graph-build`, among the animations below, is the compiler graph appearing layer by layer.

## Several figures in one picture

Panels of different kinds in one `Picture K`, with exact places and links between them
([`PILeanTest/PanelSamples.lean`](../PILeanTest/PanelSamples.lean)), each with a theorem that is linked
to it.

| Picture | Light | Dark |
|---|---|---|
| **A diagram beside a plot** — a commutative square, a parabola, and an arrow from an object to a point of the curve (`panel-diagram-plot`) | ![](panel-diagram-plot.svg) | ![](panel-diagram-plot-dark.svg) |
| **A curve with its tangent** — free drawing in the coordinates of the data (`panel-tangent`) | ![](panel-tangent.svg) | ![](panel-tangent-dark.svg) |
| **A graph beside its degrees** — a bar for each node, with the heights proved to be the degrees (`panel-graph-degrees`) | ![](panel-graph-degrees.svg) | ![](panel-graph-degrees-dark.svg) |
| **Two scales, a legend and an inset** (`panel-two-scales`) | ![](panel-two-scales.svg) | ![](panel-two-scales-dark.svg) |
| **A regular heptagon beside its angles** — over the field of its vertices: the point where the diagonals meet is exact, and the axis counts in units of π (`panel-heptagon-turns`) | ![](panel-heptagon-turns.svg) | ![](panel-heptagon-turns-dark.svg) |

## Animations

**A scene.** The third example of the [README](../README.md), whose code is there: an animated SVG
that follows the theme of the reader's system.

| Scene | Web file |
|---|---|
| **The theorem of Pythagoras** — four triangles move in a square, by exact translations (`pythagoras`) | ![](pythagoras.svg) |

**Frames.** Each animation (`PILeanTest/Examples.lean`) is written four ways from one `Animation` value: an animated SVG (declarative SMIL
animation, no script), an animated PNG, a GIF, and a still poster frame, which the animated SVG
also shows instead of the motion when the viewer asks for reduced motion.

| Animation | SVG | APNG | GIF | Poster |
|---|---|---|---|---|
| **A traveling wave** — the path's points interpolated by the viewer between 30 keyframes (`wave`) | ![](wave.svg) | ![](wave.png) | ![](wave.gif) | ![](wave-poster.png) |
| **Growing bars**, played once (`growing-bars`) | ![](growing-bars.svg) | ![](growing-bars.png) | ![](growing-bars.gif) | ![](growing-bars-poster.png) |
| **A graph building up**, layer by layer: every element in every frame, only opacities change, so the SVG interpolates (`graph-build`) | ![](graph-build.svg) | ![](graph-build.png) | ![](graph-build.gif) | ![](graph-build-poster.png) |

**Motions.** Motions of plane figures through key frames (`PILeanTest/Motion.lean`) and a picture of two
motions as panels on one clock (`PILeanTest/MotionPanels.lean`): the animated SVG, and the contact
sheet the build writes for print (every key's still with its caption).

| Motion | Animated SVG | Contact sheet |
|---|---|---|
| **A quarter turn** (`motion-turn`) | ![](motion-turn.svg) | ![](motion-turn-keys.svg) |
| **Turns about two centers** (`motion-two-centres`) | ![](motion-two-centres.svg) | ![](motion-two-centres-keys.svg) |
| **A fifth of a turn** (`motion-fifth`) | ![](motion-fifth.svg) | ![](motion-fifth-keys.svg) |
| **Two frames on one clock**, two panels (`motion-panels`) | ![](motion-panels.svg) | ![](motion-panels-keys.svg) |
| **Rings that announce each turn** — a triangle turned a quarter about `A`, then about `B`, then slid down, a ring marking the center of each turn before it (`motion-announce`) | ![](motion-announce.svg) | ![](motion-announce-keys.svg) |
| **The same, as a panel** — `motion-announce` beside a point turned alike, on one clock (`motion-panels-announce`) | ![](motion-panels-announce.svg) | ![](motion-panels-announce-keys.svg) |

## Features of the drawing language

Charts of what the general picture type `Picture K` can draw
([`PILeanTest/PictureRender.lean`](../PILeanTest/PictureRender.lean)), one subject in each cell; the
rows of [`docs/TIKZ-RANGE.md`](../docs/TIKZ-RANGE.md) point to them. A fill that is not solid is an
opaque mixture with the color of the page, so the SVG, the PDF and the PNG file of a picture show the
same colors. Where a picture has an opacity or a shadow (`picture-range-paths`,
`picture-range-fills`), the PNG file mixes the colors in linear light and differs there from the two
other files.

| Picture | Light | Dark |
|---|---|---|
| **Arrow tips** — each kind of tip, several tips at one end, a tip on a curve, a double line, a hollow, a half and a reversed tip (`picture-range-tips`) | ![](picture-range-tips.svg) | ![](picture-range-tips-dark.svg) |
| **Decorations** — zigzags, saw, snake, coil, bumps, bent, brace, ticks, border, waves, crosses, triangles, shapes, marks at fractions of a path, on straight and on curved paths (`picture-range-decorations`) | ![](picture-range-decorations.svg) | ![](picture-range-decorations-dark.svg) |
| **Path operations, actions, coordinates and transformations** — one in each cell, in the rows and cells that `docs/TIKZ-RANGE.md` names (`picture-range-paths`) | ![](picture-range-paths.svg) | ![](picture-range-paths-dark.svg) |
| **Nodes, anchors, placement and styles** — one subject in each cell (`picture-range-nodes`) | ![](picture-range-nodes.svg) | ![](picture-range-nodes-dark.svg) |
| **Fills, node shapes and Boolean operations** — patterns, shadings, flat fills, the node shapes, the union, the difference and the symmetric difference of a disk and a rectangle, a shadow (`picture-range-fills`) | ![](picture-range-fills.svg) | ![](picture-range-fills-dark.svg) |

## Raster pictures

Drawn directly with `PILean.Raster.Draw` (`PILeanTest/Examples.lean`, `rasters`), written as PNG.

| Picture | PNG |
|---|---|
| **Cards with drop shadows** — `Outline.roundedRect` filled over `Draw.dropShadow` (a Gaussian blur of its coverage), one card with a diagonal gradient, mixed in sRGB (`shadow-cards`) | ![](shadow-cards.png) |

## PDF

Five pictures are also kept as one-page vector PDFs, which `lake test` compares byte for byte and
checks with `Pdf.check` (`PILeanTest/Pdf.lean`): [`function-plot.pdf`](function-plot.pdf),
[`plane-constructions.pdf`](plane-constructions.pdf), [`diagram-young.pdf`](diagram-young.pdf),
[`graph-tree.pdf`](graph-tree.pdf) and [`pdf-sampler.pdf`](pdf-sampler.pdf) (a sampler of the PDF
writer's features, with an even-odd star).

## Pictures with a theorem

One picture of each kind whose content is specified by a theorem about the Lean object it was
drawn from (see [`docs/PROOFS.md`](../docs/PROOFS.md): what is proved, what is tested, what is
trusted). The definitions and theorems are in
[`PILeanTest/ProvedExamples.lean`](../PILeanTest/ProvedExamples.lean); each picture is tagged
`@[figure]`. Light style shown; the dark style has the suffix `-dark`.

| Picture | Theorem |
|---|---|
| ![function plot](proved-function.svg) **Function plot** (`provedFunction`) | `provedFunction_spec`: the figure's series are the cubic's and the parabola's and no other; the points of each are the 25 exact samples `(x, f x)` (of the cubic `x³ − x`, of the parabola `x² − 1`) on the grid `−3/2 + k/8`, `k = 0, …, 24`, converted one by one (`Exact.toFloat` is where floating point begins); the grid starts at `−3/2` and ends at `3/2`; every sample is `(x, f x)` with `x` on the grid. Nothing is proved about the curve between two samples. |
| ![data plot](proved-data.svg) **Data plot** (`provedData`) | `provedData_spec`: the figure's series are a line and markers and no other; the line's and the markers' points are the list `residues` of 25 integer pairs, converted point for point, in order; the integers are recovered from the exact points, so none is added, dropped or changed. |
| ![graph](graph-proved.svg) **Graph** (`provedGraph`) | `provedGraph_spec`: the nodes are the numbers 1 to 12, the edges are exactly the pairs `a < b` with `a ∣ b`, each once (an `example` beside the theorem counts 23), and the layout draws one route per edge, in order, with the edge's own index and ends (long edges pass through dummy nodes inside the layout and are still one route). |
| ![animation](proved-clock.svg) **Animation** (`provedClock`) | `provedClock_spec`: frame `i` of the animation (in the SVG, the APNG and the GIF) is the drawing `clockFrame` at the time `i / 10`, the conversion of the exact rational number `i/10` to a floating-point number. The number of frames (10) is computed in floating point and is not part of the theorem. |

A fifth picture has a theorem over the real numbers. It belongs to the optional package
[`pilean-mathlib`](../with-mathlib/README.md), which requires Mathlib, and its files are in
[`with-mathlib/examples/`](../with-mathlib/examples/):

| Picture | Theorem |
|---|---|
| ![sine](../with-mathlib/examples/sine-proved.svg) **The sine** (`sineFigure`) | `sineFigure_spec`: the series' points are the 97 exact samples of the Taylor polynomial of the sine of degree 15 on the grid `−3 + k/16`, `k = 0, …, 96`, converted one by one; and the polyline through those exact samples is vertically within `δ = 1/2000` of the graph of the real sine over `[−3, 3]` (above every `x` of the interval, every point `(x, y)` of the polyline has `\|y − sin x\| ≤ 1/2000`). At this size, 640 × 400, one unit of the ordinate is 142.5 pixels, so `δ` is 0.071 pixel. The last step, from the exact numbers to the pixels, is floating point and tested, not proved. |

The PNG of each has the same name with `.png`; the animation's other files are
`proved-clock.png`, `proved-clock.gif` and `proved-clock-poster.png`.

## A case study: two disks

One subject drawn in several ways: two overlapping disks, their lens, and the chord between two exact
points. The plane figures are in `PILeanTest/Examples.lean` (`PlaneFigures`) and
`PILeanTest/TeXExamples.lean`, the lens in `PILeanTest/PictureSamples.lean`.

| Picture | Light | Dark |
|---|---|---|
| **The lens of two disks** — the intersection of two regions with its exact outline, and the point where the circles meet (`picture-lens`) | ![](picture-lens.svg) | ![](picture-lens-dark.svg) |
| **Two disks and a chord** — closed disks of radius `√(3 + φ)` about `±1`, the chord from `−E` to `E` (`E = ζ − ζ²`), `E` on the left circle and in its color, `−E` on the right one and in its, the circles' crossings `±(ζ − ζ⁴)` as rings, a mark for a turn of 72° clockwise; every point exact in ℤ[ζ₅], and `disks_spec` says which item is which and checks each recorded incidence by exact arithmetic in ℚ(√5) (`plane-disks`) | ![](plane-disks.svg) | ![](plane-disks-dark.svg) |
| **The reference figure** — two disks of radius `√(3 + φ)` about `±1` as outlines, their lens as a region with a strong outline, the chord from `−E` to `E` in three pieces of three role colors, every point exact in ℤ[ζ₅] (`plane-reference`) | ![](plane-reference.svg) | ![](plane-reference-dark.svg) |
| **The reference figure, narrow** — the same figure drawn at a narrow width of 360 pixels (`plane-reference-narrow`) | ![](plane-reference-narrow.svg) | ![](plane-reference-narrow-dark.svg) |
| **Two disks**, with `planeDisks_spec` (`leantex-plane`) | ![](leantex-plane.svg) | ![](leantex-plane-dark.svg) |
| **Two disks**, sans-serif (`leantex-plane-sans`) | ![](leantex-plane-sans.svg) | ![](leantex-plane-sans-dark.svg) |
