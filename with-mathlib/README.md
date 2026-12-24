# PILean's plots against the real numbers

`pilean-mathlib` is an optional package beside PILean. It holds what PILean's core cannot say,
because the core has no real numbers: a specification, over ℝ, of what it means for a plotted
curve to be near the graph of a function, and theorems that connect PILean's exact computations
to that specification: one general theorem, and certified plots of six functions with their bounds.
It also ties PILean's diagrams to Mathlib's objects ("Combinatorial objects" below).

PILean uses LeAnTeX to typeset text in figures. The optional `pilean-mathlib` package also
requires [Mathlib](https://github.com/leanprover-community/mathlib4). Its `lakefile.lean` pins
Mathlib to a commit and uses PILean from the parent folder.

## What is proved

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
gallery and test programs import only the
module that defines the figure, so they contain no Mathlib code.

`lake test` builds the library and then checks what the theorems do not cover: the files of
`examples/` byte for byte, that the floating-point points of the figure lie where the exact ones
do (`-3 + k/16`, within `10⁻⁶` of the platform's sine, midpoints of segments within `1/2000`),
that every point has a position on the page, the number of pixels per unit used above, and that
the lakefile and the manifest name the same Mathlib commit.

## Use

In a project's `lakefile.lean`:

```lean
require «pilean-mathlib» from git "https://github.com/eric-vergo/PILean" @ "<commit>" / "with-mathlib"
```

If the project also requires Mathlib itself, put that line first, at the tag of the same Lean version
(`v4.36.0`). Run `lake update`, and then `lake exe cache get`, which downloads Mathlib's compiled files.

Then `import PILeanMathlib` and apply `PILean.Exact.isVerticallyWithin_plot` to your exact
function, your real function, its two derivatives and the two bounds;
`PILeanMathlib/Examples/Sine.lean` is a complete example, and
`PILeanMathlib/ExactPlot.lean` ends with a smaller one (`x ↦ x²` on `[0, 1]`).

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

## Combinatorial objects

`PILeanMathlib/Combinatorics.lean` gives, for each kind of `PILean.Diagram` whose object Mathlib
has, a function from the Mathlib object to the kind's data and a theorem, stated with Mathlib's
definitions, that what the diagram draws is that object: a `SimpleGraph (Fin n)`'s drawn pairs are
its edges, a `Digraph`'s its arcs, an enumerated `PartialOrder`'s drawn edges its covers
(`CovBy`), a `YoungDiagram`'s drawn cells its cells, a `SemistandardYoungTableau`'s written entries
its entries, an `Equiv.Perm (Fin n)`'s cycle arrows `a → σ a` and wiring crossings its inversions,
a `DyckWord`'s rising steps its `U`s, and a `Finset`'s members are written inside its circle of a
Venn diagram ([`docs/PROOFS.md`](../docs/PROOFS.md), "Combinatorics against Mathlib").

The figures (`PILeanMathlib/Examples/CombinatoricsFigures.lean`, which imports nothing from
Mathlib) and their theorems (`PILeanMathlib/Examples/Combinatorics.lean`, linked by
`figure_links`):

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The divisors of 60 | the elements are `Nat.divisors 60`; an edge joins `a` to `b` iff `a ∣ b` and `b / a` is prime | ![](examples/divisors-60.svg) | ![](examples/divisors-60-dark.svg) |
| The subsets of `{0, 1, 2}` | an edge joins `a` to `b` iff `subset a ⋖ subset b` in `Finset (Fin 3)` | ![](examples/subsets.svg) | ![](examples/subsets-dark.svg) |
| The Petersen graph | the edges are those of a `SimpleGraph (Fin 10)`, disjointness of the 2-subsets of `Fin 5` | ![](examples/petersen.svg) | ![](examples/petersen-dark.svg) |
| The Young diagram of (5, 3, 3, 1) | the cells are those of `YoungDiagram.ofRowLens [5, 3, 3, 1]` | ![](examples/young.svg) | ![](examples/young-dark.svg) |
| The highest-weight tableau of (4, 3, 1) | the entries are those of `SemistandardYoungTableau.highestWeight` | ![](examples/highest-weight.svg) | ![](examples/highest-weight-dark.svg) |
| The cycles of `(0 3)(2 4)` | an arrow `a → b` iff `σ a = b` | ![](examples/cycles.svg) | ![](examples/cycles-dark.svg) |
| Its wiring diagram | the crossings are its six inversions, and its sign is `(-1)` to their number | ![](examples/wiring.svg) | ![](examples/wiring-dark.svg) |
| The Dyck word `UUDUUDDDUD` | the steps are the path of the `DyckWord`, rising exactly at its `U`s | ![](examples/dyck.svg) | ![](examples/dyck-dark.svg) |
| Multiples of 2, 3, 5 up to 12 | each number is inside the circle of each `Finset` iff it belongs to it | ![](examples/venn.svg) | ![](examples/venn-dark.svg) |

## Geometry

`PILeanMathlib/Triangle.lean`, `ConvexHull.lean`, `Voronoi.lean`, `NewtonPolygon.lean` and
`SimplicialComplex.lean` draw objects of Mathlib as pictures with exact coordinates. A figure
defines the object first and then the picture of it:

```lean
def corners : Finset (ℚ × ℚ) := {(0, 0), (4, 1), (2, 2), (1, 4)}

def picture : Picture ℚ where
  elems := [corners.drawHull, corners.drawSites]
```

A triangle is an `Affine.Triangle K (K × K)`, for `K = ℚ` or `K = QSqrt d` (`ℚ(√d)`), and its
centers and circles are proved to be those that Mathlib defines for the triangle in the Euclidean
plane. Mathlib has no Voronoi diagram, no Delaunay triangulation and no Newton polygon, so their
theorems say what the picture shows with Mathlib's distance, circumsphere, valuation and convex
hull. No theorem says that the triangles of a Delaunay triangulation fill the hull of the sites.
A picture shows the vertices, edges and triangles of a simplicial complex, so a complex with a
larger face is a problem of the picture.

The figures (`PILeanMathlib/Examples/TriangleFigures.lean`, `PointSetFigures.lean`,
`NewtonFigures.lean`, `SimplicialFigures.lean`) import Mathlib, because the objects in them are
Mathlib's. The gallery reads their compiled modules when it runs (`PILeanMathlibTest/Pictures.lean`).

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The centers of a triangle | the circles are `circumsphere`, `insphere` and `ninePointCircle` of the `Affine.Triangle`, and the dots its `circumcenter`, `centroid`, `orthocenter`, `incenter` and the center of the nine-point circle | ![](examples/triangle-centers.svg) | ![](examples/triangle-centers-dark.svg) |
| The excircles of an equilateral triangle | over `ℚ(√3)`, the circles are `insphere` and the three `exsphere {i}`, and the dots their centers | ![](examples/excircles.svg) | ![](examples/excircles-dark.svg) |
| The convex hull of 14 points | the region of the polygon is `convexHull ℝ` of the `Finset` | ![](examples/finset-hull.svg) | ![](examples/finset-hull-dark.svg) |
| A Minkowski sum | the region of the polygon on the right is the pointwise sum of the two convex hulls | ![](examples/finset-sum.svg) | ![](examples/finset-sum-dark.svg) |
| A Voronoi diagram | each cell is the set of the points of the box for which its site is a nearest one, and the cells cover the box | ![](examples/finset-voronoi.svg) | ![](examples/finset-voronoi-dark.svg) |
| The empty circles of a Delaunay triangulation | no site is inside the `circumsphere` of a triangle | ![](examples/finset-empty-circles.svg) | ![](examples/finset-empty-circles-dark.svg) |
| A Newton polygon at 2 | the chain is the lower border of the convex hull of the points on or above `(i, padicValRat 2 (P.coeff i))`, `i ∈ P.support` (a definition of this package) | ![](examples/newton-polygon.svg) | ![](examples/newton-polygon-dark.svg) |
| A Newton polytope | the region is `convexHull ℝ` of the exponents in the support of an `MvPolynomial (Fin 2) ℚ` | ![](examples/newton-polytope.svg) | ![](examples/newton-polytope-dark.svg) |
| The border of the octahedron | the vertices, edges and triangles are the faces of the `PreAbstractSimplicialComplex`, which has no larger face | ![](examples/octahedron.svg) | ![](examples/octahedron-dark.svg) |
| A ring of triangles with a tail | the faces drawn are those of a `Geometry.SimplicialComplex ℝ (ℝ × ℝ)`, whose space is the union of the facets | ![](examples/geometric-complex.svg) | ![](examples/geometric-complex-dark.svg) |

## Number theory and lattices

`PILeanMathlib/NumberTheory.lean` and `PILeanMathlib/Lattice.lean` tie the plots of sequences,
grids of numbers and lattices of the core to Mathlib. The figures compute with plain functions on
the natural numbers and the integers, and lemmas prove those equal to Mathlib's for every argument
(`totient'_eq`, `divisorCount_eq`, `isPrime'_iff`, `primeCount_eq`, `harmonic'_eq`,
`legendre'_eq`), so no theorem rests on a long computation by the kernel. A figure of a lattice of
independent periods draws exactly the points of `Submodule.span ℤ {ω₁, ω₂}` in its window, each
once (`PlaneLattice.mem_dots_iff`, `nodup_dots`). `lake test` changes the figures' data in a copy
of the two modules joined and requires each change to break the figure's theorem
(`PILeanMathlibTest/Mutations.lean`).

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| Euler's totient, `1 ≤ n ≤ 100` | the points are exactly `(n, Nat.totient n)` | ![](examples/totient.svg) | ![](examples/totient-dark.svg) |
| The number of divisors, `1 ≤ n ≤ 100` | the points are exactly `(n, σ 0 n)` | ![](examples/divisor-count.svg) | ![](examples/divisor-count-dark.svg) |
| The prime-counting function, `2 ≤ n ≤ 100` | the points are exactly `(n, Nat.primeCounting n)`; the curve passes through `(n, n / (harmonic n - 1))` | ![](examples/prime-count.svg) | ![](examples/prime-count-dark.svg) |
| The Ulam spiral of `1, …, 441` | the cells are `1, …, 441` on a spiral, each next to the one before, no two at one place; filled iff `Nat.Prime` | ![](examples/ulam.svg) | ![](examples/ulam-dark.svg) |
| Quadratic residues modulo `3, 5, 7, 11, 13` | a cell is marked iff `a` is a nonzero square in `ZMod p` and shows `legendreSym p a`; no other cells | ![](examples/residues.svg) | ![](examples/residues-dark.svg) |
| The Gaussian primes, `|a|, |b| ≤ 7` | the dots are exactly the `a + b i` of the window, in colour iff `Prime (⟨a, b⟩ : GaussianInt)` (both directions proved) | ![](examples/gaussian-primes.svg) | ![](examples/gaussian-primes-dark.svg) |
| The lattice `ℤ(1, 0) + ℤ(1/2, 7/8)` | the dots are exactly the points of `Submodule.span ℤ {ω₁, ω₂}` in `[-3, 3] × [-2, 2]`, each once; the parallelogram `0, ω₁, ω₁ + ω₂, ω₂` | ![](examples/lattice.svg) | ![](examples/lattice-dark.svg) |

## Algebra and categories

`PILeanMathlib/Category.lean` realises a commutative diagram of PILean in a category: an object
for each object and a morphism for each arrow, between the objects of its ends
(`CommDiagram.Realisation`). Its `Commutes` says that the two paths of every claim compose to the
same morphism, and its `StylesHold` that every mark of an arrow's style is true of its morphism:
`↣` and `↪` are `Mono`, `↠` is `Epi`, `≅` is `IsIso`, `=` is an identity. For three shapes the
condition is Mathlib's own: the square of `f`, `g`, `h`, `i` commutes exactly when
`CommSq f g h i` (`square_commutes_iff`), the triangle exactly when `f ≫ g = h`
(`triangle_commutes_iff`), and the drawing `0 → X₁ ↣ X₂ ↠ X₃ → 0` of a short complex has its
marks justified and the complex exact exactly when `S.ShortExact` (`shortExact_iff`).

`PILeanMathlib/Group.lean` gives the table of a group through an enumeration `e : Fin n ≃ G`
(`FinMagma.ofMul`): cell `(a, b)` holds `e a * e b`, the table is a group by the core's decidable
check, it is symmetric exactly when the group is commutative, its centre is `Subgroup.center G`,
and the arrows of a Cayley graph join `g` to `g * s`. `FinPoset.mem_coverPairs_of_equiv` draws any
finite partial order through an enumeration with its covers `⋖` as edges; a lattice of subgroups
is drawn that way.

| Figure | Theorem | Light | Dark |
|---|---|---|---|
| The Cayley table of `DihedralGroup 4` | cell `(a, b)` holds `a * b`; a group, not commutative; the elements whose row equals their column are `Subgroup.center`, `{1, r 2}` | ![](examples/dihedral-table.svg) | ![](examples/dihedral-table-dark.svg) |
| Its Cayley graph for `r` and `s` | every arrow joins `g` to `g * r 1` or `g * sr 0`; twelve arrows; every element has both | ![](examples/dihedral-cayley.svg) | ![](examples/dihedral-cayley-dark.svg) |
| Its subgroups | the drawn elements are all the subgroups of `DihedralGroup 4`, each once; edges are `⋖`; a dot is in colour iff its subgroup is `Normal` | ![](examples/dihedral-subgroups.svg) | ![](examples/dihedral-subgroups-dark.svg) |
| A square of reductions in `Type` | the square is a `CommSq` of `ZMod 12 → ZMod 6 → ZMod 2` and `ZMod 12 → ZMod 4 → ZMod 2` | ![](examples/comm-square.svg) | ![](examples/comm-square-dark.svg) |
| `0 → A ↣ B ↠ C → 0` | for every short complex of a preadditive category with a zero object, the marks hold and it is exact iff it is `ShortExact` | ![](examples/short-exact.svg) | ![](examples/short-exact-dark.svg) |

What these theorems do not cover is what no theorem of PILean covers: how the exact marks are
drawn (floating point, the frame, text, colours, the rasteriser).
