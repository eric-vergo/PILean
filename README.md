# PILean

PILean is a drawing and animation library for mathematics, written in Lean 4. You describe a picture
as a Lean value: points, curves, a commutative diagram, a knot, a graph, a plot, a proof tree, or an
animation of any of these. PILean writes it as SVG, PDF or PNG, and an animation also as a web file,
GIF, video or slides, in a light and a dark theme, with LaTeX labels.

Coordinates can be exact, so Lean can check what a picture says: that a point is on a circle, that a
hull is the hull of its points, or that a diagram has exactly the arrows of your data.

| | | |
|:-:|:-:|:-:|
| <picture><source media="(prefers-color-scheme: dark)" srcset="examples/band-area-plot-dark.svg"><img src="examples/band-area-plot.svg" width="260" alt="A mean curve inside a shaded band, above a shaded baseline"></picture> | <picture><source media="(prefers-color-scheme: dark)" srcset="examples/picture-topology-knots-dark.svg"><img src="examples/picture-topology-knots.svg" width="260" alt="The trefoil and the figure-eight knot"></picture> | <picture><source media="(prefers-color-scheme: dark)" srcset="examples/panel-commutative-snake-dark.svg"><img src="examples/panel-commutative-snake.svg" width="260" alt="The diagram of the snake lemma with its connecting map"></picture> |
| <picture><source media="(prefers-color-scheme: dark)" srcset="examples/geometry-nine-point-dark.svg"><img src="examples/geometry-nine-point.svg" width="260" alt="A triangle with its altitudes and its nine-point circle"></picture> | <picture><source media="(prefers-color-scheme: dark)" srcset="examples/geometry-modular-disk-dark.svg"><img src="examples/geometry-modular-disk.svg" width="260" alt="The modular tiling of the hyperbolic disk"></picture> | <img src="examples/pythagoras.svg" width="220" alt="An animation: four triangles move in a square and prove the theorem of Pythagoras"> |

**[Manual](https://eric-vergo.github.io/PILean/)** · **[Gallery](examples/README.md)** ·
**[Getting started](https://eric-vergo.github.io/PILean/Getting-Started/)**

PILean is prototype software: names and defaults can still change, so pin a commit.

## Install

`lake new pictures` makes a project in the new folder `pictures`. Add PILean to its lakefile at a
commit (`git ls-remote https://github.com/eric-vergo/PILean refs/heads/main` prints the newest):

```lean
-- lakefile.lean
require pilean from git "https://github.com/eric-vergo/PILean" @ "<commit>"
```

```toml
# lakefile.toml, at the end
[[require]]
name = "pilean"
git = "https://github.com/eric-vergo/PILean"
rev = "<commit>"
```

The project's `lean-toolchain` must be the one of this repository, now
`leanprover/lean4:v4.36.0`. A new project can have a newer one: change it, or the build can stop with
errors in files of PILean, such as `PILean/Euclid/Proofs.lean`. After these changes, run `lake update`.

In a project with Mathlib, put the `require` line of Mathlib first, at the tag of the same Lean
version (`v4.36.0`), then the line of PILean; after `lake update`, run `lake exe cache get`.

`import PILean` needs Lean's `Init` and `Std` and
[LeAnTeX](https://github.com/eric-vergo/LeAnTeX), which sets the labels; it does not need Mathlib or
a LaTeX installation.

## Three examples

Each example is a whole file. Open it in the editor, or run it in the project's folder with
`lake lean Triangle.lean`. `#eval` writes the picture into the current folder, in the editor usually
the project's folder. Open the picture in a web browser; the editor has no preview yet. In each
example, the mathematical objects come first, and then the picture that draws them.

**A picture.** Points are pairs of rational numbers, and constructions such as the circumcenter are
exact.

```lean
import PILean
open PILean PILean.Picture

/-- The vertices of the triangle. -/
def A : QPoint := (0, 0)
def B : QPoint := (6, 0)
def C : QPoint := (4, 5)

/-- The circumcenter of the triangle. -/
def O : QPoint := Geo.circumcenter A B C

/-- The foot of the altitude from `C`. -/
def F : QPoint := Geo.foot C A B

/-- The triangle with its circumcircle and an altitude. -/
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    [ circle O A |>.faint,
      polygon [A, B, C],
      segment C F |>.dashed,
      rightAngle C F B,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above,
      dot F |>.label "$F$" .below,
      dot O |>.label "$O$" .right |>.faint ]

def writeTriangle : IO Unit := do
  IO.FS.writeFile "triangle.svg" (← IO.ofExcept triangle.toSvg)

#eval writeTriangle
```

<picture><source media="(prefers-color-scheme: dark)" srcset="examples/picture-triangle-dark.svg"><img src="examples/picture-triangle.svg" width="260" alt="A triangle with its circumcircle, an altitude and the right angle at its foot"></picture>

**A plot.**

```lean
import PILean
open PILean PILean.Plot

def pi : Float := 3.141592653589793

/-- The function `sin x / x`, with its limit 1 at 0. -/
def sinc (x : Float) : Float := if x == 0 then 1 else x.sin / x

/-- The sine, the cosine and `sinc` on two periods. -/
def functions : Figure where
  title := "Trigonometric functions"
  panels := #[{
    x := { label := "x", domain := some (-2 * pi, 2 * pi) },
    y := { label := "y", domain := some (-1.25, 1.25) },
    series := #[
      .function "sin x" Float.sin (-2 * pi) (2 * pi),
      .function "cos x" Float.cos (-2 * pi) (2 * pi),
      .function "sin x / x" sinc (-2 * pi) (2 * pi)] }]

#eval IO.FS.writeFile "functions.svg" functions.toSvg
#eval IO.FS.writeFile "functions-dark.svg"
  { functions with style := Style.dark }.toSvg
```

<picture><source media="(prefers-color-scheme: dark)" srcset="examples/function-plot-dark.svg"><img src="examples/function-plot.svg" width="420" alt="The sine, the cosine and sin x / x on one panel"></picture>

**An animation.** A scene has a stage of named elements and a play of clips. The web file is one
animated SVG without scripts.

```lean
import PILean
open PILean PILean.Picture PILean.Scene

/-- Four copies of a right triangle in the corners of a square of side 7. -/
def p : List QPoint := [(0, 0), (4, 0), (0, 3)]
def q : List QPoint := [(4, 0), (7, 0), (7, 4)]
def r : List QPoint := [(7, 4), (7, 7), (3, 7)]
def s : List QPoint := [(0, 3), (3, 7), (0, 7)]

/-- Four copies of a right triangle in a square leave the area `c²`.
After three moves they leave `a² + b²`. -/
def pythagoras : Scene Rat where
  title := "The theorem of Pythagoras by rearrangement"
  frame := { center := (7 / 2, 7 / 2), height := 15 / 2, aspect := 1 }
  width := 360
  stage :=
    [ rect at(0, 0) at(7, 7),
      polygonOf p |>.tint |>.named "p",
      polygonOf q |>.tint |>.named "q",
      polygonOf r |>.tint,
      polygonOf s |>.tint |>.named "s",
      formula "c" "c^2" |>.pos at(7 / 2, 7 / 2) |>.textSize 24,
      formula "a" "a^2" |>.pos at(3 / 2, 11 / 2) |>.textSize 24,
      formula "b" "b^2" |>.pos at(5, 2) |>.textSize 24 ]
  play :=
    [ wait 1, fadeOut "c",
      slide "p" (3, 4), slide "s" (0, -3), slide "q" (-4, 0),
      together [fadeIn "a", fadeIn "b"], wait 2 ]
  loop := some (.crossfade 1)

def main : IO Unit := do
  let film ← IO.ofExcept pythagoras.web
  IO.FS.writeFile "pythagoras.svg" film.svg

#eval main
```

<img src="examples/pythagoras.svg" width="260" alt="The theorem of Pythagoras by rearrangement, animated">

`#eval` interprets the program. For longer films, make it an executable (`lean_exe`), which Lake
compiles.

## What can I draw?

| Field | Pictures | Manual |
|---|---|---|
| Any field | points, arrows, regions, nodes and labels placed by name; several figures in one picture | [Pictures](https://eric-vergo.github.io/PILean/Guide/Pictures/), [Several Figures](https://eric-vergo.github.io/PILean/Guide/Several-Figures-in-One-Picture/) |
| Analysis | function plots, bands, scatter, steps, bars, histograms, logarithmic axes; zeros and poles, domain coloring | [Plots](https://eric-vergo.github.io/PILean/Guide/Plots/), [Analysis and Number Theory](https://eric-vergo.github.io/PILean/Guide/Analysis-and-Number-Theory/) |
| Geometry | triangle centers, tangents, inversion, conics, compass constructions; hulls, Delaunay and Voronoi, Newton polygons; hyperbolic plane | [Constructions](https://eric-vergo.github.io/PILean/Guide/Constructions-of-Plane-Geometry/), [Computational Geometry](https://eric-vergo.github.io/PILean/Guide/Computational-Geometry/), [Hyperbolic Plane](https://eric-vergo.github.io/PILean/Guide/The-Hyperbolic-Plane/) |
| Topology | knots, links and braids, Reidemeister moves, surfaces, cobordisms, coverings, simplicial complexes | [Knots, Surfaces and Complexes](https://eric-vergo.github.io/PILean/Guide/Knots___-Surfaces-and-Complexes/) |
| Algebra and categories | commutative diagrams, string diagrams, Dynkin and Coxeter diagrams, root systems, subgroup lattices, Cayley tables and graphs, quivers, spectral sequences | [Algebra and Categories](https://eric-vergo.github.io/PILean/Guide/Algebra-and-Categories/), [Roots, Strings and Spectral Sequences](https://eric-vergo.github.io/PILean/Guide/Roots___-Strings-and-Spectral-Sequences/) |
| Combinatorics and graphs | layered, circular and tree layouts of graphs; Hasse and Young diagrams, tableaux, permutations, lattice paths | [Graphs and Layout](https://eric-vergo.github.io/PILean/Guide/Graphs-and-Layout/), [Combinatorics and Order](https://eric-vergo.github.io/PILean/Guide/Combinatorics-and-Order/) |
| Number theory | plots of sequences, sieves, spirals, lattices, Gaussian primes | [Analysis and Number Theory](https://eric-vergo.github.io/PILean/Guide/Analysis-and-Number-Theory/) |
| Logic and computer science | matrices and row operations, proof trees, syntax trees, automata, sorting networks, Venn diagrams | [Matrices, Proofs and Machines](https://eric-vergo.github.io/PILean/Guide/Matrices___-Proofs-and-Machines/) |
| Animation | moves, morphs, formulas that are written and matched, trails, a camera with insets | [Scenes](https://eric-vergo.github.io/PILean/Guide/Scenes/) |

**Not there yet:** contour lines and implicit curves, heat maps, vector and slope fields, box plots
and density curves; a preview in the editor; TikZ export; selectable text in PDF files (labels are
drawn as outlines). Three-dimensional pictures are not planned. The
[range checklist](docs/TIKZ-RANGE.md) compares PILean with TikZ, pgfplots, tikz-cd, tkz-euclide and
Manim, row by row.

## Objects of Mathlib

<picture><source media="(prefers-color-scheme: dark)" srcset="with-mathlib/examples/lie-e8-dark.svg"><img src="with-mathlib/examples/lie-e8.svg" width="300" alt="The Dynkin diagram of E₈"></picture>

The optional package [`with-mathlib/`](with-mathlib/README.md) draws objects of Mathlib in one call:
`(CartanMatrix.E 8).dynkin` is this diagram. It also draws graphs, orders, the subgroups of a finite group,
automata, matrices, triangles, fundamental domains and others, and each picture of its gallery has a theorem
in the terms of Mathlib.
[Drawing Mathlib Objects](https://eric-vergo.github.io/PILean/Guide/Drawing-Mathlib-Objects/) shows how.

## What a picture proves

A picture can have a theorem about the Lean value that it is drawn from, for example that the drawn
edges are exactly the edges of a graph. The last step, from exact numbers to pixels, is floating
point: it is tested, not proved. A build can write each file with a record of its declaration, and an
audit program can check the claims of someone else's build.
[What a Picture Proves](https://eric-vergo.github.io/PILean/Trust-and-Proofs/What-a-Picture-Proves/)
and [`docs/TRUST.md`](docs/TRUST.md) say exactly what is established and what is not. The optional
package [`verso/`](verso/README.md) puts pictures into Verso documents.

## Contributing and license

[`CONTRIBUTING.md`](CONTRIBUTING.md) has the layout of the repository, the build and the tests;
[`docs/`](docs/README.md) has the design notes. PILean is under the Apache License 2.0
([`LICENSE`](LICENSE)). [`THIRD-PARTY.md`](THIRD-PARTY.md) lists the published
methods that it uses and the packages that it requires. Every program built with PILean holds the
New Computer Modern fonts; `lake exe pilean-info --fonts` prints their notice.
