/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.Meta

/-!
# The TikZ and Manim range

The checklist of the capabilities that a user of TikZ, pgfplots, tikz-cd, tkz-euclide and Manim
looks for: what PILean has, which package of the planned work gives each one, and what a theorem
can state about a picture that uses it. The page mirrors the tables of `docs/TIKZ-RANGE.md`.
-/

open Verso.Genre Manual
open PILeanManual

#doc (Manual) "The TikZ and Manim Range" =>
%%%
tag := "range"
%%%

This part is a checklist. It lists the capabilities that a user of TikZ, pgfplots, tikz-cd,
tkz-euclide or Manim looks for in a drawing library. For each capability, it tells you four
things:

* if PILean has the capability now
* which package of the planned work gives it
* which picture or animation will show it
* what a theorem can state about a picture that uses it.

PILean gives these capabilities as Lean functions and Lean values. PILean does not read the
syntax of TikZ, and it has no importer.

The file {sourceFile}`docs/TIKZ-RANGE.md` is the master copy of the checklist. The program
{sourceFile}`tools/range-page.py` writes the tables of this page from that file, and the tests of
the manual fail if the tables of the two files are different. That file also contains the
decisions of scope and the questions that are open. At the end of the work, a
column "done" is added to the two files.

# How to Read the Tables
%%%
tag := "range-read"
%%%

Each row is one capability. The tables have these columns:

* *Capability* tells what the user of the reference tool looks for.
* *Reference* gives the source, and the name of its section, library or example. The names were
  compared with the sources: the TikZ and PGF manual and the pgfplots manual (tikz.dev), the
  sources of the documentation of tikz-cd 1.0 and of tkz-euclide 5.15c, the reference pages of
  Manim Community, and Mathlib at the revision `fc4f59e5`. The words "name not confirmed" tell
  you that a name was not compared.
* *PILean today* is `present`, `partial` or `absent`, with the module or the declaration. The
  words "built in" name the package that built the capability. The words "before it" tell you
  what PILean had before that package. The column does not yet show all of the newest work: the
  guide and the API reference show what PILean has. The
  value `partial` has one of these meanings: a part of the capability is in the library, the
  capability is in only one kind of picture, or the capability is only on the canvas, which uses
  floating point.
* *This round* gives the package that supplies the capability. The word "kept" tells you that the
  capability is in the library now and that the package moves it to the new core. If no package
  supplies the capability, the cell contains "not supported this round" and the reason.
* *Planned example* gives the picture or the animation that will show the capability. An
  identifier that starts with `G-` is a picture of the gallery list. An identifier that starts
  with `R-` or `P-` is a scene of the reel list. An identifier that starts with `X-` is a
  Mathlib showpiece. The words "Charts page" refer to one page of the manual, "Charts". On that
  page, a chart shows each variant of an arrow tip, a line style, a pattern, a decoration, a
  shape, an arrow style or a rate. The package that supplies the variants makes the chart, and
  the style sheet of package S1 shows the page in each theme. The words "S1 style sheet" refer
  to the style-sheet page. After the words "built (C1)", the cell gives what package C1 built: a
  picture of the gallery, a function, a theorem or a test. The letters and the digit in the
  parentheses are the name of the package. The words "none needed" tell you that the capability
  is the Lean language itself, or that it has nothing of its own to show.
* *What a link can state* tells what a theorem that is linked to a picture can state about the
  part of the picture that uses the capability.

These are the packages of the work:

:::table +header
*
  * Package
  * Scope
*
  * C1
  * The picture core. It also contains the base node shapes (rectangle, rounded rectangle,
    circle, ellipse, coordinate) with their anchors, rounded corners, the miter limit, the dash
    phase, double lines, inverse clips, the drop shadow that is not blurred, the baseline of a
    picture, node shapes that the user declares, and three fixed layers.
*
  * C2
  * Text nodes: LeAnTeX labels with measured boxes, text of a given width with line breaks, and
    text along a path.
*
  * T1, S1
  * Trust, with the fifth standing. Themes and the style sheet.
*
  * R1 to R5
  * The move of plane figures, diagrams, graphs, plots and the kinds of diagrams to the core.
*
  * F1
  * Geometry constructions.
*
  * F2a
  * Plots: axes, ticks, legends and annotations. This includes axis lines through the origin,
    ticks at given positions with LaTeX labels, a legend in the plot, values at points, free
    drawing in data coordinates, a second axis and a number line.
*
  * F2b
  * Plots: kinds. This includes smooth curves, box plots, stacked areas, horizontal bars, comb
    plots, parametric and polar plots, fields, heat maps, contours, fill between two curves and
    phase coloring.
*
  * F3
  * Pictures of algebra and topology.
*
  * F4
  * Completions: tikz-cd, the force-directed layout, and node shapes and anchors in all graph
    drawings.
*
  * F5
  * The shape libraries of TikZ, matrices of nodes, chains, the options that make trees grow,
    and nodes with more than one part.
*
  * B1
  * Regions of two disks: the proof that a point is in the outline of the result of an operation
    only when the operation is true for the two disks. The package adds an order to the lawful
    field.
*
  * G1
  * The gallery.
*
  * A0 to A6, A8 to A13
  * Animation: the scene core, motions as clips, the web writer, the bake, video, morph,
    formulas, slides, trust, the reel, the migration and the guide.
*
  * A7a
  * Trackers, dependent elements, trails and numbers that change.
*
  * A7b
  * The camera and the zoomed inset.
*
  * A7c
  * Effects.
*
  * X0 to X5
  * Mathlib: the mechanism that draws from a term, the migration, the showpieces and the
    gallery.
:::

The last column is strict. It must not say more than the proof shows. It uses these words:

:::table +header
*
  * Word
  * Meaning
*
  * exact
  * The theorem can state the data exactly. The data are coordinates in the field of numbers of
    the picture (a picture is `Picture Rat`, or a picture over an exact field such as
    `QSqrt d`), lists of marks, and incidences.
*
  * decidable
  * The kernel decides the property on the exact data. Examples are a count, the cells that are
    marked, the strands that cross, and a point that is on a circle.
*
  * position only
  * This word applies to text. The theorem can state where the box of the text is attached, and
    facts that are true for all measures of the text. The theorem states nothing about the
    glyphs or about the size of the box, because no proof looks into the measure of the text.
*
  * choice only
  * The theorem can state which style, arrow tip, pattern or color role the picture uses, as
    data. The theorem states nothing about the appearance of that choice in the drawing.
*
  * enclosure
  * Certified rational balls give the point at each precision (`Exact.Enclosed`). The theorem can
    state the balls. It cannot state an exact value. A picture that uses such a point gets the
    fifth standing. It does not get the standing `linked`.
*
  * floating
  * The renderer finds the location. Examples are a direction or a root that the field does not
    contain, a position that the length of a curve gives, and an intersection that PILean does
    not calculate exactly. No theorem states the location. A picture that has such a part and
    an exact part gets the fifth standing.
*
  * tested only
  * The step comes after the exact data. Examples are the conversion to floating point, the
    layout of a floating-point kind, the rasterizer and the file writers. Tests compare the
    result with reference files and with other programs. No theorem is about this step.
*
  * illustration
  * No theorem can be about this part. A picture that has such a part and an exact part gets the
    fifth standing. A picture that has only such parts is an illustration.
*
  * none
  * PILean does not support the capability, so there is nothing to state.
:::

One cell can contain two of these words, each for a different part.

These rules apply to each row:

* No theorem is about the drawing. The drawing includes the point where the border of a node
  cuts a line, the outline of an arrow tip, of a decoration or of a pattern, the shapes of the
  glyphs, a sampled curve between its samples, and colors.
* The border of a node can cut the end of an arrow. This cut is a convention of drawing. No
  theorem states the point of the cut, and the cut does not make the part floating.
* A position can depend on the size of a label. A theorem states such a position only if it is
  true for each measure of the text.
* A construction can give a point that is not rational. The construction is stated for all
  fields. The author uses a field that contains the necessary root (`QSqrt d`, the fifth
  cyclotomic integers), or uses an approximate point in an enclosure. With a point in an
  enclosure, the picture gets the fifth standing.
* For the union, the intersection and the difference of paths, a link states the two paths and
  the operation. For two disks, the picture core calculates the outline of the result, and
  tests make sure that it is correct. A proof that a point is in the result only when the
  operation is true for the two disks is planned in the package B1. That package adds an order
  to the lawful field.
* An angle is an exact fraction of a turn. A rotation and a bend are exact fractions also. The
  question if an exact picture can also use degrees is open. The rows that
  this decision changes contain "angle unit: open question 1". Their content is correct for
  each decision.

A reference to a node or to a path is a string, for example `"P"`. The type of a path in the
picture core is `Path`. The floating-point path of the canvas has the name `PILean.Outline`. In the
column "PILean today", `Path` is that type of the canvas.

A figure has one of the standings `linked`, `linked-floating`, `partial`, `conditional` and
`illustration`. The standing `linked-floating` is for a picture that mixes exact parts and
floating-point parts and has a linked theorem. This page calls it "the fifth standing".

# Rows Marked Not Supported This Round
%%%
tag := "range-not-supported"
%%%

These capabilities are not supported:

1. All work in three dimensions. This includes the `3d` and `perspective` libraries of TikZ, the
   surfaces and the 3D axes of pgfplots, and the 3D scenes, objects and five 3D gallery examples
   of Manim.
2. The layout of a knot from an arbitrary code.
3. Hyperbolic tilings that are exact and can be the subject of a proof. PILean draws hyperbolic
   tilings as illustrations.
4. Contours that ball arithmetic certifies. Contours have exact signs at the points of the grid.
5. TikZ syntax, and an importer of TikZ.
6. Readers of other text formats: SVG path data, SVG files, and table files for plots.
7. Blend modes, fadings (opacity masks), blurred shadows and glows.
8. Bilinear shadings, color-wheel shadings and functional shadings as vector paints, and patch
   plots with interpolated shading.
9. Randomness: the "random steps" decoration and random points.
10. Pictograms: the forbidden signs, the magnifying glass, the starburst and the magnetic tape
    shapes, the footprints decoration, the protractor of tkz-euclide, and effects on each
    character of a text along a path.
11. Libraries that are not for mathematics: mind maps, calendars, paper folding,
    entity-relationship diagrams, circuits and logic gates, and the phylogenetic layout.
12. In pgfplots: ternary diagrams, Smith charts, tieline plots, date axes, units, axis
    discontinuities, ColorBrewer palettes and clickable plots.
13. Feynman-style graphs as a kind of picture.
14. Outputs: PostScript, EPS and DVI, and a compressed video that all players can play. The plan
    has a later package (A14) for that video.
15. In Manim: easings that use sine, exponential, elastic or circular functions, text in system
    fonts, the `Code` object, `AnimatedBoundary`, the flash with a stroke that becomes thin,
    sound, and live interaction.
16. In TikZ: relative coordinates with a rotation along the path, references to the nodes of
    other pictures, and the ampersand syntax and other syntax helpers of tikz-cd.
17. Mathlib bindings for `DFA`, simplicial complexes and `CartanMatrix`. The work supplies the
    core kinds. The bindings can come in a later round.
18. Warps. A warp moves each point of a grid or of a shape through a function. This includes the
    nonlinear transformations of TikZ in a still picture, and `Homotopy`,
    `ApplyPointwiseFunction`, `ApplyComplexFunction` and the warp of the grid in `OpeningManim`
    in an animation. PILean supports `ApplyMatrix`, which is a linear map.

Two rows contain "not supported this round" and are not in this list: `TransformAnimations` and
`PhaseFlow` of Manim (see open question 5).
