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

# Table 1: TikZ and PGF Core
%%%
tag := "range-table-1-tikz-and-pgf-core"
%%%

The references are the names of chapters, sections and libraries of the TikZ and PGF manual
(tikz.dev). The words "Path Specifications" refer to the chapter "Syntax for Path Specifications".
The words "Hierarchical Structures" refer to the chapter "Hierarchical Structures: Package,
Environments, Scopes, and Styles". The sections of the calc library are in the chapter "Specifying
Coordinates", in "Coordinate Calculations". The table has one part for each area of that manual.

## Path Construction
%%%
tag := "range-table-1-1-1-path-construction"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Move-to and line-to
  * Path Specifications, The Move-To and Line-To Operations
  * present: `PILean.Path` (floating), `Diagram.Shape.path` and `Plane.polyline` (exact points)
  * C1 (`Seg.line`)
  * C1 sample picture 1; G-05 Desargues; built (C1): `picture-range-paths` (row 1, cell 1)
  * exact: every end point
*
  * Horizontal-then-vertical and vertical-then-horizontal line-to
  * Path Specifications, Horizontal and Vertical Lines
  * present: built in C1
  * C1 (`Seg` hv and vh)
  * G-40 Sorting network; built (C1): `picture-range-paths` (row 1, cell 2)
  * exact: both ends and the corner
*
  * Cubic curve-to with one or two control points
  * Path Specifications, The Curve-To Operation
  * present: built in C1; before it, `Path.cubicTo` and `quadTo` (floating); `CommDiagram` samples
    its curves at exact parameters
  * C1 (`Seg.quad`, `Seg.cubic`), R5
  * C1 sample picture 2; G-31 Pullback square; built (C1): `picture-range-paths` (row 1, cell 3);
    `picture-range-paths` (row 1, cell 4)
  * exact: end points and control points, and the point of the curve at a rational parameter
    (arithmetic on the data); the drawn curve: tested only
*
  * Close a path
  * Path Specifications, The Line-To Operation: Straight Lines (the `cycle` target)
  * present: `PathCmd.close`
  * C1 (`Seg.close`)
  * G-01 Pythagoras; built (C1): `picture-range-paths` (row 1, cell 1)
  * exact
*
  * Rectangle
  * Path Specifications, The Rectangle Operation
  * present: `Path.rect`, `Plane.polygon`
  * C1
  * G-01 Pythagoras; built (C1): `picture-range-paths` (row 1, cell 5)
  * exact: the corners
*
  * Rounded corners on any path
  * Path Specifications, Rounding Corners
  * present: built in C1; before it, `Path.roundedRect` only
  * C1 (a style of a path)
  * G-41 Petri net; built (C1): `picture-range-paths` (row 1, cell 6)
  * exact: the corner points and the radius as data; the rounded outline: illustration
*
  * Circle and ellipse
  * Path Specifications, The Circle and Ellipse Operations
  * present: built in C1; before it, `Path.ellipse` (floating), `Plane.circle` and `Plane.disk`
    (exact center and radius); no ellipse in plane figures
  * C1 (`Seg.circle`, `Seg.ellipse`, `Seg.conic`), F1
  * G-04 Conics; G-03 Inscribed angle; built (C1): `picture-range-paths` (row 1, cell 7)
  * exact: the center and a point of the circle, or the center and the ends of the two axes
*
  * Circular arc by angles
  * Path Specifications, The Arc Operation
  * present: `Path.arc`, `Plane.arc`, `Plane.sector` (angles floating)
  * C1 (`Seg.arc`, `Seg.arcBy`)
  * G-03 Inscribed angle; built (C1): `picture-range-paths` (row 2, cell 1) by a turn;
    `picture-range-paths` (row 2, cell 2) toward a point
  * exact: center and end points when the end is given by a point; by a sweep: exact when the field
    holds the turn, else floating (angle unit: open question 1)
*
  * Elliptical arc
  * Path Specifications, The Arc Operation
  * present: built in C1
  * C1 (`Seg.conic`)
  * G-04 Conics; built (C1): `picture-range-paths` (row 2, cell 3)
  * exact: the conic and the two end points
*
  * Grid of lines
  * Path Specifications, The Grid Operation
  * present: built in C1; before it, plot grids, `CellPlot`, `Layout.grid`; no path operation
  * C1 (a helper that makes line elements)
  * R-03 VectorOnGrid; built (C1): `picture-range-paths` (row 1, cell 8)
  * exact: every line
*
  * Parabola through points
  * Path Specifications, The Parabola Operation
  * present: built in C1
  * C1 (`Seg.conic`; a parabola arc is one quadratic segment)
  * G-04 Conics; built (C1): `picture-range-paths` (row 1, cell 4)
  * exact: the control points
*
  * Sine and cosine quarter curves
  * Path Specifications, The Sine and Cosine Operation
  * absent
  * F2b (as a sampled or cubic curve)
  * R-14 SineCosinePlot
  * illustration: the curve; exact: its end points
*
  * Path from SVG path data
  * Path Specifications, The SVG Operation; SVG-Path Library
  * absent
  * not supported this round: no importer of a text syntax
  * none
  * none
*
  * Plot of points or of a function inside a path
  * Path Specifications, The Plot Operation; Plots of Functions
  * present: `curve` and `samples` in the body of `Axes.plot`; `Plot.Series.function`
  * F2a
  * G-08 Tangent and secant
  * exact: the values on a stated rational grid; nothing between two samples
*
  * Curved `to` path with out and in angles, bend, looseness
  * Path Specifications, The To Path Operation; To Path Library
  * partial: built in C1, in part; before it, bent arrows in `CommDiagram` and `Graph.Fixed`
  * C1 (`Seg.bend`: a bend by a rational fraction of the chord; out and in directions as turns), F4
  * G-38 Markov chain; built (C1): `picture-range-paths` (row 2, cell 4) by directions;
    `picture-range-paths` (row 2, cell 5) by a bend
  * exact: end points and the bend; control points from out and in directions: exact when the field
    holds the turns, else floating (angle unit: open question 1)
*
  * Loops at a node
  * To Path Library, Loops
  * present: built in F4; before it, loops in `FinGraph`, `CommDiagram`, `Graph`
  * F4
  * G-39 DFA; built (F4): `GraphPanel.loopSide` in `PILeanTest/PanelGraphs.lean`
  * exact: the node and the loop's side; position only for the loop's size
*
  * Repeated parts (`foreach`)
  * Repeating Things: Foreach
  * present: Lean functions, `List.map`, `Array.map`
  * kept (C1)
  * G-35 Times table on a circle; built (C1): `picture-range-paths` (row 2, cell 6) (a `List.map` of
    markers)
  * exact (the list is a Lean value)
*
  * Local computation in a path (`let`)
  * Path Specifications, The Let Operation
  * present: Lean `let`
  * kept (C1)
  * none needed; built (C1): `picture-triangle` (its points are `let` values)
  * exact
*
  * Mathematical expressions in coordinates and options
  * Mathematical and Object-Oriented Engines; Math Library; Floating Point Unit Library; Fixed Point
    Arithmetic Library
  * present: Lean arithmetic (rationals, exact fields, `Float`)
  * kept (C1)
  * none needed; built (C1): `picture-triangle` (the circumcenter and the foot are computed)
  * exact for arithmetic in the field of the picture
*
  * Reusable small pictures (`pic`)
  * Pics: Small Pictures on Paths
  * present: built in C1; before it, a Lean function that returns items; no named anchors on the
    result
  * C1 (`Elem.scope` with names)
  * G-19 Young's lattice; built (C1): `picture-rosette` (the petal is a function that returns a
    scope)
  * exact: the scope's elements under its transform
*
  * Named paths and named coordinates
  * Specifying Coordinates, Named Coordinates; Intersections Library
  * present: built in C1; before it, `Item.withId`, `Item.named` (metadata, not usable in
    coordinates)
  * C1 (`Elem.coord`; names are strings, as in `"P"`; read-backs `pathOf`, `center?`)
  * C1 sample picture 3; built (C1): `picture-range-nodes` (row 3, cell 2); `picture-lens`
  * exact: the named point or path
*
  * Bounding box of control hull and tight bounds
  * Actions on Paths, Establishing a Bounding Box (`bbox` library)
  * present: `Path.controlBounds`, `Path.bounds`
  * kept (C1)
  * none needed; built (C1): the check "box: the page holds the sharp corners of a line, and a
    shadow has no dashes" of `PILeanTest.PictureRender`
  * tested only
:::

## Actions on Paths
%%%
tag := "range-table-1-1-2-actions-on-paths"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Stroke with color, width, cap and join
  * Actions on Paths, Drawing a Path
  * present: `Canvas.Line`, `Plane.Look`
  * C1 (`StyleDelta`)
  * S1 style sheet; built (C1): `picture-range-paths` (row 3, cell 1)
  * choice only
*
  * Miter limit
  * Actions on Paths, Graphic Parameters: Line Width, Line Cap, and Line Join
  * present: built in C1; before it, the rasterizer has it; `Canvas.Line` does not
  * C1
  * Charts page (line style chart); built (C1): `picture-range-paths` (row 3, cell 1) (the fourth
    line)
  * choice only
*
  * Dash pattern and dash phase
  * Actions on Paths, Graphic Parameters: Dash Pattern
  * present: built in C1; before it, `Line.dash`; no phase on the canvas
  * C1
  * Charts page (line style chart); built (C1): `picture-range-paths` (row 3, cell 2)
  * choice only
*
  * Named line styles (thin, thick, dashed, dotted, densely and loosely variants)
  * Actions on Paths, Graphic Parameters
  * partial: `Item.dashed`, `Item.width`
  * S1 (named styles in `PILean.Theme`)
  * S1 style sheet
  * choice only
*
  * Double line
  * Actions on Paths, Graphic Parameters: Double Lines and Bordered Lines
  * present: built in C1; before it, the equality arrow of `CommDiagram`
  * C1
  * G-33 2-cells and pasting; built (C1): `picture-range-paths` (row 3, cell 3)
  * choice only
*
  * Fill with a color
  * Actions on Paths, Filling a Path
  * present: `Canvas.Fill.solid`, `Item.filled`
  * C1
  * G-01 Pythagoras; built (C1): `picture-range-paths` (row 3, cell 4); `picture-range-fills` (third
    row)
  * choice only for the color; exact: the filled path
*
  * Fill rules nonzero and even-odd
  * Actions on Paths, Graphic Parameters: Interior Rules
  * present: built in C1; before it, the rasterizer and the PDF writer know both; the canvas uses
    nonzero only
  * C1 (fill rule in canvas, SVG, PDF, PNG)
  * G-28 Simplicial complex; built (C1): `picture-range-paths` (row 3, cell 5)
  * choice only for the rule; exact: the path
*
  * Fill and stroke in one action, with separate colors and opacities
  * Actions on Paths, Drawing and Filling
  * present: `Shape.path` with fill and line; `Item.fillTone`, `fillOpacity`
  * C1
  * G-03 Inscribed angle; built (C1): `picture-range-paths` (row 3, cell 4)
  * choice only
*
  * Pattern fill
  * Actions on Paths, Graphic Parameters: Fill Pattern
  * present: built in C1
  * C1 (pattern paints)
  * G-24 Lozenge tiling; built (C1): `picture-range-fills` (bottom row)
  * choice only
*
  * Fill a path with a picture (`path picture`)
  * Actions on Paths, Generalized Filling: Using Arbitrary Pictures to Fill a Path
  * present: built in C1; before it, a group clipped to a path on the canvas
  * C1 (a scope clipped to the path)
  * G-24 Lozenge tiling (variant); built (C1): `picture-range-paths` (row 3, cell 6)
  * exact: the clip path and the elements of the scope; what stays visible: illustration
*
  * Shade (gradient fill)
  * Actions on Paths, Shading a Path
  * present: built in C1; before it, linear and radial `Raster.Paint` on the canvas only
  * C1
  * S1 style sheet; built (C1): `picture-range-fills` (third row)
  * choice only
*
  * Use a path as a clip
  * Actions on Paths, Clipping and Fading (Soft Clipping)
  * present: clip of `Shape.group`; `Plane` view box
  * C1 (clip on a scope)
  * G-06 Steiner chain; built (C1): `picture-range-paths` (row 3, cell 6); `picture-parabola`
  * exact: the clip path; what stays visible: illustration
*
  * Set the bounding box by hand
  * Actions on Paths, Establishing a Bounding Box
  * present: built in C1; before it, `Plane.Figure` view
  * C1 (fit to width, or a fixed unit and box)
  * S1 style sheet; built (C1): the check "view: the drawing is clipped to the view, and the view
    starts at its corner" of `PILeanTest.PictureRender`
  * exact: the box as data
*
  * View box: a region of the world mapped to a rectangle of the page
  * Views Library; basic layer, Canvas Transformations: Establishing View Boxes
  * present: built in C1; before it, `Plane.Frame` (one fitted scale)
  * C1 (fit to width or a fixed unit), A7b (camera)
  * R-19 CameraFollowsGraph; built (C1): the check "fit: a view is the page" of
    `PILeanTest.PictureRender`
  * exact: the view box as data; the page scale: tested only
*
  * Actions before and after the main action
  * Actions on Paths, Doing Multiple Actions on a Path
  * present: built in C1
  * C1 (two elements that share one path value)
  * G-25 Trefoil (white under-stroke at a crossing); built (C1): `picture-range-paths` (row 3,
    cell 8)
  * exact: both elements name the same path
*
  * Arrow tips on a path
  * Actions on Paths, Adding Arrow Tips to a Path
  * present: built in C1; before it, one arrowhead kind (`Look.arrowHead`, `Plane.arrow`)
  * C1 (tips as data of a path)
  * part 1.7; built (C1): `picture-range-tips`
  * see part 1.7
:::

## Coordinates and Coordinate Systems
%%%
tag := "range-table-1-1-3-coordinates-and-coordinate-systems"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Cartesian coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * present: `Point` (floating), `Exact.PlanePoint` instances for rationals and integers
  * C1 (`Coord` absolute; a picture is over its field of numbers: `Picture Rat`,
    `Picture (QSqrt 2)`, `Picture Float`)
  * every example; built (C1): `picture-triangle`
  * exact in the field of the picture
*
  * Polar coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * present: built in C1; before it, `Plane.polar` (floating); exact points on a circle for fifth
    roots (`Zeta5`) and rational points (`circlePoint`)
  * C1, F1 (directions as exact fractions of a turn)
  * P-04 PentagonTurns; built (C1): `picture-range-paths` (row 2, cell 6)
  * exact when the field of the picture holds the direction of the turn; else floating (angle unit:
    open question 1)
*
  * Units and scaling of the x and y vectors
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * present: built in C1; before it, `Plane.Frame` (one scale, fitted)
  * C1 (fit to width by default, optional fixed unit)
  * S1 style sheet; built (C1): the check "fit: a picture with a unit has that unit, and the page
    has the margin of the theme" of `PILeanTest.PictureRender`
  * exact: world coordinates; the page scale: tested only
*
  * Three-dimensional coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems; Three Dimensional Drawing
    Library
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * Barycentric coordinates
  * Specifying Coordinates, Barycentric Systems
  * absent
  * F1
  * G-02 Nine-point circle
  * exact in any field
*
  * Node anchor as a coordinate
  * Specifying Coordinates, Node Coordinate System; Nodes and Edges, Connecting Nodes: Using Nodes
    as Coordinates
  * present: built in C1
  * C1 (`Coord` anchor)
  * C1 sample picture 3; built (C1): `picture-range-nodes` (row 1, cell 2)
  * position only (a cut at the node's border is not stated, and it does not make the part floating)
*
  * Point on a node's border at an angle
  * Specifying Coordinates, Node Coordinate System
  * partial: built in C1, in part
  * C1 for rectangle, circle and ellipse; F5 for the other shapes
  * G-38 Markov chain; built (C1): `picture-range-nodes` (row 1, cell 3)
  * position only; the direction is an exact fraction of a turn (angle unit: open question 1)
*
  * Tangent coordinate system
  * Specifying Coordinates, Tangent Coordinate Systems
  * absent
  * F1
  * G-06 Steiner chain
  * exact in a field that holds the needed square root; else an enclosure, and the fifth standing
*
  * Perpendicular combination of two coordinates
  * Specifying Coordinates, Coordinates at Intersections: Intersections of Perpendicular Lines
  * present: built in C1
  * C1 (the corner of an hv or vh segment, as a coordinate)
  * G-40 Sorting network; built (C1): `picture-range-paths` (row 2, cell 8)
  * exact
*
  * Intersection of two lines as a coordinate
  * Specifying Coordinates, Coordinates at Intersections
  * present: built in C1; before it, `Exact.Algebraic` (`foot`, `lineCircle`, `circleCircle`)
    outside any coordinate language
  * C1 (`Coord` meet), F1
  * G-05 Desargues; built (C1): `picture-range-paths` (row 2, cell 7)
  * exact in any field
*
  * Relative coordinate that moves the current point
  * Specifying Coordinates, Relative and Incremental Coordinates
  * absent
  * C1 (`Coord` move)
  * C1 sample picture 1; not built in C1: a coordinate is relative to a written or named coordinate
    (`Coord.shift`, `picture-range-paths` (row 3, cell 7)), not to the current point of a path
  * exact
*
  * Relative coordinate that does not move the current point
  * Specifying Coordinates, Relative and Incremental Coordinates
  * present: built in C1
  * C1 (`Coord` shift)
  * C1 sample picture 1; built (C1): `picture-range-paths` (row 3, cell 7)
  * exact
*
  * Relative coordinates with rotation along the path
  * Specifying Coordinates, Rotational Relative Coordinates
  * absent
  * not supported this round: a turtle-style path is given by the L-system builder of F3
  * none
  * none
*
  * Coordinate transformed by the current scope
  * Transformations
  * present: built in C1; before it, `Shape.group` transform (floating)
  * C1 (scope transform, exact for affine maps over the point type)
  * G-18 Free group Cayley graph; built (C1): `picture-range-paths` (row 4, cell 1) and the cells
    after it
  * exact
:::

## The `calc` Library
%%%
tag := "range-table-1-1-4-the-calc-library"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Sums, differences and scalar multiples of coordinates
  * Calc Library, Coordinate Calculations
  * present: Lean arithmetic on points (`Point`, rational pairs)
  * kept (C1)
  * none needed; built (C1): `picture-range-paths` (row 2, cell 7) (the points are Lean values)
  * exact
*
  * Point partway between two points
  * Calc Library, The Syntax of Partway Modifiers
  * present: `Point.lerp`, `Exact.midpointQ`, `Exact.lerp`
  * C1 (`Coord` between)
  * G-02 Nine-point circle; built (C1): `picture-range-paths` (row 2, cell 7)
  * exact
*
  * Partway point with a rotation about the first point
  * Calc Library, The Syntax of Partway Modifiers
  * absent
  * F1 (rotation by an exact turn)
  * G-07 Pentagon construction
  * exact when the field holds the turn; else floating (angle unit: open question 1)
*
  * Point at a given distance along a line
  * Calc Library, The Syntax of Distance Modifiers
  * absent
  * F1
  * G-07 Pentagon construction
  * exact in a field that holds the length; else an enclosure, and the fifth standing
*
  * Projection of a point on a line
  * Calc Library, The Syntax of Projection Modifiers
  * present: `Exact.footQ`, `Exact.foot`
  * F1
  * G-02 Nine-point circle
  * exact in any field
*
  * Length of a vector and angle of a direction in a computation
  * Calc Library; Math library
  * partial: `Point.norm`, `Point.dist` (floating); exact square roots (`SqrtOf`, `QSqrt`)
  * F1
  * Table 4 (measurement)
  * exact: the squared length; the length: exact in a field with the root, else an enclosure; the
    angle as a number: illustration
:::

## Nodes
%%%
tag := "range-table-1-1-5-nodes"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Text node at a point
  * Nodes and Edges, Nodes and Their Shapes
  * present: built in C1; before it, `Plane.label`, `Shape.text`, node labels of graphs
  * C1 (`Elem.node`), C2
  * C1 sample picture 3; built (C1): `picture-range-nodes` (row 1, cell 1)
  * position only
*
  * Node text typeset as LaTeX mathematics
  * Nodes and Edges, The Node Text
  * present: built in C2; before it, the optional package `pilean-leantex`
  * C2 (LeAnTeX by default; measured boxes)
  * every labeled example; built (C2): `PILean.Text.TeX`, the default text engine, and the check
    "engine: the box is LeAnTeX's box in sp divided by 65536, exactly" of `PILeanTest/TeX.lean`
  * position only: the anchor and facts true for all measures; the glyphs: illustration
*
  * Single-stroke lettering as an alternative text style
  * not in TikZ (PILean's own)
  * present: `PILean.Text.Lettering`
  * kept (C2, selectable)
  * S1 style sheet
  * position only
*
  * Font size, weight and shape of node text
  * Nodes and Edges, Text Parameters: Font
  * partial: `Item.size`, `bold`, `italic`
  * C2, S1 (text style of the theme)
  * S1 style sheet
  * choice only
*
  * Text color and text opacity
  * Nodes and Edges, Text Parameters: Color and Opacity
  * present: built in C1; before it, `Tone` of a label (color; no opacity of its own)
  * C1, S1
  * S1 style sheet; built (C1): `picture-range-nodes` (row 1, cell 5)
  * choice only
*
  * Text width, alignment and line breaks in a node
  * Nodes and Edges, Text Parameters: Alignment and Width for Multi-Line Text
  * absent
  * C2 (LeAnTeX paragraph box of a given width)
  * G-41 Petri net
  * position only
*
  * Text height and depth set by hand, so that the baselines of nodes agree
  * Nodes and Edges, Text Parameters: Height and Depth of Text
  * absent
  * C2 (the base anchor of a measured box; a strut option)
  * G-21 Hockey-stick identity
  * position only
*
  * Minimum width and height, inner and outer separation
  * Nodes and Edges, Common Options: Separations, Margins, Padding and Border Rotation
  * present: built in C1; before it, `Graph.Node.size`
  * C1
  * G-38 Markov chain; built (C1): `picture-range-nodes` (row 1, cell 6)
  * exact: the separations as data; position only for the box
*
  * Shapes rectangle, circle, ellipse and coordinate
  * Nodes and Edges, Predefined Shapes
  * present: built in C1; before it, `Graph.NodeShape` (`box`, `round`, `ellipse`) in graphs only
  * C1 (the base shapes and their anchors)
  * G-39 DFA; built (C1): `picture-range-fills` (second row)
  * position only; choice only for the shape
*
  * Compass anchors, center, base and mid anchors
  * Nodes and Edges, Positioning Nodes Using Anchors
  * present: built in C1; before it, `Plane.Placement` (eight sides and center) for labels
  * C1 (`anchor?`, `center?`)
  * C1 sample picture 3; built (C1): `picture-range-nodes` (row 1, cell 2)
  * position only
*
  * Anchor at any angle of the border
  * Nodes and Edges, Predefined Shapes
  * partial: built in C1, in part
  * C1, F5
  * G-38 Markov chain; built (C1): `picture-range-nodes` (row 1, cell 3)
  * position only
*
  * Node placed with an anchor at a point, with shifts
  * Nodes and Edges, Positioning Nodes: Basic Placement Options
  * present: built in C1; before it, `Placement` and `offset` of a label
  * C1
  * C1 sample picture 3; built (C1): `picture-range-nodes` (row 1, cell 4)
  * position only
*
  * Node on a path at a fraction of it (`pos`, `midway`, `near start`)
  * Nodes and Edges, Placing Nodes on a Line or Curve Explicitly; Placing Nodes on a Line or Curve
    Implicitly
  * present: built in C1; before it, `labelBeside`, edge labels at the middle
  * C1 (path length and trim)
  * G-31 Pullback square; built (C1): `picture-range-nodes` (row 2, cell 1)
  * exact on a line segment at a rational fraction; on a curve by its length: floating
*
  * Sloped label that follows the path
  * Nodes and Edges, Placing Nodes on a Line or Curve Explicitly
  * present: built in C1; before it, rotation of `Shape.text`
  * C1
  * G-26 Torus as a square; built (C1): `picture-range-nodes` (row 2, cell 2)
  * illustration: the rotation; position only for the anchor
*
  * Label and pin attached to a node
  * Nodes and Edges, The Label and Pin Options
  * present: built in C1; before it, `Item.labelFor` with automatic side
  * C1
  * G-02 Nine-point circle; built (C1): `picture-range-nodes` (row 2, cell 3); `picture-automaton`
    (the start arrow)
  * position only
*
  * Quotes syntax for labels
  * Nodes and Edges, The Quotes Syntax (`quotes` library)
  * absent as syntax; labels are fields
  * kept: fields of the element, no syntax
  * none needed
  * position only
*
  * Multipart nodes
  * Nodes and Edges, Multi-Part Nodes; Shape Library, Shapes with Multiple Text Parts
  * absent
  * F5 (rectangle split, circle split)
  * G-22 Stern-Brocot tree
  * position only
*
  * Node scaling and rotation with the scope (`transform shape`)
  * Nodes and Edges, Transformations
  * absent
  * C1
  * G-18 Free group Cayley graph; not built in C1: a node is upright (design note, section 4)
  * position only
*
  * Nodes drawn late and referenced from other pictures
  * Nodes and Edges, Referencing Nodes Outside the Current Picture; Late Code and Late Options
  * absent
  * not supported this round: a picture is one value; pages place pictures
  * none
  * none
*
  * Automatic label placement that avoids overlaps
  * not in TikZ (PILean's own)
  * present: `Placement.auto`, `Plane.Check`
  * kept (R1)
  * G-02 Nine-point circle
  * position only; the checks: tested only
:::

## Positioning, Fit, Matrix, Chains
%%%
tag := "range-table-1-1-6-positioning-fit-matrix-chains"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Place a node above, below, left or right of another by a distance
  * Nodes and Edges, Advanced Placement Options (`positioning` library)
  * present: built in C1
  * C1 (`Coord` anchor with shift)
  * G-41 Petri net; built (C1): `picture-range-nodes` (row 2, cell 4)
  * position only
*
  * Node distance measured between borders or between centers
  * Nodes and Edges, Advanced Placement Options (`on grid`)
  * present: built in C1
  * C1
  * G-41 Petri net; built (C1): `picture-range-nodes` (row 2, cell 4) between centers;
    `picture-range-nodes` (row 2, cell 5) between borders
  * exact with centers on a grid; position only between borders
*
  * Diagonal placement (above left and so on)
  * Nodes and Edges, Advanced Placement Options
  * present: built in C1
  * C1
  * G-41 Petri net; built (C1): `picture-range-nodes` (row 2, cell 4)
  * position only
*
  * Box that fits a set of nodes or points
  * Fitting Library; Nodes and Edges, Fitting Nodes to a Set of Coordinates
  * present: built in C1
  * C1 (`Elem.fit`)
  * G-41 Petri net; built (C1): `picture-range-nodes` (row 2, cell 6); `picture-automaton`
  * position only: the box holds the fitted boxes for every measure
*
  * Fit as a circle or other shape
  * Fitting Library
  * absent
  * F5
  * G-38 Markov chain
  * position only
*
  * Matrix of nodes in rows and columns
  * Matrices and Alignment; Matrix Library
  * present: `Logic.matrix`, `Logic.table`, `Logic.blocks`; the grid of objects of `CommDiagram`
  * F5 (matrix of nodes)
  * G-21 Hockey-stick identity; built (F5): `picture-logic-matrices`, `picture-logic-block-matrix`
  * exact: row and column of every cell; position only for cell boxes
*
  * Row and column separation, cell alignment by anchor
  * Matrices and Alignment, Setting and Adjusting Column and Row Spacing
  * present: `Logic.Table.colSep`, `rowSep`, `aligned`
  * F5
  * G-21 Hockey-stick identity; built (F5): `picture-logic-matrices`
  * choice only for the separations; position only
*
  * Matrix delimiters
  * Matrix Library, Delimiters
  * absent
  * C2 (delimiters are typeset by LeAnTeX inside one node)
  * X-07 Matrix on the grid
  * position only
*
  * Chains of nodes with joins
  * Chains; Nodes and Edges, Advanced Arrangements of Nodes
  * absent
  * F5 (a helper over positioning)
  * G-41 Petri net
  * position only
:::

## Arrow Tips (`arrows.meta`)
%%%
tag := "range-table-1-1-7-arrow-tips-arrows-meta"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Tip at the start, the end, or both
  * Arrows, Where and When Arrow Tips Are Placed
  * present: built in C1; before it, end tip (`Look.arrowHead`); `CommDiagram` tail and double tips
  * C1 (`Picture.Tips`)
  * G-31 Pullback square; built (C1): `picture-range-nodes` (row 3, cell 3)
  * exact: which end has which tip, and the authored end point (a cut at a node's border is not
    stated); choice only for the look
*
  * Barbed tips: Straight Barb, Arc Barb, Tee Barb, Bar, Bracket, Parenthesis, Hooks
  * Arrows, Reference: Arrow Tips, Barbed Arrow Tips
  * present: built in C1; before it, hook and bar marks of `CommDiagram`
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (bottom row)
  * choice only
*
  * Mathematical tips: Computer Modern Rightarrow, Classical TikZ Rightarrow, To, Implies
  * Arrows, Reference: Arrow Tips, Mathematical Barbed Arrow Tips
  * present: built in C1; before it, one head; the double line of the equality arrow
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (second row from the bottom)
  * choice only
*
  * Geometric tips: Stealth, Latex, Triangle, Kite, Square, Circle, Diamond, Ellipse, Rectangle,
    Turned Square, round variants
  * Arrows, Reference: Arrow Tips, Geometric Arrow Tips
  * present: built in C1; before it, one filled triangle head
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (second and third rows from the
    bottom)
  * choice only
*
  * Cap tips: Butt Cap, Round Cap, Triangle Cap, Fast Round, Fast Triangle
  * Arrows, Reference: Arrow Tips, Caps
  * present: built in C1; before it, stroke caps butt, round, square
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (fourth row from the bottom)
  * choice only
*
  * Rays tip
  * Arrows, Reference: Arrow Tips, Special Arrow Tips
  * present: built in C1
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (fourth row from the bottom, last)
  * choice only
*
  * Tip size: length, width, inset, scale
  * Arrows, Arrow Keys: Size and Scaling
  * present: built in C1; before it, one size from the style
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (top row, the wide line); the check
    "tips: a tip is larger for a wider line, and for a larger scale" of `PILeanTest.PictureRender`
  * choice only
*
  * Tip shape options: open, fill, color, line width, round, sharp, slant, arc angle
  * Arrows, Arrow Keys: Coloring, Line Styling, Slanting, Arc Angles
  * partial: built in C1, in part
  * C1
  * Charts page (tip chart); built (C1): `picture-range-tips` (top row: hollow); the arc angle is
    not built in C1
  * choice only
*
  * Reversed, harpoon (half) and swapped tips
  * Arrows, Arrow Keys: Reversing, Halving, Swapping
  * present: built in C1
  * C1
  * Table 3 (harpoon arrows); built (C1): `picture-range-tips` (top row, the last two)
  * choice only
*
  * Several tips in a row with separation
  * Arrows, Arrow Tip Specifications: Syntax
  * present: built in C1; before it, the two heads of an epimorphism
  * C1
  * G-31 Pullback square; built (C1): `picture-range-tips` (top row, first)
  * exact: the number and order of the tips, as data
*
  * Tip in the middle of a path
  * Decoration Library, Markings (the usual idiom)
  * present: built in C1
  * C1 (tips at fractions of the length of a path)
  * G-26 Torus as a square; built (C1): `picture-range-nodes` (row 3, cell 4)
  * exact: the position on a line at a rational fraction; on a curve by its length: floating; the
    outline of the tip: not stated
*
  * Tips that bend with a curved path (`bend`, `flex`)
  * Arrows, Arrow Keys: Bending and Flexing
  * partial: built in C1, in part
  * C1 (flex: the tip is turned to the tangent at the end; no bending of the tip outline)
  * G-33 2-cells and pasting; built (C1): `picture-range-tips` (top row, second: a tip on an arc)
  * choice only
*
  * Shortening a path at its ends
  * Arrows, Arrow Tip Specifications: Specifying Paddings; the `shorten` keys
  * present: built in C1; before it, arrows cut at label boxes in `CommDiagram`
  * C1 (stroke trim)
  * G-31 Pullback square; built (C1): `picture-range-nodes` (row 3, cell 3)
  * exact: the trim length as data; a cut at a node's border: not stated, and the part stays exact
:::

## Styles, Keys, Scopes
%%%
tag := "range-table-1-1-8-styles-keys-scopes"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Named styles
  * Hierarchical Structures, Using Styles to Manage How Pictures Look
  * partial: `Style`, `PlaneStyle` roles (`Item.role`)
  * S1 (`PILean.Theme` named styles)
  * S1 style sheet
  * choice only: the style's name is data; its values are not stated
*
  * Styles with parameters
  * Hierarchical Structures, Using Styles to Manage How Pictures Look
  * present: Lean functions
  * kept (S1)
  * none needed
  * choice only
*
  * Scope with options inherited by its content
  * Hierarchical Structures, Using Scopes to Structure a Picture
  * present: built in C1; before it, `Shape.group`, `Plane.group` (no style inheritance)
  * C1 (`Elem.scope`, `StyleDelta` with inheritance)
  * C1 sample picture 4; built (C1): `picture-range-nodes` (row 3, cell 1); `picture-rosette`
  * exact: which elements the scope holds; choice only: the resolved style of each element is data
    that the total `resolve` computes
*
  * Baseline of a picture, for a picture in a line of text
  * Hierarchical Structures, Creating a Picture (`baseline`)
  * present: built in C1
  * C1 (a named baseline point of a picture)
  * manual: inline diagram; built (C1): the check "range: the frame of a picture is drawn, and its
    baseline is the base of its node" of `PILeanTest.PictureRender`
  * position only
*
  * Styles for every node, every path, every edge
  * Nodes and Edges, Common Options
  * present: built in C1
  * C1, S1
  * S1 style sheet; built (C1): `picture-range-nodes` (row 3, cell 1)
  * choice only
*
  * Light and dark from one picture
  * not in TikZ (PILean's own)
  * present: `Style.light`, `Style.dark`, roles, `darkColourPairs`
  * S1 (four themes, each with light and dark)
  * S1 style sheet
  * choice only: roles are data; color values are not stated
*
  * Colors by name, mixtures, and color models
  * Actions on Paths, Specifying a Color; xcolor
  * present: `PILean.Color` (sRGB, OKLab, OKLCH, `mixOk`, contrast)
  * kept (S1)
  * S1 style sheet
  * choice only
*
  * Key handlers and key trees (`pgfkeys`)
  * Key Management
  * absent as a mechanism; Lean structures with defaults
  * kept: Lean structures, no key language
  * none needed
  * not applicable
:::

## Transformations
%%%
tag := "range-table-1-1-9-transformations"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Shift
  * Transformations, Coordinate Transformations
  * present: built in C1; before it, `Affine.translate` on the canvas (floating)
  * C1 (exact over the point type)
  * G-18 Free group Cayley graph; built (C1): `picture-range-paths` (row 4, cell 1)
  * exact
*
  * Scale, separate x and y scale
  * Transformations, Coordinate Transformations
  * present: built in C1; before it, `Affine.scale` (floating)
  * C1
  * G-18 Free group Cayley graph; built (C1): `picture-range-paths` (row 4, cell 2)
  * exact
*
  * Rotate about the origin or about a point
  * Transformations, Coordinate Transformations
  * present: built in C1; before it, `Affine.rotate` (floating); exact turns in motions
  * C1, F1
  * P-04 PentagonTurns; built (C1): `picture-range-paths` (row 4, cell 3)
  * exact for a turn that the field of the picture holds (quarter turns over the rationals, eighth
    turns over `QSqrt 2`, twelfth turns over `QSqrt 3`, fifth turns over the fifth cyclotomic
    integers, every multiple of the turn `1 / m` over `RealCyc m` when 4 divides `m`); else floating
    (angle unit: open question 1)
*
  * Slant and general matrix (`cm`)
  * Transformations, Coordinate Transformations
  * present: built in C1; before it, `Affine` (floating)
  * C1
  * X-07 Matrix on the grid; built (C1): `picture-range-paths` (row 4, cell 4)
  * exact
*
  * Reflection
  * Transformations (by a negative scale); tkz-euclide
  * present: built in C1
  * C1, F1
  * G-37 Reflection principle; built (C1): `picture-range-paths` (row 4, cell 5)
  * exact
*
  * Transformations that do not scale line widths and text
  * Transformations, The Different Coordinate Systems
  * present: pixel sizes stay fixed in plane figures
  * kept (C1)
  * none needed; built (C1): `picture-range-paths` (row 4, cell 2) (the line of the scaled copy
    keeps its width)
  * tested only
*
  * Canvas transformation that scales everything
  * Transformations, Canvas Transformations
  * present: `Shape.group` transform scales strokes
  * C1 (camera zoom scales strokes)
  * R-20 ZoomedInset; built (C1): the check "fit: scaled lengths make the whole drawing the width"
    of `PILeanTest.PictureRender`
  * tested only
*
  * Nonlinear transformations
  * basic layer, Coordinate, Canvas, and Nonlinear Transformations: Nonlinear Transformations
  * absent
  * not supported this round: no warps
  * none
  * none
:::

## Clipping, Layers, Opacity, Blend
%%%
tag := "range-table-1-1-10-clipping-layers-opacity-blend"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Clip a scope to a path
  * Actions on Paths, Clipping and Fading (Soft Clipping)
  * present: `Shape.group` clip
  * C1
  * G-06 Steiner chain; built (C1): `picture-range-paths` (row 3, cell 6)
  * exact: the clip path; what stays visible: illustration
*
  * Inverse clip
  * Actions on Paths (the even-odd idiom)
  * present: built in C1
  * C1 (even-odd fill rule on the clip, or a path difference)
  * G-25 Trefoil; built (C1): the check "clip: an inverse clip leaves the inside clear and the
    outside filled" of `PILeanTest.PictureRender`
  * exact: the clip path
*
  * Union, intersection and difference of two paths, as a path
  * not in TikZ (done there with clips and fill rules; PILean's own)
  * present: built in C1; before it, the three operations on two disks (`Plane.lens`, `diskUnion`,
    `diskDifference`)
  * C1 (`Path.op`)
  * G-42 Venn regions; built (C1): `picture-range-fills` (top row); `picture-lens`
  * exact: the operands and the operation; the outline of the result: computed and tested for two
    disks, its proof in B1, else illustration
*
  * Stroke and fill opacity
  * Transparency, Specifying a Uniform Opacity
  * present: path opacity, `Item.fillOpacity`
  * C1
  * G-28 Simplicial complex; built (C1): `picture-range-paths` (row 3, cell 4)
  * choice only
*
  * Transparency group (a group fades as one)
  * Transparency, Transparency Groups
  * present: group opacity
  * kept (C1)
  * R-21 Opening; built (C1): `picture-range-paths` (row 4, cell 8)
  * choice only
*
  * Blend modes
  * Transparency, Blend Modes
  * absent
  * not supported this round: the result depends on the page color, so one file cannot serve light
    and dark; an overlap is drawn as a true intersection region
  * none
  * none
*
  * Fadings (opacity masks)
  * Transparency, Fadings; Fading Library
  * absent
  * not supported this round: needs masks in three writers; rare in mathematical pictures
  * none
  * none
*
  * Drawing order by layers (background, main, foreground)
  * basic layer, Layered Graphics; Background Library
  * present: built in C1
  * C1 (three fixed layers: background, main, foreground)
  * G-41 Petri net; built (C1): `picture-range-paths` (row 4, cell 7); `picture-rosette`
  * exact: the layer of each element as data
*
  * Background rectangle, grid or frame behind a picture
  * Background Library; Hierarchical Structures, Adding a Background
  * present: built in C1; before it, page background of a style
  * C1, S1
  * S1 style sheet; built (C1): the check "range: the frame of a picture is drawn, and its baseline
    is the base of its node" of `PILeanTest.PictureRender`
  * choice only
:::

## Decorations
%%%
tag := "range-table-1-1-11-decorations"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Zigzag, straight zigzag and saw
  * Decoration Library, Path Morphing Decorations
  * present: built in C1
  * C1 (`Picture.Decorate`)
  * Charts page (decoration chart); built (C1): `picture-range-decorations` (bottom row)
  * exact: the base path and the parameters; the generated outline: illustration
*
  * Snake and coil
  * Decoration Library, Path Morphing Decorations
  * present: built in C1
  * C1
  * G-33 2-cells and pasting (squiggly arrow); built (C1): `picture-range-decorations` (bottom row,
    and the top row on curves)
  * exact: base path and parameters; outline: illustration
*
  * Bumps and bent
  * Decoration Library, Path Morphing Decorations
  * present: built in C1
  * C1
  * Charts page (decoration chart); built (C1): `picture-range-decorations` (bottom row, last;
    second row, first)
  * exact: base path and parameters; outline: illustration
*
  * Random steps
  * Decoration Library, Path Morphing Decorations
  * absent
  * not supported this round: a picture has no randomness; a seeded form can follow
  * none
  * none
*
  * Brace
  * Decoration Library, Path Replacing Decorations
  * present: built in C1
  * C1
  * R-02 BraceOnSegment; G-34 Lattice-point count; built (C1): `picture-range-decorations` (second
    row); `picture-parabola`
  * exact: the two ends and the side; outline: illustration
*
  * Ticks along a path
  * Decoration Library, Path Replacing Decorations
  * present: built in C1; before it, `Plane.tick`, `tickOn`
  * C1
  * G-36 Normal density; built (C1): `picture-range-decorations` (second row)
  * exact on a line at rational positions
*
  * Border (hatched side of a line)
  * Decoration Library, Path Replacing Decorations
  * present: built in C1
  * C1
  * Charts page (decoration chart); built (C1): `picture-range-decorations` (second row)
  * exact: base path; outline: illustration
*
  * Waves and expanding waves
  * Decoration Library, Path Replacing Decorations
  * present: built in C1
  * C1
  * Charts page (decoration chart); built (C1): `picture-range-decorations` (second and third rows)
  * exact: base path; outline: illustration
*
  * Marks at positions along a path (arrows, nodes, small pictures)
  * Decoration Library, Marking Decorations: Arbitrary Markings, Arrow Tip Markings
  * present: built in C1; before it, `tickOn`, tips at ends
  * C1 (path length and marks)
  * G-26 Torus as a square; built (C1): `picture-range-decorations` (third row);
    `picture-range-nodes` (row 3, cell 4)
  * exact on a line at a rational fraction; on a curve by its length: floating
*
  * Shapes along a path: crosses, triangles, any shape
  * Decoration Library, Marking Decorations: Shape Background Markings
  * present: built in C1
  * C1
  * Charts page (decoration chart); built (C1): `picture-range-decorations` (second row: crosses;
    third row: triangles, circles)
  * exact: base path and count; outline: illustration
*
  * Footprints
  * Decoration Library, Marking Decorations: Footprint Markings
  * absent
  * not supported this round: a pictogram, not mathematics
  * none
  * none
*
  * Text along a path
  * Decoration Library, Text Decorations
  * absent
  * C2 (glyph boxes of LeAnTeX placed along the path)
  * G-26 Torus as a square (edge names)
  * illustration: glyph positions; exact: the base path
*
  * Text effects along a path
  * Decoration Library, Text Decorations
  * absent
  * not supported this round: per-character effects are typography, not mathematics
  * none
  * none
*
  * Fractal decorations: Koch curve of type 1 and of type 2, Koch snowflake, Cantor set
  * Decoration Library, Fractal Decorations
  * absent
  * F3 (L-system and IFS builders, exact)
  * manual: Koch curve
  * exact: every vertex, for rules with coordinates in the field
*
  * Decoration of a part of a path, with pre and post lengths
  * Decorated Paths, Decorating a Subpath Using the Decorate Path Command; Adjusting Decorations:
    Starting and Ending Decorations Early or Late
  * present: built in C1
  * C1 (stroke trim and path length)
  * R-02 BraceOnSegment; built (C1): `picture-range-decorations` (top row, first: a snake between
    two ends that are not decorated)
  * exact: the lengths as data
*
  * The plain decorations `lineto`, `curveto` and `moveto`, used as parts of other decorations
  * Decoration Library, Path Morphing Decorations; Path Replacing Decorations
  * present: a path drawn as it is, or not drawn
  * kept (C1)
  * none needed; built (C1): every picture file (a path without a decoration is drawn as it is)
  * exact: the path
*
  * Path construction shown part by part (`show path construction`)
  * Decoration Library, Path Replacing Decorations
  * present: Lean functions over the commands of a path (`PathCmd`)
  * kept (C1)
  * none needed; not built in C1 as a decoration: the segments of a path are a Lean value
    (`Path.segs`)
  * exact: the segments
:::

## Patterns, Shadings, Shadows
%%%
tag := "range-table-1-1-12-patterns-shadings-shadows"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Line patterns: horizontal, vertical, north east, north west, grid, crosshatch
  * Pattern Library, Form-Only Patterns
  * present: built in C1
  * C1 (`Picture.Pattern`)
  * G-24 Lozenge tiling; built (C1): `picture-range-fills` (bottom row)
  * choice only
*
  * Dot and star patterns, bricks, checkerboard
  * Pattern Library, Form-Only and Inherently Colored Patterns
  * present: built in C1
  * C1
  * Charts page (pattern chart); built (C1): `picture-range-fills` (bottom row)
  * choice only
*
  * Patterns with parameters (distance, angle, line width)
  * Pattern Library, User-Defined Patterns (`patterns.meta`: `Lines`, `Hatch`, `Dots`, `Stars`)
  * present: built in C1
  * C1
  * Charts page (pattern chart); built (C1): `picture-range-fills` (bottom row); the check
    "patterns: parallel lines at fixed places of the page, over the box" of
    `PILeanTest.PictureRender`
  * choice only
*
  * User-defined pattern from a small picture
  * Pattern Library, User-Defined Patterns (`\tikzdeclarepattern`)
  * present: built in C1
  * C1 (a pattern is a small picture with a period)
  * Charts page (pattern chart); built (C1): the check "range: a pattern of a small picture, and a
    small picture as a mark on a path" of `PILeanTest.PictureRender`
  * choice only
*
  * Axis (linear) shading with several colors
  * Shadings Library; Actions on Paths, Shading a Path
  * present: built in C1; before it, `Raster.Paint.linear` on the canvas
  * C1
  * S1 style sheet; built (C1): `picture-range-fills` (third row)
  * choice only
*
  * Radial shading and the ball shading
  * Shadings Library
  * present: built in C1; before it, `Raster.Paint.radial`
  * C1
  * R-01 LogoAssembly; built (C1): `picture-range-fills` (third row)
  * choice only
*
  * Bilinear, color wheel and functional shadings
  * Shadings Library
  * absent (domain coloring draws a color wheel as a raster)
  * not supported this round as vector paints: SVG has no such gradient; a color wheel is given as a
    raster by F2b
  * none
  * none
*
  * Drop shadow and copy shadow (shifted copies, not blurred)
  * Shadows Library, Drop Shadows; Copy Shadows
  * present: built in C1; before it, `Raster.Draw.dropShadow` (raster only, blurred)
  * C1 (a shifted copy at an opacity, as a style)
  * S1 style sheet (Lecture theme); built (C1): `picture-range-fills` (top row, last)
  * choice only
*
  * Blurred shadows and circular glow
  * Shadows Library, Shadows for Special Paths and Nodes (circular glow and circular drop shadow,
    made with fadings); blurred shadows are not in the TikZ manual (the package pgf-blur: name not
    confirmed)
  * partial: Gaussian blur in the rasterizer only
  * not supported this round: needs a filter in SVG, which the inert check refuses
  * none
  * none
:::

## Intersections, Through, Angles
%%%
tag := "range-table-1-1-13-intersections-through-angles"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Intersection of two lines
  * Specifying Coordinates, Coordinates at Intersections
  * present: built in C1; before it, `Exact.Algebraic` constructions
  * C1 (`Picture.Intersect`), F1
  * G-05 Desargues; built (C1): `picture-range-paths` (row 2, cell 7)
  * exact in any field
*
  * Intersection of a line and a circle, and of two circles
  * Specifying Coordinates, Intersections of Arbitrary Paths (`intersections` library)
  * present: `lineCircle`, `circleCircle` with `Meeting` (two, tangent, apart, undecided,
    degenerate); the points are enclosures
  * F1
  * G-07 Pentagon construction
  * exact in a field that holds the square root; else an enclosure, and the fifth standing; a
    tangency is decided only on exact data
*
  * Intersections of arbitrary paths (curves)
  * Specifying Coordinates, Intersections of Arbitrary Paths (`intersections` library)
  * present: built in C1
  * C1 (`Picture.Intersect`, floating)
  * G-12 Contours with gradient; built (C1): the check "intersect: a line and a cubic curve, which
    the exact operation does not give" of `PILeanTest.PictureRender`
  * floating: no theorem states the points
*
  * Choose and name the first, second, or all intersections
  * Specifying Coordinates, Intersections of Arbitrary Paths (`name intersections`, `sort by`)
  * present: built in C1; before it, `Meeting.two` gives an ordered pair
  * C1
  * G-07 Pentagon construction; built (C1): `picture-lens` (the first meeting point of the two
    circles)
  * exact for lines and circles: the order is fixed by the data
*
  * Circle through a point
  * Through Library
  * absent as a helper
  * F1
  * G-02 Nine-point circle
  * exact: center and the point; the radius: exact squared
*
  * Angle mark with a label
  * Angle Library
  * partial: `Plane.angleMark` (by floating angles); its label is placed by hand (`Item.labelFor`
    serves point items only)
  * F1 (marks that the data must satisfy)
  * G-03 Inscribed angle
  * exact: the three points; decidable: equal-angle and right-angle marks are checked on the data
*
  * Right-angle mark
  * Angle Library (`right angle` pic)
  * absent as a separate mark
  * F1
  * G-01 Pythagoras
  * decidable: the mark is allowed only when the dot product is zero
:::

## Shape Libraries
%%%
tag := "range-table-1-1-14-shape-libraries"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Diamond, trapezium, semicircle, isosceles triangle, kite, dart
  * Shape Library, Geometric Shapes
  * absent
  * F5
  * Charts page (shape chart)
  * position only; choice only for the shape
*
  * Regular polygon and star
  * Shape Library, Geometric Shapes
  * partial: `Plane.regularPolygon` as an item, not a node shape
  * F5
  * G-41 Petri net
  * position only
*
  * Circular sector and cylinder
  * Shape Library, Geometric Shapes
  * absent
  * F5
  * Charts page (shape chart)
  * position only
*
  * Rounded rectangle and chamfered rectangle
  * Shape Library, Miscellaneous Shapes
  * partial: built in C1, in part; before it, `NodeShape.round`
  * C1 (rounded), F5 (chamfered)
  * G-38 Markov chain; built (C1): `picture-range-fills` (second row: rounded); the chamfered
    rectangle is not built in C1
  * position only
*
  * Cross out and strike out
  * Shape Library, Miscellaneous Shapes
  * absent
  * F5
  * G-21 Hockey-stick identity
  * position only
*
  * Rectangle split, circle split, circle solidus, ellipse split
  * Shape Library, Shapes with Multiple Text Parts
  * absent
  * F5
  * G-22 Stern-Brocot tree
  * position only
*
  * Single arrow, double arrow, arrow box
  * Shape Library, Arrow Shapes
  * absent
  * F5
  * Charts page (shape chart)
  * position only
*
  * Rectangle, ellipse and cloud callouts
  * Shape Library, Callout Shapes
  * absent
  * F5
  * R-21 Opening
  * position only
*
  * Cloud, signal, tape
  * Shape Library, Symbol Shapes
  * absent
  * F5
  * Charts page (shape chart)
  * position only
*
  * Forbidden signs, magnifying glass, starburst, magnetic tape
  * Shape Library, Symbol Shapes
  * absent
  * not supported this round: pictograms with no use in mathematical pictures; starburst is random
  * none
  * none
*
  * Logic gate shapes and circuit symbols
  * Shape Library; Circuit Libraries
  * absent
  * not supported this round: circuit packages are out of scope
  * none
  * none
*
  * New shapes declared by the user
  * basic layer, Nodes and Shapes: Declaring New Shapes
  * present: built in C1
  * C1 (a shape is data: its outline and its named anchors in fractions of the box, with offsets in
    points)
  * Charts page (shape chart); built (C1): the check "range: a node shape that the picture defines
    has its outline and its anchor" of `PILeanTest.PictureRender`
  * position only
:::

## Trees, Graphs, Graph Drawing
%%%
tag := "range-table-1-1-15-trees-graphs-graph-drawing"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Tree from parent and child data
  * Making Trees Grow
  * present: `Diagram.Forest`, `BinTree`, `Graph.treeLayout`
  * R5, F5
  * G-22 Stern-Brocot tree; built (R2): `diagram-tree`, `diagram-binary-tree`
  * exact: the parent links, and every position for nodes of one size (the tidy layout over the
    rationals); with measured boxes: position only
*
  * Growth direction, level and sibling distance
  * Making Trees Grow, Placing Child Nodes: Default Growth Function
  * partial: direction in `LayeredOptions`; fixed distances in `Forest`
  * F5
  * G-22 Stern-Brocot tree
  * exact
*
  * Edge from the parent: straight, fork, or a custom path
  * Making Trees Grow, Edges From the Parent Node; Tree Library, Edges From Parent
  * partial: straight edges
  * F5
  * G-22 Stern-Brocot tree
  * exact: the edge's ends; choice only for its kind
*
  * Missing children and labels on tree edges
  * Making Trees Grow, Placing Child Nodes: Missing Children
  * partial: `BinTree` keeps the side of a lone child
  * F5
  * G-22 Stern-Brocot tree
  * exact
*
  * Trees that grow on a circle
  * Tree Library, Growth Functions (`grow cyclic`, `clockwise from`)
  * absent
  * F5
  * G-18 Free group Cayley graph
  * exact for turns that the field holds; else floating
*
  * Graph from lists of nodes and edges
  * Specifying Graphs
  * present: `Graph.ofPairs`, `ofNames`, `ofLabelled`, `FinGraph`
  * R3
  * G-20 Fano plane; built (R3): `Graph.at` in `PILeanTest/PanelGraphs.lean`
  * exact: nodes and edges are the relation, and each node is at its point
*
  * Graph given in a text syntax (the `graph` path command)
  * Specifying Graphs, Syntax of the Graph Path Command
  * absent (a bounded DOT reader exists)
  * not supported this round: no TikZ syntax
  * none
  * none
*
  * Standard graphs: complete, cycle, path, grid, bipartite
  * Specifying Graphs, Reference: Predefined Elements
  * partial: built by hand; Petersen graph in `pilean-mathlib`
  * X2 (graph families explorer)
  * X-01 Graph families
  * exact: the edges are those of the Mathlib graph
*
  * Layered layout
  * Graph Drawing, Layered Layouts; Edge Routing
  * present: `PILean.Graph.Layered` (splines, orthogonal, bundled)
  * R3
  * G-38 Markov chain; built (R3): `Graph.layered` in `PILeanTest/PanelGraphs.lean`
  * decidable: one route for each edge, layering proved; coordinates: tested only
*
  * Tree layout
  * Graph Drawing, Layouts: Trees
  * present: `Graph.treeLayout`, `Diagram.tidy`
  * R3, R5
  * G-22 Stern-Brocot tree
  * exact for `Diagram.tidy`; tested only for `Graph.treeLayout`
*
  * Force-based layout
  * Graph Drawing, Force-Based Methods
  * present: `Graph.stressPlaces` (stress majorization in integer arithmetic, on a dyadic grid)
  * F4
  * G-20 Fano plane (variant); built (F4): `PILeanTest/PanelGraphs.lean`
  * exact: the positions, written into the figure as rational data; decidable for a small graph:
    that the layout gives them; that they are a good layout: not stated
*
  * Planar layout
  * Graph Drawing, the library `planar` in the sources of PGF (section of the manual: name not
    confirmed)
  * present: `Graph.planarPlaces?` (barycentres of the faces), `Graph.barycentres?` for a given
    outer polygon
  * F4
  * X-01 Graph families; built (F4): `PILeanTest/PanelGraphs.lean`
  * decidable: the straight edges do not cross (`Graph.NoCrossing`), and proved of every drawing
    that `planarPlaces?` gives; that a graph without one is not planar: not stated
*
  * Circular layout
  * Graph Drawing, Circular Layouts
  * present: `Graph.circularLayout`, `Layout.circular` (exact)
  * R3
  * G-35 Times table on a circle
  * exact for `Layout.circular`: its positions are rational data
*
  * Phylogenetic tree layout
  * Graph Drawing, Phylogenetic Trees
  * absent
  * not supported this round: a biology layout with no Lean object behind it
  * none
  * none
*
  * Clusters and nested graphs
  * Graph Drawing, Using Graph Drawing in TikZ: sublayouts
  * present: `Graph.Cluster`, `Graph.Compound`, `Nested`
  * R3
  * gallery: compiler modules graph
  * tested only
*
  * Connected components laid out apart and packed
  * Graph Drawing, Using Graph Drawing in TikZ: Packing of Connected Components
  * present: `Graph.layoutPacked` (`PILean.Graph.Pack`)
  * R3
  * gallery: compiler modules graph
  * tested only
*
  * Edge labels, parallel edges and self-loops in a layout
  * Graph Drawing, Using Graph Drawing in TikZ
  * present: `Graph.Edge.label`, side-by-side parallel edges, loops
  * R3, F4
  * G-38 Markov chain; built (F4): bends, loops and labels of `Graph.at` in
    `PILeanTest/PanelGraphs.lean`
  * exact: the edge list; position only for labels
:::

## Plots, Data Visualization, Spy, Animations, Outputs
%%%
tag := "range-table-1-1-16-plots-data-visualization-spy-animations-outputs"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Plot handlers: sharp, smooth, constant, jump, comb, bar, gapped, marks only
  * Plots of Functions; Plot Handler Library
  * partial: line, step (`pre`, `post`, `mid`), bars, scatter; no smooth and no comb
  * F2b
  * Table 2
  * see Table 2
*
  * Plot marks
  * Plot Mark Library
  * partial: `MarkerShape` (dot, ring, square, diamond, cross)
  * F2a
  * Table 2
  * choice only
*
  * Data visualization system (axes, visualizers, style sheets, legends)
  * Data Visualization
  * present: `Axes.plot` in the picture core; `Plot.Figure` with its own renderer
  * R4, F2a, F2b (one plot model, no second system)
  * Table 2
  * see Table 2
*
  * Magnified part of a picture
  * Spy Library: Magnifying Parts of Pictures
  * present: built in A7b
  * A7b (zoomed inset; a scope drawn again under a scale and a clip)
  * R-20 ZoomedInset; built (A7b): `Picture.lenses`; `zoomedInset`, `fifths`; the lengths of marks
    on the page are kept, or magnified by `Inset.magnifyMarks`; in the web file a second view with
    its own animated camera
  * exact: the region and the scale as data
*
  * Animated attributes in SVG output
  * Animations
  * present: built in A0 and A2; before it, `Anim.Animation`, `Plane.Motion` (SMIL, no script)
  * A0, A2 (one scene model)
  * Table 6; built (A0): `Scene.at`, the scene model that the writers read; built (A2): `Scene.web`,
    one animated SVG file (`Scene/Web.lean`, checks of `PILeanTest/SceneWeb.lean`), insets, trails
    and changing numbers included (`PILeanTest/SceneWebCamera.lean`)
  * see Table 6
*
  * Three-dimensional drawing and perspective
  * Three Dimensional Drawing Library; Three Point Perspective Drawing Library
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * Output as SVG
  * Supported Formats
  * present: `PILean.Svg`, inert check
  * kept (C1, R1 to R4)
  * every example; built (C1): every picture file
  * tested only
*
  * Output as PDF, one page
  * Supported Formats
  * present: `PILean.Pdf`
  * kept (C1)
  * every example; built (C1): every picture file
  * tested only
*
  * Output as PDF, several pages
  * Supported Formats
  * present: `Pdf.ofSheets`
  * A8
  * P-05 FrameExactVideo (slides); built (A8): `Scene.toSlides` (check "the slides are one page for
    each pause point")
  * tested only
*
  * Output as PNG, with a pixel scale for dense screens
  * Supported Formats (through conversion)
  * present: built in C1; before it, `Shape.toPng` at a size; no scale option
  * C1 (`pngScale`, default 2)
  * every example; built (C1): every picture file; the check "bounds: an image over the limit of
    pixels is an error, and the size of an image is whole" of `PILeanTest.PictureRender`
  * tested only
*
  * PostScript, EPS and DVI output
  * Supported Formats
  * absent
  * not supported this round: no present use; PDF and SVG cover papers and the web
  * none
  * none
*
  * Pictures built once and reused (externalization)
  * Externalization Library
  * present: `PILean.Trust.build`, `pilean-build` with a manifest
  * kept (T1)
  * every recorded example
  * tested only: the record names the declaration and the fingerprint identifies the drawing; the
    audit checks both again; no theorem states them
*
  * Semantic annotations in the output
  * Resource Description Framework Library
  * present: `Canvas.ShapeInfo` (title, description, class, id, Lean declaration), source records
  * kept (C1, T1)
  * every recorded example; built (C1): the `title` element of every SVG picture file
  * tested only: the build writes the record, and the audit checks it again
*
  * Raster image inside a vector picture
  * Nodes (included graphics); basic layer, Declaring and Using Images
  * partial: built in C1, in part; before it, the PDF writer embeds rasters; the SVG inert check
    refuses them
  * C1 (`Elem.raster`)
  * G-13 Phase portrait; R-04 RasterGradient; built (C1): the check "raster: runs of one color are
    one cell, and a clear pixel is not drawn" of `PILeanTest.PictureRender` (cells of the vector
    canvas)
  * illustration: the raster; exact: its frame
*
  * Mind maps, calendars, paper folding, entity-relationship diagrams
  * Mindmap Drawing Library; Calendar Library; Paper-Folding Diagrams Library; Entity-Relationship
    Diagram Drawing Library
  * absent
  * not supported this round: not mathematical pictures
  * none
  * none
*
  * Petri nets
  * Petri-Net Drawing Library
  * absent
  * F5 (node shapes and tokens; no separate kind)
  * G-41 Petri net
  * exact: places, transitions, arcs and token counts as data
*
  * Automata
  * Automata Drawing Library
  * present: `Logic.Automaton`
  * F3
  * G-39 DFA; built (F3): `picture-logic-machines`, `picture-logic-silent-moves`
  * exact: states, start, accepting set and transitions are the automaton
*
  * Lindenmayer systems and turtle graphics
  * Lindenmayer System Drawing Library; Turtle Graphics Library
  * absent
  * F3
  * manual: Koch curve
  * exact: every vertex, for turns in the field
:::

# Table 2: pgfplots
%%%
tag := "range-table-2-pgfplots"
%%%

The references are the names of sections of the pgfplots manual. For a plot, exact data are data
that come from Lean as rational numbers or integers. A plot of a floating-point function is an
illustration in each row.

## Axes
%%%
tag := "range-table-2-2-1-axes"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Linear axis in a box
  * Axis Descriptions; The Axis Environments
  * present: `Plot.Axis`, `Panel`
  * R4
  * G-10 Fourier partial sums
  * exact: the data points; the scale to the page: tested only
*
  * Axis lines through the origin with arrow tips (school axes)
  * Axis Descriptions, Axis Lines; Moving Axis Lines
  * present: `Axis.place := .origin`, `Axis.tip`
  * F2a
  * G-08 Tangent and secant
  * choice only for the axis style; exact: the data
*
  * Logarithmic axes: x, y, or both
  * The Axis Environments (`semilogxaxis`, `semilogyaxis`, `loglogaxis`)
  * present: `ScaleKind.log`
  * R4
  * gallery: logarithmic plot
  * exact: the data; the logarithm for the page position: tested only
*
  * Equal units on both axes
  * Scaling Options (`axis equal`)
  * present: `Panel.equalAspect`
  * R4
  * G-14 Polar curves
  * choice only
*
  * Fixed domain and automatic limits widened to ticks
  * Specifying the Plotted Range
  * present: `Axis.domain`, `includeZero`
  * R4
  * G-36 Normal density
  * exact: the domain as data
*
  * Symbolic (category) coordinates
  * Symbolic Coordinates and User Transformations
  * present: `Axis.names`; categories of `Series.bars`
  * F2a
  * G-38 Markov chain (stationary bars)
  * exact: the category list
*
  * Second y axis on the right
  * Axis Descriptions, Two Ordinates (y-axis) or Multiple Axes
  * present: `Axes.y2`
  * F2a
  * Table 2 sample: two scales
  * exact: the data of each axis
*
  * Polar axis
  * Related Libraries, Polar Axes
  * absent
  * F2b
  * G-14 Polar curves
  * exact: the data in polar form when radius and turn are rational; the page point: floating
*
  * Ternary diagram
  * Related Libraries, Ternary Diagrams
  * absent
  * not supported this round: a diagram of chemistry and materials science, with its own axis system
  * none
  * none
*
  * Smith chart
  * Related Libraries, Smith Charts
  * absent
  * not supported this round: an engineering chart, with its own axis system
  * none
  * none
*
  * Three-dimensional axis
  * Three Dimensional Plot Types; 3D Axis Configuration
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * Dates as input coordinates
  * Related Libraries, Dates as Input Coordinates
  * absent
  * not supported this round: no use in mathematical pictures
  * none
  * none
*
  * Units on axis labels
  * Related Libraries, Units in Labels
  * absent
  * not supported this round: a label is LaTeX text; the author writes the unit
  * none
  * none
*
  * Reversed axis and axis direction
  * Scaling Options (`x dir`, `y dir`)
  * present: `Axis.reversed`
  * F2a
  * Table 2 sample: two scales
  * choice only
*
  * Axis discontinuity mark
  * Axis Descriptions, Axis Discontinuities
  * absent
  * not supported this round: a broken axis hides scale; a log axis or a second panel is used
  * none
  * none
*
  * Width and height of a plot
  * The Picture's Size: Bounding Box and Clipping; Scaling Options
  * present: `Figure.width`, `Figure.height`
  * R4
  * every plot
  * tested only
*
  * Order of the axis lines, the grid and the plots (layers)
  * Layers
  * present: `Elem.onLayer` on every series
  * F2a
  * Table 2 sample: horizontal bars
  * choice only
:::

## Plot Kinds
%%%
tag := "range-table-2-2-2-plot-kinds"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Line plot of data
  * Two Dimensional Plot Types, Linear Plots
  * present: `Series.line`, `Plot.Exact.ofSamples`
  * R4
  * G-10 Fourier partial sums
  * exact: the points
*
  * Function plot, sampled
  * Two Dimensional Plot Types, Linear Plots; The `\addplot` Command: Computing Coordinates with
    Mathematical Expressions
  * present: `Series.function` (adaptive, floating), `Plot.Exact.ofExact` (rational)
  * R4
  * G-08 Tangent and secant
  * exact on a stated rational grid for a rational function; illustration for a floating function
*
  * Function plot with a bound over the real numbers
  * not in pgfplots (PILean's own)
  * present: `CertifiedPlot` in `pilean-mathlib` (exp, cos, log, arctan, square root, sine)
  * X1 (kept, re-based)
  * X-09 Bernstein approximation
  * exact: the vertices; proved: the polyline is vertically within a stated bound of the real
    function over the whole interval
*
  * Smooth curve through data points
  * Two Dimensional Plot Types, Smooth Plots
  * absent
  * F2b (cubic segments with rational control points)
  * G-36 Normal density
  * exact: the data points and the control points; that the curve is the function: not stated
*
  * Constant (step) plots
  * Two Dimensional Plot Types, Constant Plots
  * present: `Series.step`
  * R4
  * gallery: step plot
  * exact: the points
*
  * Bar plots, grouped and stacked
  * Two Dimensional Plot Types, Bar Plots; Stacked Plots: Stacked Bar Plots and Nodes Near Coords
  * present: `Series.bars`
  * R4
  * G-38 Markov chain (stationary bars)
  * exact: the values
*
  * Horizontal bars
  * Two Dimensional Plot Types, Bar Plots (`xbar`)
  * absent
  * F2b
  * Table 2 sample: horizontal bars
  * exact: the values
*
  * Histogram
  * Two Dimensional Plot Types, Histograms; Related Libraries, Statistics: Histograms
  * present: `Series.histogram`, `histogramBins` (floating)
  * R4, F2b (exact bins for rational data)
  * G-36 Normal density (variant)
  * decidable: the count of each bin for rational data and rational edges
*
  * Comb (stem) plots
  * Two Dimensional Plot Types, Comb Plots
  * absent
  * F2b
  * X-06 Sums of two squares (count plot)
  * exact: the points
*
  * Scatter plot
  * Two Dimensional Plot Types, Scatter Plots
  * present: `Series.scatter`, `scatterOfSamples`
  * R4
  * gallery: scatter plot
  * exact: the points
*
  * Scatter with color or size from a third value
  * Providing Color Data – Point Meta
  * absent
  * F2b
  * G-12 Contours with gradient (variant)
  * exact: the third value; choice only for its color
*
  * Area under a curve
  * Two Dimensional Plot Types, Area Plots; Closing Plots
  * present: `Series.area`
  * R4
  * G-36 Normal density
  * exact: the boundary points
*
  * Stacked areas and stacked lines
  * Two Dimensional Plot Types, Stacked Plots
  * absent
  * F2b
  * Table 2 sample: stacked areas
  * exact: the values and their partial sums
*
  * Fill between two curves
  * Related Libraries, Fill between; Area Plots: Filling Under/Between Named Plots
  * partial: `Series.band` between two arrays on shared abscissas
  * F2b (between any two series, with segments split at crossings)
  * X-10 Riemann sums; G-09 Epsilon-delta
  * exact: both boundaries; the crossing points: exact for piecewise-linear rational data
*
  * Error bars
  * Error Bars
  * present: `Series.errorBars`
  * R4
  * gallery: error bars
  * exact: the points and the two errors
*
  * Parametric curve
  * Three Dimensional Plot Types, Parameterized Plots (used in two dimensions); The `\addplot`
    Command: Computing Coordinates with Mathematical Expressions
  * absent as a series kind (a line through computed points works)
  * F2b
  * G-14 Polar curves (variant)
  * exact on a rational parameter grid for a rational map; else illustration
*
  * Polar plot in a Cartesian or polar axis
  * Two Dimensional Plot Types, Polar Coordinates / Polar Axes
  * absent
  * F2b
  * G-14 Polar curves
  * exact on the grid when the map is rational; else illustration
*
  * Vector (quiver) plot
  * Two Dimensional Plot Types, Quiver Plots (Arrows)
  * absent
  * F2b
  * G-12 Contours with gradient
  * exact: the base point and the vector of each arrow on a rational grid; the drawn length after
    scaling: choice only
*
  * Slope field
  * not a pgfplots plot type (done with quiver)
  * absent
  * F2b
  * G-11 Slope field
  * exact: the slope at each grid point for a rational right-hand side
*
  * Contour lines of a function of two variables
  * Three Dimensional Plot Types, Contour Plots
  * absent
  * F2b (marching squares, exact signs)
  * G-12 Contours with gradient
  * decidable: the signs at the corners of each cell, and so which edges of the cell the drawn
    contour crosses; that the level set of the real function is there: not stated; the curve inside
    a cell: illustration
*
  * Contour lines certified by ball arithmetic
  * not in pgfplots
  * absent
  * not supported this round
  * none
  * none
*
  * Filled contours
  * Three Dimensional Plot Types, Filled Contour Plots
  * absent
  * F2b
  * G-12 Contours with gradient (variant)
  * decidable: the level class of each grid value; the region outlines: illustration
*
  * Heat map (matrix plot)
  * Two Dimensional Plot Types, Image (Matrix) Plots
  * absent (`CellPlot` marks cells in two classes)
  * F2b
  * X-03 Pascal mod 2 (variant with residues mod 5)
  * exact: the value of each cell; choice only for its color
*
  * Color maps
  * Markers, Linestyles, (Background) Colors and Colormaps: Color Maps; Related Libraries, Colormaps
  * absent (domain coloring has a fixed OKLCH map)
  * F2b, S1 (own maps, light and dark)
  * G-13 Phase portrait
  * choice only
*
  * Color bar
  * Axis Descriptions, Color Bars
  * absent
  * F2b
  * G-12 Contours with gradient
  * choice only: the map; exact: the tick values
*
  * ColorBrewer palettes
  * Related Libraries, ColorBrewer
  * absent
  * not supported this round: the themes of S1 give the palettes; a third-party palette needs its
    own license record
  * none
  * none
*
  * Line colored by a value (1D mesh)
  * Two Dimensional Plot Types, 1D Colored Mesh Plots
  * absent
  * F2b (one flat color for each segment)
  * Table 2 sample: colored curve
  * exact: the value of each segment
*
  * Patch plots (triangle meshes, with shading)
  * Two Dimensional Plot Types, Patch Plots; Related Libraries, Patchplots Library
  * absent
  * not supported this round: interpolated shading needs mesh gradients that SVG lacks; flat
    triangles are a simplicial complex of F3
  * none
  * none
*
  * Surface and mesh plots
  * Three Dimensional Plot Types, Surface Plots, Mesh Plots
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * Interrupted plots (gaps at missing or unbounded values)
  * Two Dimensional Plot Types, Interrupted Plots
  * present: non-finite values break a line; jumps break a function curve
  * R4
  * gallery: function with poles
  * exact: which points are present
*
  * Box plots
  * Two Dimensional Plot Types, Box Plots; Related Libraries, Statistics: Box Plots
  * absent
  * F2b
  * Table 2 sample: box plots
  * decidable: median and quartiles of rational data by a stated rule
*
  * Regression line fitted to data
  * Fitting Lines – Regression
  * absent
  * F2b (least squares over the rationals; open question 4)
  * Table 2 sample: regression line
  * decidable: slope and intercept are the least-squares values of the rational data
*
  * A raster image as the source of a plot, placed in axis coordinates
  * The `\addplot` Command: Using External Graphics as Plot Sources
  * absent
  * F2b (the raster mechanism of phase coloring)
  * G-13 Phase portrait
  * illustration: the raster; exact: its frame in data coordinates
*
  * Phase (domain) coloring of a complex function
  * not in pgfplots
  * present: `Raster.DomainColouring` (illustration, PNG and PDF)
  * F2b (raster inside a vector picture, zeros and poles overlaid)
  * G-13 Phase portrait
  * illustration: the raster; exact: the overlaid zeros and poles with multiplicities
    (`RationalPlot.Verified`)
*
  * Plots of sequences with exact points
  * not in pgfplots (PILean's own)
  * present: `Diagram.SeqPlot`
  * R5
  * X-06 Sums of two squares; built (R2): `diagram-totient`
  * exact: every point
*
  * Tieline plots
  * Two Dimensional Plot Types, Tieline Plots
  * absent
  * not supported this round: belongs to ternary diagrams
  * none
  * none
:::

## Ticks, Grids, Legends, Annotations, Layout
%%%
tag := "range-table-2-2-3-ticks-grids-legends-annotations-layout"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Automatic ticks and minor ticks
  * Tick Options
  * present: `niceTicks`, `minorValues`, `logTicks`
  * R4
  * every plot
  * decidable: the integer multipliers of the step (proved ascending, each once, inside the range);
    the tick values as floating numbers: tested only
*
  * Ticks at given positions with given labels
  * Tick Options, Tick Coordinates and Label Texts (`xtick`, `xticklabels`)
  * present: `Axis.ticks`
  * F2a
  * G-36 Normal density
  * exact: the tick positions; position only for the labels
*
  * Tick labels in multiples of pi and as fractions
  * Tick Options; Number Formatting Options
  * present: `Axis.pi`, `ratText`
  * F2a with C2 (labels are LaTeX)
  * R-14 SineCosinePlot
  * position only; the tick is exact on an axis that counts in units of pi
*
  * Tick label number formats, powers of ten
  * Number Formatting Options; Tick Options, Tick Scaling – Common Factors In Ticks
  * present: `formatTick`, `timesPow10`
  * R4
  * gallery: large values
  * tested only
*
  * Grid lines, major and minor
  * Grid Options
  * present: grid of a panel
  * R4
  * every plot
  * choice only
*
  * Axis labels and title
  * Axis Descriptions, Labels
  * present: `Axis.label`, `Panel.title`, `Figure.title`
  * R4, C2
  * every plot
  * position only
*
  * Legend
  * Axis Descriptions, Legends
  * present: one wrapped row above the panels
  * R4
  * G-10 Fourier partial sums
  * exact: the legend entries are the series labels; position only
*
  * Legend inside the plot area or at a chosen place
  * Axis Descriptions, Legends; Legend Appearance (`legend pos`, `legend style`); Legends Outside Of
    an Axis
  * present: `legend` and `legendAt` of `Axes.plot`, inside the plot
  * F2a
  * G-10 Fourier partial sums
  * position only
*
  * Direct labels at curves
  * Custom Annotations, Placing Nodes on Coordinates of a Plot
  * present: `Elem.label` and `beside` in the body of `Axes.plot`
  * F2a
  * G-08 Tangent and secant
  * position only
*
  * Nodes near coordinates (values printed at points)
  * Two Dimensional Plot Types, Scatter Plots (`nodes near coords`); Stacked Bar Plots and Nodes
    Near Coords
  * present: `valuesAt`
  * F2a
  * Table 2 sample: horizontal bars
  * exact: the text of each label is the stated format of the datum; position only
*
  * Lines, bands and points as annotations
  * Custom Annotations
  * present: `Annotation.hline`, `vline`, `hband`, `vband`, `point`
  * R4
  * G-09 Epsilon-delta
  * exact: the annotated values
*
  * Free drawing in axis coordinates
  * Custom Annotations, Accessing Axis Coordinates in Graphical Elements
  * present: every element in the body of `Axes.plot`
  * F2a (a panel is a scope of the picture core)
  * G-08 Tangent and secant
  * exact in data coordinates
*
  * Several panels in a grid, shared axes
  * Related Libraries, Grouping plots
  * present: `Figure.columns`, `shareX`, `shareY`
  * R4
  * gallery: panels
  * exact: the data of each panel
*
  * Markers: kinds, sizes, repeat and phase
  * Markers, Linestyles, (Background) Colors and Colormaps: Markers
  * partial: `MarkerShape` (5 kinds), markers on lines
  * F2a
  * Table 2 sample: markers
  * choice only
*
  * Cycle lists of line styles and colors
  * Markers, Linestyles, (Background) Colors and Colormaps: Cycle Lists
  * present: `Style.seriesColor` (palette and dash by index)
  * S1
  * S1 style sheet
  * choice only
*
  * Clipping of the plot to the axis box, soft clip
  * The Picture's Size: Bounding Box and Clipping (`clip`); Related Libraries, Decoration: Soft
    Clipping
  * present: plot area clip
  * R4
  * every plot
  * tested only
*
  * Filters that skip or change coordinates
  * Skipping Or Changing Coordinates – Filters
  * present: Lean functions on the data
  * kept (R4)
  * none needed
  * exact
*
  * Data read from a table file, or computed by an outside program
  * The `\addplot` Command: Reading Coordinates From Tables, Computing Coordinates with External
    Programs (shell); PGFplotsTable
  * absent
  * not supported this round: data are Lean values; a file reader adds an untrusted input path with
    no gain for proofs
  * none
  * none
*
  * Labeling checks
  * not in pgfplots (PILean's own)
  * present: `PILean.Plot.Check`
  * kept (R4)
  * every plot
  * tested only
*
  * Clickable plots
  * Related Libraries, Clickable Plots
  * absent (explorers give sliders and steps)
  * not supported this round as a PDF feature; pages use explorers
  * none
  * none
:::

# Table 3: tikz-cd
%%%
tag := "range-table-3-tikz-cd"
%%%

The references are the names of sections of the tikz-cd documentation, version 1.0. The names of the
arrow styles and of the options were compared with the source of that documentation and with the
code of the library.

## Grid and Cells
%%%
tag := "range-table-3-3-1-grid-and-cells"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Objects in a matrix of rows and columns
  * Getting started, Creating a diagram
  * present: `CDGrid`: rows and columns that size themselves; `CommDiagram`: objects at exact
    positions that the author gives
  * R5, F4 (grid helper)
  * G-31 Pullback square; built (F4): `pullback`, `snake`
  * exact: the row and column of each object
*
  * Empty cells
  * Getting started, Creating a diagram
  * present: positions are free
  * R5
  * G-30 Commutative cube; built (F4): `pullback`
  * exact
*
  * Cells typeset as mathematics
  * Getting started, Creating a diagram; General options (`math mode`)
  * partial: built in C2 and F4, in part; the rules of tikz-cd's cells in R5
  * C2, R5
  * G-31 Pullback square; built (F4): `pullback`
  * position only
*
  * Cell size from the content (measured boxes)
  * Getting started, Creating a diagram
  * present: `CDGrid`, with an estimate of the sizes that the kernel computes, or with the measured
    ones (`CDGrid.measured`)
  * R5 (measured boxes replace `labelHalf`)
  * G-30 Commutative cube; built (F4): `pullback`; `CDGrid.measured` takes the measured sizes
  * position only: arrows end at the box for every measure
*
  * Cell shape whose center anchor is on the math axis, so that horizontal arrows are level
  * Additional goodies, The `asymmetrical rectangle` shape (`center yshift`)
  * present: arrows aim at the exact centers of the objects
  * R5
  * G-31 Pullback square; built (F4): `snake`
  * position only
:::

## Arrows and their Styles
%%%
tag := "range-table-3-3-2-arrows-and-their-styles"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Arrow by direction letters or by target cell
  * Getting started, Inserting arrows (direction letters); Absolute placement of arrows (`from`,
    `to`)
  * present: `CDArrow` source and target by index
  * R5, F4
  * G-31 Pullback square; built (F4): `pullback`, `CDGrid.drawnArrows_panel`
  * exact: source and target of every arrow, in order
*
  * Plain arrow (`rightarrow`, `leftarrow`, `to head`)
  * Getting started, Changing arrow tips: Basic arrows
  * present: `ArrowStyle.plain`
  * R5
  * G-31 Pullback square; built (F4): chart, "plain"
  * exact: the style of each arrow as data
*
  * Two-sided arrow (`leftrightarrow`)
  * Getting started, Changing arrow tips: Basic arrows
  * present: `CDStyle.source`, a head at the start
  * R5
  * G-17 Galois correspondence; built (F4): chart, "both ends"
  * exact: the style
*
  * Line without a head (`dash`, `no head`)
  * Getting started, Changing arrow tips: Non-arrows
  * present: `ArrowStyle.line`
  * R5
  * G-17 Galois correspondence; built (F4): chart, "equality"; `CDStyle.line`
  * exact: the style
*
  * Without a tail mark (`no tail`)
  * Getting started, Changing arrow tips: Non-arrows
  * present: the default
  * R5
  * built (F4): chart, "plain"
  * exact: the style
*
  * Monomorphism (`tail`, `rightarrowtail`, `leftarrowtail`)
  * Getting started, Changing arrow tips: Arrows with tail
  * present: `ArrowStyle.mono`
  * R5
  * X-11 Snake lemma; built (F4): chart, "mono"
  * exact: the style
*
  * Epimorphism (`two heads`, `twoheadrightarrow`, `twoheadleftarrow`)
  * Getting started, Changing arrow tips: Two-headed arrows
  * present: `ArrowStyle.epi`
  * R5
  * X-11 Snake lemma; built (F4): chart, "epi"
  * exact: the style
*
  * Inclusion (`hook`, `hook'`, `hookrightarrow`, `hookleftarrow`)
  * Getting started, Changing arrow tips: Arrows with hook
  * present: `CDStyle.inclusion`, a hook on either side
  * R5
  * G-17 Galois correspondence; built (F4): chart, "inclusion", "hook right"
  * exact: the style and the side
*
  * Maps-to (`maps to`, `mapsto`, `mapsfrom`)
  * Getting started, Changing arrow tips: Arrows from bar
  * present: `ArrowStyle.mapsTo`
  * R5
  * G-31 Pullback square (element chase); built (F4): chart, "maps to"
  * exact: the style
*
  * Double-shaft maps-to (`Mapsto`, `Mapsfrom`)
  * Getting started, Changing arrow tips: Arrows from bar
  * present: `CDStyle` with a double shaft and a bar
  * R5
  * Charts page (arrow chart); built (F4): chart, "double maps to"
  * exact: the style
*
  * Harpoons (`harpoon`, `harpoon'`, `rightharpoonup`, `rightharpoondown`, `leftharpoonup`,
    `leftharpoondown`)
  * Getting started, Changing arrow tips: Harpoons
  * present: `CDEnd.harpoon`, on either side
  * R5 (half tips of C1)
  * Charts page (arrow chart); built (F4): chart, "harpoon", "harpoon right", "two harpoons"
  * exact: the style and the side
*
  * Dashed (`dashed`, `dashrightarrow`, `dashleftarrow`)
  * Getting started, Changing arrow tips: Dashed arrows
  * present: `ArrowStyle.dashed`
  * R5
  * G-31 Pullback square; built (F4): chart, "double dashed", "mono, epi, dashed"
  * exact: the style
*
  * Dotted
  * Controlling the appearance of diagrams (TikZ key `dotted`)
  * present: `CDStyle.dash`
  * R5
  * G-30 Commutative cube; built (F4): chart, "dotted"
  * exact: the style
*
  * Squiggly (`squiggly`, `rightsquigarrow`, `leftsquigarrow`, `leftrightsquigarrow`)
  * Getting started, Changing arrow tips: Squiggly arrows
  * present: `CDStyle.squiggly`
  * R5 (snake decoration of C1)
  * G-33 2-cells and pasting; built (F4): chart, "squiggly", "double squiggly"
  * exact: the style; the wave outline: illustration
*
  * Double arrow (`Rightarrow`, `Leftarrow`, `Leftrightarrow`)
  * Getting started, Changing arrow tips: Basic arrows
  * present: `CDShaft.double`
  * R5
  * G-33 2-cells and pasting; built (F4): chart, "implies", "iff"
  * exact: the style
*
  * Equality (`equal`; the code of the package also has `equals`, which its documentation does not
    list)
  * Getting started, Changing arrow tips: Non-arrows
  * present: `ArrowStyle.equality`
  * R5
  * G-32 Zig-zag identities (identity sides); built (F4): chart, "equality"
  * exact: the style
*
  * Triple arrow
  * not in tikz-cd: the package has no triple arrow (PILean's own)
  * present: `CDShaft.triple`
  * R5 (open question 4)
  * Charts page (arrow chart); built (F4): chart, "triple", "triple both"
  * exact: the style
*
  * Isomorphism mark on an arrow
  * Getting started, Inserting arrows (a label such as `\simeq`; not an arrow style of the package)
  * present: `ArrowStyle.iso`
  * R5
  * G-17 Galois correspondence; built (F4): `claims`: a label `\cong`, or the style of the data
  * exact: the style
*
  * Phantom arrow that carries only a label
  * Phantom arrows (`phantom`)
  * present: `CDStyle.phantom`
  * F4
  * G-31 Pullback square (corner mark by a phantom); built (F4): chart, "phantom"
  * exact: the label's two cells; position only
*
  * Arrow tips in the style of the math font, of Latin Modern, or of TikZ; tips made from font
    glyphs
  * Global options for arrows (`arrow style` with `Latin Modern`, `math font`, `tikz`); Additional
    goodies, Computer Modern arrow tips, Glyph arrow tips
  * partial: one tip design
  * C1, S1 (tip designs of the theme, drawn as outlines; no tip is taken from a font glyph)
  * S1 style sheet
  * choice only
*
  * Colored arrows and labels
  * Getting started, Inserting arrows (TikZ keys such as a color)
  * present: `CDStyle.ink`
  * R5
  * G-18 Free group Cayley graph; built (F4): chart, "accent"; the ink of a label is that of the
    text
  * exact: the color role as data
*
  * Several styles on one arrow (for example `tail`, `two heads` and `dashed` together)
  * Getting started, Changing arrow tips
  * present: `CDStyle`: ends, shaft, dash and path are separate
  * R5 (the style of an arrow becomes a set of marks: tail, head, shaft; open question 4)
  * X-11 Snake lemma; built (F4): chart, "mono, epi, dashed"
  * exact: the style as data
:::

## Labels
%%%
tag := "range-table-3-3-3-labels"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Label on the left of an arrow
  * Getting started, Inserting arrows (the quotes syntax)
  * present: `CDArrow.label`
  * R5, C2
  * G-31 Pullback square; built (F4): `square`
  * exact: the label text; position only
*
  * Label on the other side (`swap`, `'`)
  * Getting started, Inserting arrows (`'`); Options for labels (`swap`)
  * present: `swap`
  * R5
  * G-31 Pullback square; built (F4): `square`
  * exact: the side
*
  * Label on the arrow, over a gap (`description`)
  * Options for labels (`description`)
  * present: `CDLabel.side := .on`
  * R5
  * G-30 Commutative cube; built (F4): chart, "description", "bent triple, cut"; `cube`
  * exact: the kind; position only for the gap
*
  * Mark on the arrow without a gap (`marking`)
  * Options for labels (`marking`)
  * present: `CDLabel.side := .over`
  * R5
  * G-31 Pullback square (variant); built (F4): chart, "marking"
  * exact: the kind; position only
*
  * Position along the arrow (`pos`, `near start`, `near end`, `very near start`, `very near end`)
  * Controlling the appearance of diagrams (TikZ keys `pos`, `near start`, `near end`,
    `very near start`, `very near end`)
  * present: `CDLabel`, at a fraction of the arrow
  * R5
  * G-30 Commutative cube; built (F4): chart, "sloped"; `cells`
  * exact: the fraction on a straight arrow; on a bent arrow: the parameter of the curve
*
  * Several labels on one arrow
  * Getting started, Inserting arrows
  * present: `CDStyle.labels`
  * R5
  * G-33 2-cells and pasting; built (F4): chart, "sloped"
  * exact: the list of labels
*
  * Sloped labels
  * Controlling the appearance of diagrams (TikZ key `sloped`)
  * present: `CDLabel.sloped`
  * R5
  * G-17 Galois correspondence; built (F4): chart, "sloped"
  * illustration: the rotation
*
  * Labels typeset in script size mathematics
  * Options for labels (`every label`, `labels`)
  * partial: built in F4, in part; before it, label size from the style
  * C2, S1
  * G-31 Pullback square; built (F4): `CDOptions.labelSize`: a text size in points
  * choice only
:::

## Curved, Shifted, Parallel Arrows and 2-Cells
%%%
tag := "range-table-3-3-4-curved-shifted-parallel-arrows-and-2-cells"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Bent arrows (`bend left`, `bend right`, with an angle)
  * Controlling the appearance of diagrams (TikZ keys `bend left`, `bend right`); Advanced usage,
    Tweaking `to` paths
  * present: `CDArrow.bend`, in steps of one eighth of the length, drawn as a sampled quadratic
  * R5 (cubic arrows)
  * G-33 2-cells and pasting; built (F4): chart, "bent"
  * exact: the control points (the bend is a rational fraction of the chord)
*
  * Arrows with out and in angles and looseness
  * Controlling the appearance of diagrams (TikZ keys `out`, `in`); Advanced usage, Tweaking `to`
    paths
  * present: `CDPath.outIn`
  * R5, F4
  * G-31 Pullback square; built (F4): chart, "out and in", "loose"
  * exact: the control points when the field holds the two directions; else floating (angle unit:
    open question 1)
*
  * Loops (`loop`, `loop left`, `loop right`, `loop above`, `loop below`)
  * Controlling the appearance of diagrams (TikZ key `loop`); Advanced usage, Tweaking `to` paths
    (`loop right` and the like)
  * present: `CDPath.loop`, on each side
  * R5
  * G-39 DFA; built (F4): `loops`
  * exact: the object and the side of the loop; the size of the loop depends on the box of the
    label: position only
*
  * Shifted arrows (`shift left`, `shift right`, `xshift`, `yshift`)
  * Fine-tuning the placement of arrows (`shift left`, `shift right`, `shift`, `xshift`, `yshift`)
  * present: `CDStyle.shift`
  * R5
  * G-33 2-cells and pasting; built (F4): chart, "shifted"
  * exact: the shift as data
*
  * Parallel pairs and triples of arrows between two objects
  * Fine-tuning the placement of arrows (the shift idiom)
  * present: side by side by default
  * R5
  * G-32 Zig-zag identities (adjunction pair); built (F4): `loops`, `parallel_shifts`
  * exact
*
  * Anchors of an arrow's ends (`start anchor`, `end anchor`)
  * Fine-tuning the placement of arrows (`start anchor`, `end anchor`)
  * present: the anchors of `CDStyle`
  * F4
  * G-30 Commutative cube; built (F4): chart, "anchors"
  * position only
*
  * Shorten an arrow at its ends
  * Fine-tuning the placement of arrows (`shorten`; TikZ keys `shorten <`, `shorten >`)
  * present: `CDStyle.shorten`
  * R5 (stroke trim of C1)
  * G-33 2-cells and pasting; built (F4): chart, "shortened"
  * exact: the lengths as data
*
  * Arrow between the centers of cells (`between origins`)
  * not in the tikz-cd documentation: the TikZ matrix option `between origins` of `row sep` and
    `column sep` (Matrices and Alignment)
  * present: positions are centers
  * R5
  * G-30 Commutative cube; built (F4): `pullback_layout`: `CDGrid.origins`
  * exact
*
  * 2-cells between arrows
  * Absolute placement of arrows (arrows between named label nodes)
  * present: `TwoCell`
  * R5
  * G-33 2-cells and pasting; built (F4): `cells`
  * exact: the two arrows it joins and its label
*
  * Arrows to and from points on other arrows
  * Absolute placement of arrows (`name` on a label); Advanced usage, Tweaking `to` paths (a named
    coordinate on a phantom arrow)
  * present: 2-cells, and `CommDiagram.onArrow` for an element beside a diagram
  * F4
  * G-33 2-cells and pasting; built (F4): `cells`; `CommDiagram.onArrow` for an element beside a
    diagram
  * exact on straight arrows at rational fractions
*
  * Crossing over (a gap in the arrow below)
  * Three-dimensional diagrams (`crossing over`, `crossing over clearance`)
  * present: true gaps where one arrow goes over another (`CommDiagram.crossings`)
  * F4 (cross-over gaps)
  * G-30 Commutative cube; built (F4): `cube`, `cube_crossings`, `cube_gap`, `snake`
  * exact: which arrow is over which, as data; the gap's width: choice only
*
  * Pullback and pushout corners
  * Phantom arrows (the example with a corner symbol as a `very near start` label)
  * present: `CDOptions.corners`
  * F4
  * G-31 Pullback square; built (F4): `pullback`, `pushout`
  * exact: the cell that carries the corner and its direction; that the square is a pullback is a
    statement about the realisation, in `pilean-mathlib`
*
  * Arrows with a custom path (`to path`, `controls`)
  * Advanced usage, Tweaking `to` paths (`to path`, `controls`, `rounded corners`)
  * present: `CDPath.curve`, `CDPath.through`
  * F4
  * G-30 Commutative cube (variant); built (F4): chart, "through", "anchors"; `snake`
  * exact: the control points
*
  * Free drawing in a diagram, and the styles of diagrams in a plain picture
  * Advanced usage, Internals of `tikzcd` and the arrow commands; Drawing diagrams directly with
    TikZ
  * present: a `Diagram` is a panel of a picture, with a name for each mark
    (`PILean.Panel.Diagram`), and other elements stand beside it and refer to its marks
  * R2, R5 (a diagram is a scope of the picture core, and other elements can stand beside it)
  * G-17 Galois correspondence; built (R2): the picture `sample`; built (F4): `beside`
  * exact: the elements, as in Table 1
*
  * Commutation claims of a diagram
  * not in tikz-cd (PILean's own)
  * present: `CommDiagram.paths`, decided for finite maps; `Realisation` in `pilean-mathlib`
  * R5, X0
  * X-11 Snake lemma; built (F4): `claims`
  * exact: which pairs of paths are claimed equal; that they are equal: a theorem about the
    realisation
:::

## Diagram-Wide Options
%%%
tag := "range-table-3-3-5-diagram-wide-options"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Row and column separation, named sizes from tiny to huge
  * General options (`row sep`, `column sep`, `sep`; the sizes `tiny`, `small`, `scriptsize`,
    `normal`, `large`, `huge`)
  * present: `CDSep`, `CDGrid.rowSep`, `CDGrid.colSep`
  * F4 (grid helper)
  * G-30 Commutative cube; built (F4): `pullback`, `pushout`
  * exact: the separations as data
*
  * Separate separation for one row or column
  * Getting started, Inserting arrows (an example with a length after a cell separator: TikZ matrix
    syntax)
  * present: extra room after one row or column of a `CDGrid`
  * F4
  * G-30 Commutative cube; built (F4): `pushout`, `snake`
  * exact
*
  * Cramped style
  * General options (`cramped`)
  * absent
  * C2 (a LeAnTeX math style)
  * S1 style sheet
  * choice only
*
  * Styles for every arrow, every label, every cell, the whole matrix
  * General options (`every diagram`, `diagrams`, `every matrix`, `every cell`, `cells`); Global
    options for arrows (`every arrow`, `arrows`); Options for labels (`every label`, `labels`)
  * partial: one style record
  * C1, S1
  * S1 style sheet
  * choice only
*
  * Baseline of a diagram: on the math axis, or on the base of a diagram of one row
  * General options (`every diagram` sets the TikZ key `baseline`)
  * absent
  * C1 (a named baseline point of a picture)
  * manual: inline diagram
  * position only
*
  * Background color for gaps of crossing and description labels
  * General options (`background color`)
  * present: a gap is a true cut of the path, so no background color is needed
  * C1 (the gap is a true cut of the path, so no background color is needed)
  * G-30 Commutative cube; built (F4): `cube`: a gap is a true cut
  * exact: which arrow is cut and by which arrow, as data; the ends of the cut: not stated
*
  * Scaling a diagram
  * not in the tikz-cd documentation (TikZ `scale` with `transform shape`)
  * present: fitted to the page width
  * kept (C1)
  * none needed
  * tested only
*
  * The ampersand as cell separator, and its replacement
  * Advanced usage, Issues with active characters (`ampersand replacement`)
  * absent
  * not supported this round: no TikZ syntax
  * none
  * none
*
  * The other forms of the arrow command (`\arrow{r}{f}`, `\rar`, `\dar` and the like), and use in
    plain TeX and ConTeXt
  * Getting started, Alternative syntax for arrows; Usage in plain TeX; Usage in ConTeXt
  * absent
  * not supported this round: no TikZ syntax
  * none
  * none
:::

# Table 4: tkz-euclide
%%%
tag := "range-table-4-tkz-euclide"
%%%

The references are the names of chapters of the tkz-euclide documentation, version 5.15c, with the
macros and their options. The names were compared with the sources of that documentation. In this
table, "any field" is any ordered field that the point type of the picture uses; the rational
numbers are the usual field. The words "with a root" refer to a field that contains the necessary
square root, for example `QSqrt d`. An enclosure is a point that certified rational balls give
(`Exact.Enclosed`). Package F1 supplies each row, unless the row names a different package.

## Points
%%%
tag := "range-table-4-4-1-points"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Point by Cartesian coordinates
  * Definition of a point (`\tkzDefPoint`)
  * present: `Plane.point`, `Plane.Exact.point`
  * R1, F1
  * G-05 Desargues; built (F1): `desargues`
  * exact
*
  * Point by polar coordinates
  * Definition of a point (`\tkzDefPoint` with an angle and a length)
  * present: built in F1; before it, `Plane.polar` (floating), `Zeta5`
  * F1
  * G-07 Pentagon construction; built (F1): `Geo.rotate?`, `steiner`
  * exact for a turn that the field holds; else floating (angle unit: open question 1)
*
  * Point relative to another (`shift`) and several points at once
  * Definition of a point (`\tkzDefShiftPoint`, `\tkzDefPoints`)
  * present: Lean arithmetic
  * F1
  * G-01 Pythagoras; built (F1): `pythagoras`
  * exact
*
  * Midpoint
  * Special points (`\tkzDefMidPoint`)
  * present: `Exact.midpointQ`, `Exact.midpoint`
  * F1
  * G-02 Nine-point circle; built (F1): `nine-point`
  * exact in any field
*
  * Barycenter with weights
  * Special points (`\tkzDefBarycentricPoint`)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; built (F1): `barycentric`
  * exact in any field
*
  * Point that divides a segment in a ratio, golden ratio point
  * Special points (`\tkzDefGoldenRatio`); Defining points using a vector (`\tkzDefPointWith` with
    `linear`)
  * present: built in F1; before it, `Exact.lerp`; `QSqrt5.phi`
  * F1
  * G-07 Pentagon construction; built (F1): `golden`
  * exact; the golden point: exact over the rationals with root 5
*
  * Harmonic conjugate
  * Special points (`\tkzDefHarmonic` with `both`, `ext`, `int`)
  * present: built in F1
  * F1
  * G-05 Desargues (variant); built (F1): `harmonicConjugate?`, a check
  * exact in any field
*
  * Centers of similitude of two circles
  * Special points (`\tkzDefSimilitudeCenter` with `ext`, `int`)
  * present: built in F1
  * F1
  * G-06 Steiner chain; built (F1): `outerSimilitude?`, `innerSimilitude?`
  * exact in any field (radii in the field)
*
  * Points at equal distance on a line from a point
  * Special points (`\tkzDefEquiPoints`)
  * present: built in F1
  * F1
  * G-07 Pentagon construction; built (F1): `golden`
  * exact with a root, else an enclosure
*
  * Middle of an arc
  * Special points (`\tkzDefMidArc`)
  * present: built in F1
  * F1
  * G-03 Inscribed angle; built (F1): `midArc?`
  * exact with a root, else an enclosure
*
  * Triangle centers: centroid, circumcenter, orthocenter, nine-point (Euler) center
  * Special points relating to a triangle (`\tkzDefTriangleCenter` with `centroid` or `median`,
    `circum`, `ortho` or `orthic`, `euler`)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; X-08 Triangle centers; built (F1): `nine-point`
  * exact in any field
*
  * Triangle centers that need side lengths: incenter, excenters, Gergonne, Nagel, Spieker,
    mittenpunkt, Feuerbach
  * Special points relating to a triangle (`in`, `ex`, `gergonne`, `nagel`, `spieker`,
    `mittenpunkt`, `feuerbach`)
  * present: built in F1
  * F1
  * X-08 Triangle centers; built (F1): `touching`, and checks of the others
  * exact when the three side lengths are in the field (for example a Pythagorean triangle); else an
    enclosure
*
  * Symmedian (Lemoine) point
  * Special points relating to a triangle (`symmedian`, `lemoine`, `grebe`)
  * present: built in F1
  * F1
  * X-08 Triangle centers (variant); built (F1): `symmedianPoint`
  * exact in any field (weights are squared side lengths)
*
  * Point by translation, central symmetry, reflection in a line, homothety, projection
  * Definition of points by transformation (`\tkzDefPointBy` with `translation`, `symmetry`,
    `reflection`, `homothety`, `projection`)
  * present: built in F1; before it, `Exact.foot` (projection)
  * F1
  * G-37 Reflection principle; built (F1): `reflection`, `inscribed`
  * exact in any field
*
  * Point by rotation
  * Definition of points by transformation (`rotation`, `rotation in rad`, `rotation with nodes`)
  * present: built in F1; before it, exact turns of motions (fifth turns, quarter turns)
  * F1
  * G-07 Pentagon construction; built (F1): `steiner`, `times-table`
  * exact for a turn that the field holds; `rotation with nodes`: exact with a root; else floating
    (angle unit: open question 1)
*
  * Point by inversion in a circle
  * Definition of points by transformation (`inversion`, `inversion negative`)
  * present: built in F1
  * F1
  * G-06 Steiner chain; built (F1): `chain`
  * exact in any field
*
  * Transformations of several points at once
  * Definition of points by transformation (`\tkzDefPointsBy`)
  * present: `List.map`
  * F1
  * G-06 Steiner chain; built (F1): `reflection`
  * exact
*
  * Point from a vector: collinear, orthogonal, with a given length
  * Defining points using a vector (`\tkzDefPointWith` with `linear`, `orthogonal`, `colinear`, the
    `normed` forms and `K`; `\tkzGetVectxy`)
  * present: built in F1
  * F1
  * G-01 Pythagoras; built (F1): `golden`
  * exact in any field; the normed forms: exact with a root, else an enclosure
*
  * Random points on a segment, line, circle, or in a rectangle or disk
  * Random points (`\tkzDefRandPointOn`)
  * absent
  * not supported this round: a picture has no randomness; a seeded form can follow
  * none
  * none
*
  * Point on a line or circle at a parameter
  * Point on line or circle (`\tkzDefPointOnLine`, `\tkzDefPointOnCircle`)
  * present: built in F1; before it, `Exact.lerp`; `circlePoint` (rational points of a circle)
  * F1
  * G-03 Inscribed angle; built (F1): `loci`
  * exact on a line; on a circle: exact by the rational parametrization, or by a turn that the field
    holds; else floating (angle unit: open question 1)
:::

## Lines and Segments
%%%
tag := "range-table-4-4-2-lines-and-segments"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Line, ray and segment through two points, with extensions
  * Drawing, Draw a straight line (`\tkzDrawLine` with `add`); Draw a segment (`\tkzDrawSegment`)
  * present: `Plane.line`, `ray`, `segment` (lines clipped to the frame)
  * R1, F1
  * G-05 Desargues; built (R1): `lineIn`, `rayIn` in `PILeanTest/PanelPlane.lean`; the extensions of
    `add`: not built in R1; built (F1): `desargues`
  * exact: the two points, and the two ends on the border of the box
*
  * Dimension line beside a segment, with a label
  * Drawing, Draw a segment (`\tkzDrawSegment` with `dim`)
  * present: built in F1
  * F1 (open question 4)
  * G-01 Pythagoras (variant); built (F1): `marks`
  * exact: the two ends and the offset as data; position only for the label
*
  * Perpendicular bisector (mediator)
  * Straight lines (`\tkzDefLine` with `mediator`)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; built (F1): `compass`, `traces`
  * exact in any field
*
  * Perpendicular and parallel through a point
  * Straight lines (`perpendicular`, `orthogonal`, `parallel`)
  * present: built in F1; before it, `Exact.foot`
  * F1
  * G-01 Pythagoras; built (F1): `traces`
  * exact in any field
*
  * Angle bisector, inner and outer
  * Straight lines (`bisector`, `bisector out`)
  * partial: built in F1, in part
  * F1
  * G-03 Inscribed angle; built (F1): `traces`; not built in F1: enclosures, so a root outside the
    field is a problem of the picture
  * exact when the two side lengths are in the field; else an enclosure
*
  * Altitude, median, symmedian and Euler line of a triangle
  * Straight lines (`altitude`, `symmedian`, `euler`; `\tkzDefLine` has no option for the median,
    which is drawn through the midpoint)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; built (F1): `nine-point`, `fano`
  * exact in any field
*
  * Tangent to a circle at a point
  * Straight lines (`tangent at`)
  * present: built in F1
  * F1
  * G-08 Tangent and secant (circle variant); built (F1): `tangentAt_perpendicular`
  * exact in any field
*
  * Tangents to a circle from a point
  * Straight lines (`tangent from`)
  * partial: built in F1, in part
  * F1
  * G-06 Steiner chain; built (F1): `tangents`; not built in F1: enclosures
  * exact with a root, else an enclosure
*
  * Common tangents of two circles
  * Special points, Internal and external similitude centers (an example builds the common tangents)
  * present: built in F1
  * F1
  * G-23 Ford circles; built (F1): `outerTangents`, `innerTangents`, two checks
  * exact with a root, else an enclosure
*
  * Radical axis of two circles
  * Miscellaneous and mathematical tools, Radical axis (`\tkzDefRadicalAxis`)
  * present: built in F1
  * F1
  * G-06 Steiner chain (variant); built (F1): `radical`
  * exact in any field
*
  * Marks on segments and arcs for equal lengths
  * Marking (`\tkzMarkSegment`, `\tkzMarkSegments`, `\tkzMarkArc`)
  * present: built in R1 and F1; before it, `Plane.tick`, `tickOn`
  * F1
  * G-02 Nine-point circle; built (R1): one tick at a point (`tickAt`) in
    `PILeanTest/PanelPlane.lean`; built (F1): `compass`, `parabola`
  * decidable: two segments carry the same mark only when their squared lengths are equal
*
  * Marks for parallel lines
  * Predefined styles, How to use arrows (arrows on the middle point of a line segment)
  * present: built in F1
  * F1
  * G-01 Pythagoras (variant); built (F1): `marks`
  * decidable: the mark is allowed only when the cross product is zero
:::

## Triangles and Polygons
%%%
tag := "range-table-4-4-3-triangles-and-polygons"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Triangle from a base: equilateral, isosceles right, half-equilateral
  * Triangles (`\tkzDefTriangle` with `equilateral`, `isosceles right`, `half`)
  * present: built in F1
  * F1
  * G-07 Pentagon construction; built (F1): `equilateral?`, `isoscelesRight`, `halfEquilateral?`
  * exact: isosceles right in any field; equilateral and half-equilateral with root 3
*
  * Triangle from a base and two angles
  * Triangles (`two angles`)
  * present: built in F1
  * F1
  * G-03 Inscribed angle; built (F1): `triangleOn?`
  * exact when the field holds the two directions; else floating (angle unit: open question 1)
*
  * Named triangles: 3-4-5, school, the golden kinds, Cheops
  * Triangles (`pythagore`, `pythagoras`, `egyptian`, `school`, `gold`, `euclid`, `golden`,
    `sublime`, `cheops`; `swap` for the other side)
  * partial: built in F1, in part
  * F1
  * G-01 Pythagoras; built (F1): `pythagoras`, `rightTriangle`; not built in F1: the golden kinds
    over ℚ(√5), which does not hold their heights
  * exact: 3-4-5 over the rationals; `school` with root 3; `euclid`, `golden` and `sublime` in the
    fifth cyclotomic integers; `gold` and `cheops` need one more square root: exact in a field that
    holds it, else an enclosure
*
  * Triangles derived from a triangle: medial, orthic, incentral, intouch, excentral, extouch,
    tangential, symmedial, Euler, Feuerbach
  * Triangles (`\tkzDefSpcTriangle` with `orthic`, `centroid` or `medial`, `in` or `incentral`, `ex`
    or `excentral`, `extouch`, `intouch` or `contact`, `euler`, `symmedial`, `tangential`,
    `feuerbach`)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; built (F1): `nine-point`, `touching`, and checks
  * exact in any field for medial, orthic, tangential, symmedial and Euler; the others as the
    incenter row
*
  * Square, rectangle and parallelogram from points
  * Definition of polygons (`\tkzDefSquare`, `\tkzDefRectangle`, `\tkzDefParallelogram`)
  * present: built in F1; before it, `Plane.polygon` with computed vertices
  * F1
  * G-01 Pythagoras; built (F1): `pythagoras`, `marks`
  * exact in any field
*
  * Golden rectangle
  * Definition of polygons (`\tkzDefGoldenRectangle`, `\tkzDefGoldRectangle`)
  * present: built in F1
  * F1
  * G-07 Pentagon construction (variant); built (F1): `goldenRectangle?`
  * exact with root 5
*
  * Regular polygon from center and vertex, or from a side
  * Definition of polygons (`\tkzDefRegPolygon` with `center`, `side`)
  * present: built in F1, and by `Picture.vertex` over `PolygonField n`; before it,
    `Plane.regularPolygon` (floating), exact pentagon with `Zeta5`
  * F1
  * G-07 Pentagon construction; built (F1): `steiner`, `disk`; a pentagon needs a field that holds
    its two roots
  * exact for every number `n` of sides over `PolygonField n` (`Picture.vertex`)
*
  * Draw and fill polygons, polygonal chains
  * Drawing (`\tkzDrawPolygon`, `\tkzDrawPolySeg`); Filling (`\tkzFillPolygon`)
  * present: `Plane.polygon`, `polyline`, `Item.filled`
  * R1
  * G-01 Pythagoras
  * exact: the vertices
:::

## Circles, Arcs, Sectors
%%%
tag := "range-table-4-4-4-circles-arcs-sectors"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Circle by center and point, or center and radius
  * Circles (`\tkzDefCircle` with `R`); Drawing (`\tkzDrawCircle`, `\tkzDrawCircles`)
  * present: built in F1; before it, by center and radius (`Plane.circle`, `Plane.Exact.circle`); no
    helper for a circle through a point
  * R1, F1
  * G-03 Inscribed angle; built (F1): `radical`
  * exact: center and the point; the radius: exact squared, or exact when given
*
  * Circle on a diameter
  * Circles (`diameter`)
  * present: built in F1
  * F1
  * G-03 Inscribed angle (Thales variant); built (F1): `circleOnDiameter`
  * exact in any field
*
  * Circumcircle
  * Circles (`circum`)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; built (F1): `circumcircle_contains`
  * exact: center in any field; radius squared in the field
*
  * Incircle and excircles
  * Circles (`in`, `ex`; `\tkzDefProjExcenter`)
  * present: built in F1
  * F1
  * X-08 Triangle centers; built (F1): `touching`
  * as the incenter row
*
  * Nine-point (Euler) circle
  * Circles (`euler` or `nine`)
  * present: built in F1
  * F1
  * G-02 Nine-point circle; built (F1): `nine-point`
  * exact: center and squared radius in any field; decidable: the nine points lie on it
*
  * Spieker circle
  * Circles (`spieker`)
  * present: built in F1
  * F1
  * X-08 Triangle centers (variant); built (F1): `spiekerCircle`
  * as the incenter row
*
  * Apollonius circle of two points and a ratio
  * Circles (`apollonius`)
  * present: built in F1
  * F1
  * G-04 Conics (locus variant); built (F1): `apollonius_contains`
  * exact: center and squared radius in any field, for a rational ratio
*
  * Circle orthogonal to a circle, through one or two points
  * Circles (`orthogonal from`, `orthogonal through`)
  * present: built in F1
  * F1
  * G-29 Hyperbolic tiling (one geodesic); built (F1): `half-plane`, `orthogonalCircle_orthogonal`
  * exact: center and squared radius in any field
*
  * Circle by transformation: translation, homothety, reflection, symmetry, projection, rotation,
    inversion
  * Circles by transformation (`\tkzDefCircleBy` with `translation`, `homothety`, `reflection`,
    `symmetry`, `projection`, `rotation`, `inversion`, `inversion negative`)
  * present: built in F1
  * F1
  * G-06 Steiner chain; built (F1): `chain`, `steiner`
  * exact in any field (rotation: for a turn in the field)
*
  * Semicircle
  * Drawing (`\tkzDrawSemiCircle`, `\tkzDrawSemiCircles`)
  * present: built in F1; before it, `Plane.arc`
  * F1
  * G-03 Inscribed angle (Thales variant); built (F1): `chain`
  * exact: the diameter's ends
*
  * Arc by center and two points, or by angles, or by radius
  * Drawing, Drawing arcs (`\tkzDrawArc` with `towards`, `rotate`, `R`, `R with nodes`, `angles`,
    `delta`, `reverse`)
  * present: built in F1; before it, `Plane.arc` by angles (floating)
  * C1 (`Seg.arc`), F1
  * G-03 Inscribed angle; built (F1): `golden`
  * exact: center and end points; by angles: exact when the field holds the turns, else floating
    (angle unit: open question 1)
*
  * Sector, drawn and filled
  * Drawing (`\tkzDrawSector`); Filling (`\tkzFillSector`)
  * present: `Plane.sector` (by floating angles)
  * R1, F1
  * G-16 Root systems (Weyl chamber); built (F1): `marks`
  * exact: center and end points
*
  * Filled disk
  * Filling, Coloring a disc (`\tkzFillCircle`)
  * present: `Plane.disk`
  * R1
  * G-42 Venn regions
  * exact: center and radius
*
  * Regions of two disks: lens, union, difference
  * Clipping different objects (Intersection of disks; done with clips)
  * present: `Plane.lens`, `diskUnion`, `diskDifference` with exact arcs
  * R1; C1 (`Picture.Boolean`) for general paths
  * G-42 Venn regions; built (R1): `lens`, `diskUnion`, `diskDifference` in
    `PILeanTest/PanelPlane.lean`
  * exact: the two disks and the operation; the outline of the result: computed and tested, its
    proof in B1; the meeting points: exact with a root, else an enclosure
*
  * Ellipse by center and axes
  * Drawing (`\tkzDrawEllipse`)
  * present: built in F1
  * F1 (`Seg.conic`)
  * G-04 Conics; built (F1): `PILean.Picture.ellipse`
  * exact: center and axes
*
  * Conics by focus, directrix and eccentricity; by five points
  * not in tkz-euclide (the companion package tkz-elements: name not confirmed)
  * present: built in F1
  * F1
  * G-04 Conics; built (F1): `eccentricities`, `parabola`, `loci`
  * exact: the conic's equation in any field; decidable: a given rational point lies on it
*
  * Locus of a point that depends on a parameter
  * Examples (a locus is made by repeated construction; this chapter was not compared)
  * present: built in F1
  * F1 (a list of exact points, joined)
  * G-04 Conics (locus variant); built (F1): `loci`
  * exact: each sampled point; the joined curve between samples: illustration
*
  * Power of a point, radical center
  * Miscellaneous and mathematical tools (`\tkzPowerCircle`; Radical axis; the radical center has no
    macro)
  * present: built in F1
  * F1
  * G-06 Steiner chain (variant); built (F1): `radical`
  * exact in any field
:::

## Intersections
%%%
tag := "range-table-4-4-5-intersections"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Intersection of two lines
  * Intersections (`\tkzInterLL`)
  * present: built in F1; before it, by hand over the rationals
  * C1 (`Coord` meet), F1
  * G-05 Desargues; built (F1): `desargues`
  * exact in any field; decidable: parallel lines are refused
*
  * Intersection of a line and a circle
  * Intersections (`\tkzInterLC` with `N`, `R`, `with nodes`)
  * present: `Exact.lineCircle` (the points are enclosures)
  * F1
  * G-07 Pentagon construction; built (F1): `Geo.Line.meets?`
  * exact with a root; else an enclosure; tangent and apart are told apart only when decided
*
  * Intersection of two circles
  * Intersections (`\tkzInterCC` with `N`, `R`, `with nodes`)
  * present: `Exact.circleCircle` (the points are enclosures)
  * F1
  * G-07 Pentagon construction; built (F1): `compass`
  * exact with a root; else an enclosure
*
  * Test if two circles meet, if points are collinear, if lines are orthogonal
  * Intersections (`\tkzTestInterCC`, `\tkzTestInterLC`); Miscellaneous and mathematical tools
    (`\tkzIsLinear`, `\tkzIsOrtho`)
  * present: built in F1; before it, `Meeting`, `diskIncidence?`
  * F1
  * G-05 Desargues; built (F1): `desargues_spec`, `steiner_spec`
  * decidable in any field
*
  * Which of the two intersection points (order by side)
  * Intersections (options `common`, `near`; the documented order rule)
  * present: built in F1; before it, `Meeting.two` is an ordered pair
  * F1
  * G-07 Pentagon construction; built (F1): `Geo.Circ.meets?`
  * exact: the order is fixed by the data (a sign of a cross product)
:::

## Angles and Marks
%%%
tag := "range-table-4-4-6-angles-and-marks"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Angle mark: arc, double and triple arcs, with ticks
  * Marking (`\tkzMarkAngle` with `arc`, `size`, `mark`, `mksize`, `mkcolor`, `mkpos`;
    `\tkzMarkAngles`)
  * present: built in F1; before it, `Plane.angleMark` (one arc with an arrowhead option)
  * F1
  * G-03 Inscribed angle; built (F1): `inscribed`, `traces`
  * exact: the three points; decidable: equal marks only for angles with equal exact squared cosine,
    sign of the cosine and orientation
*
  * Right-angle mark: the square kind, and the arc with a dot
  * Marking (`\tkzMarkRightAngle` with `german`, `size`; `\tkzMarkRightAngles`)
  * present: built in F1
  * F1
  * G-01 Pythagoras; built (F1): `tangents`, `golden`
  * decidable: only when the dot product is zero
*
  * Filled angle
  * Filling (`\tkzFillAngle`, `\tkzFillAngles`)
  * present: built in F1; before it, `Plane.sector`
  * F1
  * G-03 Inscribed angle; built (F1): `marks`
  * exact: the three points
*
  * Angle label
  * Labelling angles (`\tkzLabelAngle`, `\tkzLabelAngles`)
  * present: built in F1; before it, `Plane.label` placed by hand (`Item.labelFor` serves point
    items only)
  * F1, C2
  * G-03 Inscribed angle; built (F1): `angleLabel`
  * position only
*
  * Measure of an angle or of a slope, as a number
  * Angles (`\tkzFindAngle`, `\tkzGetAngle`, `\tkzFindSlopeAngle`)
  * partial: built in F1, in part
  * F1
  * G-03 Inscribed angle (measure shown); built (F1): `cosineSq`; not built in F1: the measure as a
    printed number
  * exact: the squared cosine and the sign of the dot product in any field; cosine and sine with a
    root; the measure as a number: illustration
:::

## Compass, Labels, Clipping, Measurement
%%%
tag := "range-table-4-4-7-compass-labels-clipping-measurement"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Compass trace (a short arc through a point)
  * Using the compass (`\tkzCompass`, `\tkzCompasss` with `delta`, `length`)
  * present: built in F1
  * F1
  * G-07 Pentagon construction; built (F1): `compass`, `golden`
  * exact: the center and the point; the extent of the trace: choice only
*
  * Construction traces of a line or of a transformation
  * The Show (`\tkzShowLine`, `\tkzShowTransformation`)
  * partial: built in F1, in part
  * F1
  * G-07 Pentagon construction; built (F1): `traces`; not built in F1: the traces of a
    transformation
  * exact: the traced centers and points
*
  * Draw and style points
  * Drawing (`\tkzDrawPoint`, `\tkzDrawPoints` with `shape`, `size`, `color`)
  * present: `Plane.point`, `MarkerShape`, `Item.size`, halo
  * R1
  * every geometry example
  * choice only for the marker; exact: the point
*
  * Point labels with a side, and automatic sides
  * Labelling points (`\tkzLabelPoint`, `\tkzLabelPoints`, `\tkzAutoLabelPoints`)
  * present: `Plane.label`, `Placement`, `Placement.auto`
  * R1, C2
  * G-02 Nine-point circle
  * position only
*
  * Labels of segments, lines, circles and arcs
  * Labelling segments, lines, circles and arcs (`\tkzLabelSegment`, `\tkzLabelLine`,
    `\tkzLabelCircle`, `\tkzLabelArc`)
  * partial: `labelBeside`, `Placement.across`
  * F1, C2
  * G-01 Pythagoras
  * position only
*
  * Clip to the frame, to a polygon, a circle or a sector; clip outside
  * Controlling the bounding box (`\tkzClip`); Clipping different objects (`\tkzClipPolygon`,
    `\tkzClipCircle`, `\tkzClipSector`, with `out`; reverse clip)
  * partial: frame clip of lines; group clip on the canvas
  * C1
  * G-06 Steiner chain
  * exact: the clip path
*
  * Frame, bounding box, axes and grid of a figure
  * Controlling the bounding box (`\tkzInit`, `\tkzShowBB`, `\tkzClipBB`); the grid and the axes are
    macros of the companion package tkz-base (`\tkzGrid`; `\tkzAxeXY`: name not confirmed)
  * partial: `Plane.Figure` view; axes in diagrams
  * F1, F2a (a geometry figure over a panel)
  * G-04 Conics
  * exact: the box as data
*
  * Length of a segment as a number; copy a length
  * Miscellaneous tools (`\tkzCalcLength`, `\tkzGetLength`, `\tkzDuplicateSegment`)
  * present: built in F1; before it, `Point.dist` (floating), `SqrtOf`
  * F1
  * G-01 Pythagoras; built (F1): `atDistance?`
  * exact: the squared length; the length with a root, else an enclosure
*
  * Dot product, slope and collinearity as numbers
  * Miscellaneous tools (`\tkzDotProduct`, `\tkzIsLinear`)
  * present: built in F1
  * F1
  * G-05 Desargues; built (F1): `desargues_spec`
  * exact and decidable in any field
*
  * Styles for points, lines, arcs, compass traces and labels
  * Predefined styles (`\tkzSetUpPoint`, `\tkzSetUpLine`, `\tkzSetUpArc`, `\tkzSetUpCompass`,
    `\tkzSetUpLabel`, `\tkzSetUpStyle`)
  * partial: `PlaneStyle` roles
  * S1 (named styles of the theme)
  * S1 style sheet
  * choice only
*
  * Coordinates of a point as numbers, and swapped names of points
  * Miscellaneous and mathematical tools (`\tkzGetPointCoord`, `\tkzSwapPoints`)
  * present: Lean values
  * kept (F1)
  * none needed
  * exact
*
  * Protractor pictogram
  * Protractor (`\tkzProtractor`)
  * absent
  * not supported this round: pictograms of instruments, not constructions
  * none
  * none
*
  * Layout checks: overlapping labels, points too near a curve, contrast
  * not in tkz-euclide (PILean's own)
  * present: `PILean.Plane.Check`
  * kept (R1)
  * every geometry example
  * tested only
*
  * Recorded incidences: a point on or inside an element
  * not in tkz-euclide (PILean's own)
  * present: built in F1; before it, `Item.incident` records an incidence, and the layout checks
    hold it to the drawing; only a point against a disk is decided on exact data (`diskIncidence?`)
  * R1, F1 (marks that the data must satisfy)
  * G-05 Desargues; built (F1): `Geo.Line.contains`, `Geo.Circ.contains`
  * decidable: each recorded incidence is checked on the exact data
:::

# Table 5: Specialized Mathematical Pictures
%%%
tag := "range-table-5-specialized-mathematical-pictures"
%%%

The references are the TikZ packages that users take for each kind of picture. PILean does not use
the syntax of these packages.

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Dynkin diagrams of finite and affine types
  * dynkin-diagrams
  * present: `Algebra.Cartan.draw`, `Algebra.DynkinType` (finite, affine, twisted; filled and
    crossed vertices)
  * F3
  * G-15 Dynkin diagrams; built (F3): `picture-algebra-finite-types`,
    `picture-algebra-affine-types`, `picture-algebra-other-diagrams`
  * exact: nodes, bond multiplicities and arrow directions are those of the Cartan matrix, which is
    read back from them; decidable: a Cartan matrix, its type; the places: illustration
*
  * Root systems of rank 2 with chambers
  * rank-2-roots
  * present: `Algebra.Rank2`
  * F3
  * G-16 Root systems; built (F3): `picture-algebra-root-systems`,
    `picture-algebra-more-root-systems`
  * exact: every root, in the rationals with root 3 where needed; proved: the axioms of a root
    system with its base
*
  * Weight diagrams of rank 2
  * rank-2-roots
  * present: `Algebra.Rank2.weightDiagram`
  * F3
  * built (F3): `picture-algebra-weights`
  * exact: the places of the weights; decidable: the multiplicities add up to the dimension and are
    equal on the orbits of the Weyl group
*
  * Knots from a stored table of diagrams
  * knots; spath3
  * present: `Topology.knot`, `Topology.link` (the 14 prime knots and 18 links up to seven
    crossings), `LinkDiagram`
  * F3
  * G-25 Trefoil and figure-eight; built (F3): `picture-topology-knots`,
    `picture-topology-knot-table`
  * exact: the crossings (which strand is over), their signs, the Jones polynomial; the curve
    shapes: illustration; the type of the knot: tested by invariants
*
  * Torus knots
  * knots (by a parametric curve)
  * present: `Topology.torusKnot`
  * F3
  * G-25 Trefoil (as the torus knot of type 2, 3); built (F3): `picture-topology-torus-knots`
  * exact: the parameters and the crossings with their signs; the curve: illustration
*
  * Knot laid out from an arbitrary code
  * no TikZ package does this
  * absent
  * not supported this round
  * none
  * none
*
  * Braids
  * braids
  * present: `Topology.BraidWord` with `diagram`, `closure` and `ring`; `FinPerm.wiring` (straight
    strands, crossings without over and under)
  * F3
  * G-27 Braid and its closure; built (F3): `picture-topology-braid`
  * exact: the braid word, the sign of the crossing of each letter; decidable: the permutation of
    the strands
*
  * String diagrams of monoidal categories
  * no single standard package (drawn with TikZ nodes and curves)
  * present: `Algebra.StringDiagram` (regions without color)
  * F3
  * G-32 Zig-zag identities; built (F3): `picture-algebra-monoid-laws`,
    `picture-algebra-duals-braids`
  * exact: the boxes, the wires and which ends each strand joins; wire shapes: illustration; that
    two diagrams are isotopic is not claimed
*
  * Young diagrams and tableaux
  * ytableau; youngtab
  * present: `Diagram.YoungShape`, `Tableau` (English and French)
  * R5
  * G-19 Young's lattice
  * exact: the cells and entries
*
  * Skew shapes and colored cells in tableaux
  * ytableau
  * absent
  * R5
  * G-19 Young's lattice (variant)
  * exact: the cells
*
  * Plane lattices with a fundamental domain
  * no special package
  * present: `Diagram.PlaneLattice`
  * R5
  * G-34 Lattice-point count
  * exact: the dots are the lattice points of the window
*
  * Euclidean tilings: regular, lozenge, domino
  * no special package
  * partial: `Polyomino` cells
  * F3
  * G-24 Lozenge tiling
  * exact: every tile's vertices; decidable: tiles cover the region with no overlap, for polygons on
    a lattice
*
  * Hyperbolic tilings in the disk
  * no special package
  * absent
  * F3 as an illustration; exact form not supported this round
  * G-29 Hyperbolic tiling
  * illustration
*
  * Modular fundamental domain
  * no special package
  * absent
  * F3, X4
  * X-12 Modular fundamental domain
  * exact: the boundary lines and the arc of the unit circle (its corners need root 3); the tiling
    beyond the domain: illustration; so the picture takes the fifth standing
*
  * Fractals by iterated function systems and L-systems
  * lindenmayersystems; fractal decorations
  * absent
  * F3
  * G-18 Free group Cayley graph (same builder); manual: Koch curve
  * exact: every vertex at a stated depth, for maps over the field
*
  * Fractals by escape time (Mandelbrot and Julia sets)
  * no TikZ package (rendered outside)
  * absent
  * F2b (the raster mechanism of phase coloring)
  * manual: escape-time raster
  * illustration
*
  * Automata and transition diagrams
  * automata library
  * present: `Logic.Automaton`
  * F3
  * G-39 DFA; built (F3): `picture-logic-machines`, `picture-logic-silent-moves`
  * exact: the letters at the arrows are the transitions (`Automaton.mem_edges`); decidable: accepts
    or rejects a given word (`Automaton.accepts_iff`)
*
  * Simplicial complexes
  * no special package
  * present: `Topology.SimplicialComplex` with `star`, `linkOf`, `barycentric`
  * F3
  * G-28 Simplicial complex; built (F3): `picture-topology-star-link`,
    `picture-topology-subdivision`
  * exact: the faces drawn are the faces of the data, closed under taking faces; decidable: the
    star, the link, the Euler characteristic, no overlaps
*
  * Feynman-style graphs
  * tikz-feynman
  * absent
  * not supported this round as a kind: a physics convention with its own layout; wavy and curly
    lines come from C1 decorations
  * none
  * none
*
  * Circuits and physics pictures
  * circuitikz; tikz optics and physics packages
  * absent
  * not supported this round: out of scope
  * none
  * none
*
  * Number lines with intervals
  * no special package (tkz-fct, hand drawing)
  * present: `numberLine`; whether an end is open is drawn by the author, with a filled or an
    unfilled `disk`
  * F2a (a panel with one axis)
  * G-23 Ford circles (base line); manual: intervals
  * exact: every marked point and whether each end is open or closed
*
  * Venn diagrams of up to three sets
  * venndiagram
  * present: `SetSystem.venn`; `Logic.venn` shades the set of an expression
  * R5; C1 (`Picture.Boolean`) for shaded regions
  * G-42 Venn regions; built (F5): `picture-logic-venn-three`, `picture-logic-venn-two`
  * exact: each element is inside exactly the circles of its sets; a shaded region: its arcs, over
    ℚ(√3); proved: two expressions with the same regions are the same set (`SetExpr.regions_eq_iff`)
*
  * Permutations: one-line, two-line, matrix, cycles, wiring
  * no special package
  * present: `FinPerm` (five drawings)
  * R5
  * P-02 SortingStrands
  * exact: the crossings are the inversions
*
  * Quivers with representations
  * tikz-cd; quiver (an editor)
  * present: `FinQuiver`, dimension vectors
  * R5
  * manual: Kronecker quiver
  * exact: vertices and arrows
*
  * Posets and lattices (Hasse diagrams)
  * no special package
  * present: `FinPoset`; `Logic.hasse` with names as nodes
  * R5
  * G-17 Galois correspondence; built (F5): `picture-logic-divisors`
  * exact: the edges are the covering pairs
*
  * Graph drawings of named graphs
  * tkz-graph; tkz-berge
  * partial: built by hand
  * X2
  * X-01 Graph families
  * exact: the edges are the graph's
*
  * Trees of derivations and of syntax
  * forest; qtree
  * present: `Logic.Derivation`, `Logic.SyntaxTree`
  * F5
  * G-22 Stern-Brocot tree; built (F5): `picture-logic-natural-deduction`, `picture-logic-sequents`,
    `picture-logic-syntax-trees`
  * exact: the parent links; decidable: each rule by a checker of the user, and each branch by a
    grammar; position only for boxes
*
  * Lattice paths and Dyck paths
  * no special package
  * present: `LatticePath`
  * R5
  * G-37 Reflection principle
  * exact: the steps
*
  * Polyominoes
  * no special package
  * present: `Polyomino`
  * R5
  * X-02 Catalan objects (variant)
  * exact: the cells
*
  * Grids of numbers (sieve, residues, spirals)
  * no special package
  * present: `CellPlot`, `ulamWalk`
  * R5
  * X-03 Pascal mod 2
  * exact: every cell and whether it is marked
*
  * Zeros and poles of a rational function
  * no special package
  * present: `RationalPlot`
  * R5
  * G-13 Phase portrait
  * exact: each marked point is a root of its multiplicity; all roots are marked
*
  * Phase and domain coloring
  * no TikZ package (rendered outside)
  * present: `Raster.DomainColouring` (illustration)
  * F2b
  * G-13 Phase portrait
  * illustration: the raster; exact: the overlay
*
  * Commutative diagrams
  * tikz-cd
  * present: `CommDiagram`
  * R5, F4
  * Table 3
  * see Table 3
*
  * Cayley tables and Cayley graphs
  * no special package
  * present: `FinMagma.table`, `cayley`
  * R5
  * X-04 Quaternion and alternating groups
  * exact: cell `(a, b)` holds `a * b`; every arrow joins `g` to `g * s`
*
  * Surfaces as polygons with identified edges
  * no special package
  * present: `Topology.EdgeWord`
  * C1 (marks on paths), F3
  * G-26 Torus as a square; built (F3): `picture-topology-polygons`
  * exact: the edge word as data; decidable: the classes of the corners, the Euler characteristic,
    the orientation
*
  * Pictures of proofs without words (dissections)
  * no special package
  * present: built in F1; before it, polygons with exact vertices
  * F1
  * G-01 Pythagoras; built (F1): `pythagoras`
  * exact: the pieces; decidable: equal areas by exact arithmetic
*
  * Reidemeister moves
  * knots; spath3
  * present: `Topology.reidemeister1`, `reidemeister2`, `reidemeister3`
  * F3
  * built (F3): `picture-topology-moves`
  * exact: the ends and the crossings of the two sides, the Kauffman bracket; the curve shapes:
    illustration
*
  * Surfaces with handles, and cobordisms, as line drawings
  * no special package
  * present: `Topology.ClosedSurface`, `Topology.Cobordism`
  * F3
  * built (F3): `picture-topology-surfaces`, `picture-topology-cobordisms`
  * exact: the numbers of handles, crosscaps, pieces and circles; the lines: illustration
*
  * Covering spaces
  * no special package
  * present: `Topology.RoseCover`, `drawCircleCover`, `drawHelix`, `drawEvenlyCovered`
  * F3
  * built (F3): `picture-topology-coverings`, `picture-topology-circle-covers`
  * exact: the lifts of a covering of a wedge of circles; decidable: connected, regular; the helix
    and the stack of disks: illustration
*
  * Lattices of subgroups and of fields with their degrees
  * no special package
  * present: `Algebra.IndexLattice`, `Diagram.FinMagma.subgroupLattice`
  * F3
  * G-17 Galois correspondence; built (F3): `picture-algebra-galois`, `picture-algebra-subgroups`,
    `picture-algebra-symmetric-group`
  * exact: the covers and the degrees; decidable: the sets are subgroups, the order is a lattice,
    the degrees multiply; the names of fields are not checked
*
  * Pages of a spectral sequence
  * spectralsequences; sseq
  * present: `Algebra.SpectralSequence` with `draw`, `row` and `film`
  * F3
  * built (F3): `picture-algebra-circle-bundle`, `picture-algebra-path-fibration`,
    `picture-algebra-gradings`
  * exact: the places, the groups and the arrows; decidable: the bidegree of each differential, the
    composite of two is zero, the degree of each extension
:::

# Table 6: Manim Community
%%%
tag := "range-table-6-manim-community"
%%%

The references are names from the Manim Community documentation (docs.manim.community): the page
"Example Gallery" and the reference pages of the animation modules. For an animation, the word
"exact" has this meaning: the picture of the scene at each rational time is an exact value
(`Scene.at`), so a theorem can state the pose at a given time. Between two key times, a browser
shows its own interpolation. Tests examine that interpolation, and no proof is about it. A video
frame is the picture at the time that you get when you divide the frame number by the frame rate.

## The Example Gallery
%%%
tag := "range-table-6-6-1-the-example-gallery"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * ManimCELogo: shapes and a formula letter composed into a mark (a still)
  * Example Gallery, Basic Concepts
  * partial: shapes on the canvas; no LaTeX by default
  * C1, C2
  * R-01 LogoAssembly
  * exact: the shapes; position only for the letter
*
  * BraceAnnotation: a segment with a brace and two labels
  * Example Gallery, Basic Concepts
  * absent (no brace)
  * C1 (brace decoration), C2
  * R-02 BraceOnSegment
  * exact: the segment and the brace's ends; position only for labels
*
  * VectorArrow: an arrow on a number plane with labels
  * Example Gallery, Basic Concepts
  * partial: `Plane.arrow`, no number plane helper
  * C1, F2a
  * R-03 VectorOnGrid
  * exact: the vector and the grid lines
*
  * GradientImageFromArray: a raster made from an array, in a frame
  * Example Gallery, Basic Concepts
  * partial: `Image` values; not inside a vector picture in SVG
  * C1 (`Elem.raster`)
  * R-04 RasterGradient
  * exact: the pixel array as data (integers) and its frame; the drawn raster: illustration, so the
    picture takes the fifth standing
*
  * BooleanOperations: union, intersection, difference and exclusion of two ellipses
  * Example Gallery, Basic Concepts
  * partial: the three operations on two disks (`Plane.lens`, `diskUnion`, `diskDifference`)
  * C1 (`Picture.Boolean`)
  * R-05 PathBooleans
  * exact: the operands and the operation; the outline of the result is computed for two disks only,
    so for the ellipses of this scene it is an illustration and the scene takes the fifth standing
*
  * PointMovingOnShapes: a circle grows, a dot moves along it and turns about a point
  * Example Gallery, Animations
  * present: built in A0; before it, turns and slides of `Plane.Motion`; no motion along a path
  * A0 (turns; motion along a path with the path length of C1)
  * R-06 DotOnShapes; built (A0): `dotOnShapes`
  * exact: the pose at rational times for turns; along a path by its length: floating
*
  * MovingAround: a square shifts, changes color, scales and rotates in turn
  * Example Gallery, Animations
  * present: built in A0; before it, slides, turns, fades; no color change, no scale step
  * A0, A2 (color between named theme colors)
  * R-07 SquareTour; built (A0): `movingAround`, `movingAround_pose`, `movingAround_turn`; the
    colors cross-fade in the SVG writer (A2)
  * exact: the poses; choice only for the colors
*
  * MovingAngle: a line turns, an angle mark and its label follow a tracked value
  * Example Gallery, Animations
  * partial: turning actors, labels that stay upright
  * A7a (trackers and dependent elements)
  * R-08 OpeningAngle
  * exact: the pose at rational times when the tracked turn is rational; position only for the label
*
  * MovingDots: two dots move, a line between them follows
  * Example Gallery, Animations
  * present: built in A0; before it, slides; no dependent element
  * A7a
  * R-09 LinkedDots; built (A0): `linkedDots`
  * exact: the ends of the line are the dots at every rational time
*
  * MovingGroupToDestination: a group shifts so that one member reaches a target
  * Example Gallery, Animations
  * present: built in A0; before it, an actor can be a group
  * A0
  * R-10 GroupToTarget; built (A0): `groupToTarget`, `groupToTarget_arrives`
  * exact: the shift vector is the difference of the two points
*
  * MovingFrameBox: a box moves from one part of a formula to another
  * Example Gallery, Animations
  * present: built in A5 and A6
  * A6, L1 (named parts)
  * R-11 FormulaFrameBox; built (A5, A6): the scene "a box from part to part" of
    `PILeanTest/Morphs.lean`
  * position only: the box is the fit of the box of the named part, whatever the measure gives for
    it; the glyphs: not stated
*
  * RotationUpdater: a line turns one way, then the other, by an updater
  * Example Gallery, Animations
  * present: built in A0; before it, turns by exact fractions
  * A0, A7a
  * R-12 SpinningLine; built (A0): `spinningLine`, `spinningLine_closes`
  * exact: the turn at every rational time
*
  * PointWithTrace: a moving dot leaves its path behind it
  * Example Gallery, Animations
  * present: built in A7a
  * A7a (trail of a tracked point), C1 (stroke trim)
  * R-13 DotWithTrail; built (A7a): `dotWithTrail`, `fadingTrail`, `fifths_trail`
  * exact: the trail is the path of the point up to the time, for piecewise-linear and circular
    moves; illustration: a trail with a part that is sampled, where moves overlap, or a tracked
    value or another element moves the point
*
  * SinAndCosFunctionPlot: axes, two curves, labels, a vertical line (a still)
  * Example Gallery, Plotting with Manim
  * present: `Plot.Figure` with annotations
  * R4, F2a (ticks in multiples of pi)
  * R-14 SineCosinePlot
  * illustration: the curves; a bound over the reals with `CertifiedPlot`
*
  * ArgMinExample: a dot slides on a curve to its minimum
  * Example Gallery, Plotting with Manim
  * present: built in A0
  * A7a, F2a
  * R-15 MinimumSeeker; built (A0): `minimumSeeker`, `minimumSeeker_on_graph`
  * exact: the dot is on the graph at rational times for a rational function
*
  * GraphAreaPlot: two curves, an area between them, Riemann rectangles (a still)
  * Example Gallery, Plotting with Manim
  * partial: `Series.area`, `band`, bars
  * F2b (fill between)
  * R-16 AreaAndRectangles
  * exact: the rectangles for rational data; the curves: illustration or certified
*
  * PolygonOnAxes: a rectangle under a hyperbola changes with a tracked value
  * Example Gallery, Plotting with Manim
  * present: built in A0
  * A7a, F2a
  * R-17 RectangleUnderHyperbola; built (A0): `rectangleUnderHyperbola`,
    `rectangleUnderHyperbola_area`
  * exact: the corner is on the hyperbola and the area is constant, at every rational time
*
  * HeatDiagramPlot: a line graph through data points with axis labels (a still)
  * Example Gallery, Plotting with Manim
  * present: `Series.line` with markers
  * R4
  * R-18 LineGraph
  * exact: the data points
*
  * FollowingGraphCamera: the camera zooms in and follows a dot along a curve
  * Example Gallery, Special Camera Settings
  * present: built in A7b
  * A7b (camera)
  * R-19 CameraFollowsGraph; built (A7b): `cameraFollowsGraph`, `slidingTangent_follow`;
    `Scene.cameraAt_follow`; polar points and meeting points too (`placeChecks`)
  * exact: the center of the view is that of the object at every rational time when the field holds
    it; else floating (the row of the clip has the reason `follow`)
*
  * MovingZoomedSceneAround: a zoomed inset of a region, moved and scaled
  * Example Gallery, Special Camera Settings
  * partial: built in A7b, in part
  * A7b (zoomed inset)
  * R-20 ZoomedInset; built (A7b): `zoomedInset`; the region moves and is scaled; not built in A7b:
    a box of the page that moves or changes its size
  * exact: the region and the scale as data
*
  * FixedInFrameMObjectTest: text fixed in the frame of a 3D scene
  * Example Gallery, Special Camera Settings
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * ThreeDLightSourcePosition: a lit sphere
  * Example Gallery, Special Camera Settings
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * ThreeDCameraRotation: the camera turns about 3D axes
  * Example Gallery, Special Camera Settings
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * ThreeDCameraIllusionRotation: a small camera wobble
  * Example Gallery, Special Camera Settings
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * ThreeDSurfacePlot: a surface over 3D axes
  * Example Gallery, Special Camera Settings
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * OpeningManim: a title and a formula are written, changed to a new title, a grid appears and is
    warped
  * Example Gallery, Advanced Projects
  * partial: built in A5 and A6, in part
  * A6, A5 for the writing, the change of the title and the grid; the warp of the grid is not
    supported this round (no warps)
  * R-21 Opening (without the warp); built (A5, A6): the scenes "write" and "equation" of
    `PILeanTest/Morphs.lean`
  * position only: the formula; exact: the lines of the grid
*
  * SineCurveUnitCircle: a dot goes round a circle and its height draws a sine curve
  * Example Gallery, Advanced Projects
  * absent
  * A7a
  * R-22 SineFromCircle
  * illustration for the sine values; exact: the curve point and the dot have the same height in the
    scene's data
:::

## Animation Classes
%%%
tag := "range-table-6-6-2-animation-classes"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Create and Uncreate: a path is drawn progressively
  * `animation.creation`
  * present: built in A0
  * A0, A2 (stroke trim; `stroke-dashoffset` on the web)
  * R-06 DotOnShapes; built (A0): `squareToCircle` (`create`); `uncreate` as the reverse of `create`
    (check "the reverse of a group runs its clips backward"); the drawn part is exact on outlines of
    straight segments whose lengths the field holds where they are drawn (under no shear and no
    scaling by two factors), else the clip has the reason `length` (check "a part of an outline or a
    place on a path is by length")
  * exact: the drawn fraction at rational times; its end point on a curve: illustration
*
  * Write and Unwrite: text or a formula is written stroke by stroke
  * `animation.creation`
  * present: built in A5 and A6
  * A6
  * R-21 Opening; built (A5, A6): the scenes "write" and "write a part" of `PILeanTest/Morphs.lean`
  * choice only: the order of the parts; illustration: the strokes
*
  * DrawBorderThenFill
  * `animation.creation`
  * partial: built in A0, in part
  * A0, A2
  * R-01 LogoAssembly; built (A0): `create`, whose fill has the opacity of the drawn fraction (check
    "the fill of an outline that is being drawn"); built (A7c): `borderThenFill` in `entrances`
  * exact: the two phases and their times
*
  * ShowIncreasingSubsets, ShowSubmobjectsOneByOne
  * `animation.creation`
  * present: built in A0; before it, actors appear and vanish at keys
  * A0 (lag starts)
  * R-16 AreaAndRectangles; built (A0): `row` (`lagged` entrances), `row_starts`
  * exact: which elements are shown at each rational time
*
  * AddTextLetterByLetter, RemoveTextLetterByLetter, AddTextWordByWord, TypeWithCursor,
    UntypeWithCursor
  * `animation.creation`
  * partial: built in A5 and A6, in part
  * A6 (parts shown in order)
  * R-21 Opening; built (A5, A6): the scene "letters one by one" (`lagged` over the parts) of
    `PILeanTest/Morphs.lean`; not built in A6: a cursor
  * exact: which parts are shown at each time
*
  * SpiralIn
  * `animation.creation`
  * present: built in A7c
  * A7c (effects)
  * R-01 LogoAssembly; built (A7c): `spiralIn` in `entrances` (a slide and a turn about the center)
  * exact: the moves at every rational time, as data; floating: the turns that the field does not
    hold
*
  * ShowPartial
  * `animation.creation`
  * present: built in A0
  * A0 (stroke trim between two fractions)
  * R-13 DotWithTrail; built (A0): `trim n lo hi` (check "a trim goes from the drawn part to the
    part between two fractions"); exact on outlines of straight segments whose lengths the field
    holds where they are drawn, else the reason `length`
  * exact: the two fractions
*
  * FadeIn and FadeOut, with shift and scale
  * `animation.fading`
  * present: built in A0; before it, fades of `Plane.Motion` (opacity only)
  * A0, A2
  * R-21 Opening; built (A0): `fadeIn`, `fadeOut` with `together` (`row`, `growFrom`)
  * exact: the opacity at rational times; choice only for how it looks
*
  * GrowFromCenter, GrowFromPoint, GrowFromEdge, GrowArrow, SpinInFromNothing
  * `animation.growing`
  * partial: built in A0, in part
  * A0 (scale about a point), A7c
  * R-06 DotOnShapes; built (A0): `growFrom` (check "an object that grows from a point"); built
    (A7c): `growArrow`, `spinIn` in `entrances`
  * exact: the scale factor and its center at rational times
*
  * Transform, ReplacementTransform, TransformFromCopy
  * `animation.transform`
  * present: built in A5 and A6; before it, morphs between paths with the same commands; crossfade
    otherwise
  * A5 (`PILean.Path.Morph`)
  * R-21 Opening; built (A5, A6): the scenes "square to circle", "replacement" and "copy" of
    `PILeanTest/Morphs.lean`
  * exact: the two end pictures; the shapes between them: illustration
*
  * ClockwiseTransform, CounterclockwiseTransform
  * `animation.transform`
  * present: built in A5 and A6
  * A5 (a morph with a turn)
  * R-06 DotOnShapes (variant); built (A5, A6): the scene "replacement with a turn" (`Clip.turning`)
    of `PILeanTest/Morphs.lean`
  * exact: the ends; illustration between
*
  * MoveToTarget, ApplyMethod, the `.animate` syntax
  * `animation.transform`
  * present: built in A0; before it, a step states the next key figure
  * A0 (an act from the present pose to a target pose)
  * R-07 SquareTour; built (A0): `slide`, `scaleAbout`, `turnAbout` in `movingAround`
  * exact: the target pose
*
  * ApplyMatrix
  * `animation.transform`
  * present: built in A0
  * A0 (a linear act, exact)
  * X-07 Matrix on the grid; built (A0): `applyMatrix` in `tour` (`tour_exact`)
  * exact: at time t the map is the stated combination of the identity and the matrix
*
  * ApplyFunction: the object changes to the result of a function on the whole object
  * `animation.transform`
  * partial: built in A0, in part
  * A0, A5 (an act to a computed target, or a morph)
  * R-07 SquareTour (variant); built (A0): `become` (check "a turn about the center of an object
    uses the shape as it is drawn") and `morph` (`squareToCircle`); built (A5, A6): the shapes
    between the ends of `PILeanTest/Morphs.lean`
  * exact: the two ends; the shapes between them: illustration
*
  * ApplyPointwiseFunctionToCenter: the object moves as its center is mapped
  * `animation.transform`
  * present: built in A0
  * A0 (a shift to a computed point)
  * R-10 GroupToTarget (variant); built (A0): `slide` by a computed vector (`groupToTarget`)
  * exact: the shift vector, for a function over the field
*
  * ApplyPointwiseFunction, ApplyComplexFunction: every point of an object is mapped by a function
  * `animation.transform`
  * absent
  * not supported this round: no warps
  * none
  * none
*
  * TransformAnimations: one animation changes into another
  * `animation.transform`
  * absent
  * not supported this round: a morph between two running animations has no use in the reel (open
    question 5)
  * none
  * none
*
  * FadeToColor
  * `animation.transform`
  * absent
  * A2 (between named theme colors, by overlay cross-fade)
  * R-07 SquareTour
  * choice only
*
  * ScaleInPlace, ShrinkToCenter, Restore
  * `animation.transform`
  * present: built in A0
  * A0
  * R-20 ZoomedInset; built (A0): `scale` about the center of the object, `shrinkTo`, `Clip.reverse`
    (checks "a turn and a scaling that name no center", "a clip and then its reverse")
  * exact
*
  * Swap, CyclicReplace
  * `animation.transform`
  * partial: built in A0, in part; before it, slides
  * A0
  * P-02 SortingStrands; built (A0): `slide`; not built in A0: P-02 (A9)
  * exact: the permutation of the places
*
  * FadeTransform, FadeTransformPieces
  * `animation.transform`
  * present: built in A5 and A6; before it, crossfade where a morph cannot be made
  * A5
  * R-11 FormulaFrameBox (variant); built (A5, A6): the scenes "fade transform" and "groups by
    fades" of `PILeanTest/Morphs.lean`
  * exact: the ends; illustration between
*
  * TransformMatchingTex
  * `animation.transform_matching_parts`
  * present: built in A5 and A6
  * A6 (matching named parts of LeAnTeX)
  * R-21 Opening; built (A5, A6): the scenes "equation", "quadratic formula" and "keys" of
    `PILeanTest/Morphs.lean`
  * exact: the pairs of part names that the scene states; that the typeset formula has parts of
    those names: tested only; position only for the ends; illustration between
*
  * TransformMatchingShapes
  * `animation.transform_matching_parts`
  * present: built in A5 and A6
  * A6 (matching equal glyph outlines)
  * R-21 Opening (variant); built (A5, A6): the scene "fraction" of `PILeanTest/Morphs.lean`
  * choice only: the build computes the matching from the glyph outlines, and no theorem states it;
    illustration between
*
  * MoveAlongPath
  * `animation.movement`
  * partial: built in A0, in part
  * A0 (with the path length of C1)
  * R-06 DotOnShapes; built (A0): `along` in `dotOnShapes` (check "an object on a path"), exact on
    straight paths whose lengths the field holds where they are drawn (check "a part of an outline
    or a place on a path is by length"); not built in A0: a place on a circle is exact only at the
    fractions where the field holds the turn, so on a circle the clip has the reason `length`
  * exact on line segments and on circles by exact turns; by the length of a curve: floating
*
  * Homotopy, ComplexHomotopy, SmoothedVectorizedHomotopy, PhaseFlow: an object is deformed point by
    point over time
  * `animation.movement`
  * absent
  * not supported this round: no warps; PhaseFlow moves every point of an object along a vector
    field, which is a warp (open question 5)
  * none
  * none
*
  * Rotate and Rotating
  * `animation.rotation`
  * present: turns by exact fractions about a center (`Plane.Motion`)
  * A0, A1
  * P-01 ExactClock; built (A0): `exactClock`, `exactClock_minute`, `exactClock_hour`,
    `exactClock_minute_exact`, `spinningLine_exact`; not built in A0: motions as clips (A1)
  * exact: the turn at every rational time, as a fraction of a full turn
*
  * Indicate, Flash, FocusOn, Circumscribe, ShowPassingFlash, ApplyWave, Wiggle, Blink
  * `animation.indication`
  * present: built in A0 and A7c
  * A7c (effects)
  * R-11 FormulaFrameBox; R-16 AreaAndRectangles; built (A0): `indicate`, `flash`, `wiggle`; built
    (A7c): `focusOn`, `circumscribe`, `passingFlash`, `wave`, `blink` in `effects`
  * choice only: which element is indicated and when; illustration: the effect
*
  * ShowPassingFlashWithThinningStrokeWidth
  * `animation.indication`
  * absent
  * not supported this round: a stroke of varying width is not in the core; ShowPassingFlash covers
    the use
  * none
  * none
*
  * Broadcast
  * `animation.specialized`
  * present: built in A7c
  * A7c (effects)
  * R-09 LinkedDots (variant); built (A7c): `broadcast` in `effects`
  * illustration
*
  * ChangingDecimal, ChangeDecimalToValue, DecimalNumber and Variable displays
  * `animation.numbers`
  * present: built in A7a
  * A7a, C2 (the number is typeset again at each shown value)
  * R-17 RectangleUnderHyperbola; built (A7a): `readout` and `number` in `slidingTangent`,
    `slope_shown`; `abs_sub_roundTo_le`
  * exact: the displayed value at each stated time is the tracked value rounded by a stated rule; in
    video and GIF each frame shows the value of its time; on the web the display changes in steps
*
  * TracedPath
  * `animation.changing`
  * present: built in A7a
  * A7a
  * R-13 DotWithTrail; built (A7a): `trail`, `trailOf`; `dotWithTrail`, `cycloid`
  * exact, as in the PointWithTrace row
*
  * AnimatedBoundary
  * `animation.changing`
  * absent
  * not supported this round: a cycle of colors outside the named theme colors
  * none
  * none
*
  * ValueTracker
  * `mobject.value_tracker`
  * present: built in A0
  * A7a
  * R-08 OpeningAngle; built (A0): `tangent`, `tangent_value`
  * exact: the value at rational times (a rational function of time for exact rates)
*
  * Updaters, `always_redraw`, `always_rotate`, `always_shift`
  * `animation.updaters.update` (UpdateFromFunc, UpdateFromAlphaFunc, MaintainPositionRelativeTo);
    `animation.updaters.mobject_update_utils`
  * present: built in A0; before it, a figure as a function of a parameter in `Explorer` and
    `Animation.frame`
  * A7a (dependent elements: a pure function of the tracked values)
  * R-09 LinkedDots; built (A0): `linkedDots`
  * exact: the dependent element is the stated function of the values at every rational time
*
  * AnimationGroup
  * `animation.composition`
  * present: built in A0; before it, moves of one step run together; panels on one clock
  * A0 (clips in parallel)
  * R-07 SquareTour; built (A0): `together` in `exactClock`, `linkedDots`
  * exact: start and end time of every clip
*
  * Succession
  * `animation.composition`
  * present: built in A0; before it, steps in order on a `Timeline`
  * A0 (clips in sequence; tiling proved)
  * R-07 SquareTour; built (A0): the play and `seq`, `Scene.steps_tile`
  * exact: clip times tile the scene
*
  * LaggedStart and LaggedStartMap
  * `animation.composition`
  * present: built in A0
  * A0 (lag starts)
  * R-21 Opening; built (A0): `lagged` in `row`, `twoThemes`; `row_starts`, `Clip.lagStarts_uniform`
  * exact: each start time
*
  * Wait and Add
  * `animation.animation`
  * present: rests of a `Timeline` (`Pacing.hold`)
  * A0
  * every scene; built (A0): `wait` in `minimumSeeker`, `minimumSeeker_rest`; `appear` and `vanish`
    (checks "an object that appears is absent before", "an object that vanishes is not drawn after")
  * exact: the times
*
  * ChangeSpeed
  * `animation.speedmodifier`
  * present: built in A0
  * A0 (a rate on a group of clips)
  * P-01 ExactClock (variant); built (A0): `Clip.speed`, `Clip.during`, `Clip.rate` (check "`during`
    stretches a group of clips")
  * exact for polynomial rates
*
  * Rate functions that are polynomials in Manim: `linear`, `smoothstep`, `smootherstep`,
    `smoothererstep`, `running_start`, `lingering`, and the wrappers `squish_rate_func` and
    `not_quite_there`
  * `utils.rate_functions`
  * present: built in A0; before it, cubic Bézier `Easing` (floating between key times)
  * A0 (`Scene.Rate`: polynomial and piecewise-polynomial rates, exact)
  * Charts page (rate chart); built (A0): `Rate.linear`, `smooth`, `smoother`, `smoothest`,
    `runningStart`, `lingering`, `squish`, `scaled` (check "the rates by name"); not built in A0:
    the rate chart
  * exact: progress at every rational time
*
  * Rate functions that Manim builds on a sigmoid: `smooth`, `rush_into`, `rush_from`,
    `double_smooth`, `there_and_back`, `there_and_back_with_pause`
  * `utils.rate_functions`
  * present: built in A0; before it, cubic Bézier `Easing` (floating between key times)
  * A0 (polynomial rates of the same shape, from the smoothstep family; the values are not Manim's:
    open question 6)
  * Charts page (rate chart); built (A0): `Rate.rushInto`, `rushFrom`, `doubleSmooth`,
    `thereAndBack`, `thereAndBackWithPause` (check "the rates by name"); not built in A0: the rate
    chart
  * exact: progress of PILean's rate at every rational time
*
  * Standard easing family by polynomials: quad, cubic, quart, quint, back, bounce
  * `utils.rate_functions` (the `ease_in_`, `ease_out_`, `ease_in_out_` functions)
  * present: built in A0; before it, `Easing` covers some by cubic Bézier
  * A0
  * Charts page (rate chart); built (A0): `Rate.powIn`, `powOut`, `backIn`, `backOut`, `bounceOut`
    (`bounceOut_knots`); not built in A0: the rate chart
  * exact
*
  * Easing by sine, exponential, circular and elastic functions (the `ease_` functions of these
    kinds, `wiggle`, `exponential_decay`, `slow_into`)
  * `utils.rate_functions`
  * absent
  * not supported this round: sine, exponential and elastic functions need the platform's math
    library, and layout bytes must agree on every machine; a circular easing needs a square root, so
    its progress is not rational at rational times; a polynomial rate gives the look
  * none
  * none
*
  * MovingCameraScene: camera frame moved, zoomed, saved and restored
  * `scene.moving_camera_scene`
  * partial: built in A7b, in part
  * A7b (camera; strokes scale with the zoom)
  * R-19 CameraFollowsGraph; built (A7b): `cameraFollowsGraph`, `fifths_follow`; not built in A7b: a
    clip that restores a saved frame by a name (`cameraTo` with its numbers does it)
  * exact: the view box at rational times
*
  * ZoomedScene
  * `scene.zoomed_scene`
  * present: built in A7b
  * A7b
  * R-20 ZoomedInset; built (A7b): `inset`, `Clip.inView`; `zoomedInset`; `openingInset` (an inset
    that enters and leaves)
  * exact: region and scale
*
  * ThreeDScene and camera in space
  * `scene.three_d_scene`
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * Sections and named parts of a scene
  * `scene.section`
  * partial: built in A0, in part; before it, captions for the steps of a motion
  * A0, A8 (named clips give the slide breaks)
  * P-05 FrameExactVideo; built (A0): `pause`, `Scene.slides` in `pythagoras` (`pythagoras_pauses`);
    not built in A0: the slides (A8)
  * exact: the times of the breaks
*
  * Sound and voice tracks
  * scene (`add_sound`)
  * absent
  * not supported this round: silent outputs only
  * none
  * none
*
  * Interactive scenes
  * OpenGL renderer
  * partial: explorers (sliders and steps on a page)
  * not supported this round as live interaction; page controls of A2 and explorers serve
  * none
  * none
:::

## Objects that Scenes Use
%%%
tag := "range-table-6-6-3-objects-that-scenes-use"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Lines, arrows, double arrows, dashed lines, curved arrows
  * `mobject.geometry.line`; `mobject.geometry.arc`
  * present: `Plane.segment`, `arrow`, `Item.dashed`; curved arrows in diagrams
  * C1
  * R-03 VectorOnGrid
  * exact: the points
*
  * Circle, dot, ellipse, arc, annulus, sector
  * `mobject.geometry.arc`
  * partial: no ellipse or annulus in plane figures
  * C1
  * R-05 PathBooleans
  * exact
*
  * Polygon, regular polygon, star, rectangle, rounded rectangle, triangle
  * `mobject.geometry.polygram`
  * partial: `Plane.polygon`, `regularPolygon`
  * C1, F1
  * R-01 LogoAssembly
  * exact in the matching field
*
  * Angle and right-angle marks
  * `mobject.geometry.line` (Angle, RightAngle)
  * partial: `Plane.angleMark`
  * F1
  * R-08 OpeningAngle
  * exact: the three points
*
  * Brace and brace with label
  * `mobject.svg.brace`
  * absent
  * C1, C2
  * R-02 BraceOnSegment
  * exact: the ends
*
  * SurroundingRectangle, BackgroundRectangle, Underline, Cross
  * `mobject.geometry.shape_matchers`
  * absent
  * C1 (`Elem.fit`)
  * R-11 FormulaFrameBox
  * position only
*
  * MathTex and Tex
  * `mobject.text.tex_mobject`
  * present: built in A5 and A6; before it, text set by LeAnTeX, with named pieces (C2); their
    animation in A6
  * C2, A6
  * R-21 Opening; built (A5, A6): the scenes "parts" and "a painted part travels" of
    `PILeanTest/Morphs.lean`
  * position only
*
  * Text and MarkupText in system fonts
  * `mobject.text.text_mobject`
  * partial: the built-in lettering; SVG text in a font family
  * not supported this round for system fonts: labels are LeAnTeX in the embedded New Computer
    Modern, or the built-in lettering; both give the same bytes on every machine
  * none
  * none
*
  * Code with syntax colors
  * `mobject.text.code_mobject`
  * absent
  * not supported this round: source code on pages is shown by Verso
  * none
  * none
*
  * Title, BulletedList, Paragraph
  * `mobject.text`
  * absent
  * C2 (LeAnTeX paragraphs in a node)
  * R-21 Opening
  * position only
*
  * DecimalNumber, Integer, Variable
  * `mobject.text.numbers`
  * present: built in A7a
  * A7a, C2
  * R-17 RectangleUnderHyperbola; built (A7a): `number`, `readout`; `slidingTangent`
  * exact: the shown value
*
  * Axes, NumberLine, NumberPlane, ComplexPlane, PolarPlane
  * `mobject.graphing.coordinate_systems`; `mobject.graphing.number_line`
  * partial: plot panels; no free number plane in plane figures
  * F2a
  * R-03 VectorOnGrid
  * exact: lines and ticks
*
  * Function graphs, parametric and implicit curves
  * `mobject.graphing.functions`
  * partial: function series
  * F2b (implicit curves by the contour builder)
  * R-14 SineCosinePlot
  * as Table 2
*
  * BarChart
  * `mobject.graphing.probability`
  * present: `Series.bars`
  * R4
  * gallery: bars
  * exact: the values
*
  * Area under a graph, Riemann rectangles, secant and tangent helpers
  * `mobject.graphing.coordinate_systems` (methods of Axes)
  * partial: areas and bars
  * F2b
  * R-16 AreaAndRectangles
  * exact for rational data
*
  * VectorField, ArrowVectorField, StreamLines
  * `mobject.vector_field`
  * absent
  * F2b (fields); stream lines as sampled curves
  * G-11 Slope field
  * exact: the vectors on the grid; stream lines: illustration
*
  * Graph and DiGraph with layouts
  * `mobject.graph`
  * present: `PILean.Graph`, `FinGraph`
  * R3, F4
  * G-20 Fano plane
  * exact: nodes and edges
*
  * Table, Matrix and their cell access
  * `mobject.table`; `mobject.matrix`
  * present: `Logic.table`, `Logic.matrix` with a name for each entry; Cayley tables, `CellPlot`
  * F5 (matrix of nodes), C2
  * X-04 Quaternion and alternating groups; built (F5): `picture-logic-matrices`
  * exact: the entries
*
  * ImageMobject
  * `mobject.types.image_mobject`
  * partial: `Image` values
  * C1 (`Elem.raster`)
  * R-04 RasterGradient
  * exact: the pixel data and the frame, as data; the drawn raster: illustration
*
  * SVGMobject (import of an SVG file)
  * `mobject.svg.svg_mobject`
  * absent
  * not supported this round: no importer
  * none
  * none
*
  * Union, Intersection, Difference, Exclusion
  * `mobject.geometry.boolean_ops`
  * partial: two disks
  * C1 (`Picture.Boolean`)
  * R-05 PathBooleans
  * as the BooleanOperations row
*
  * VGroup and layout helpers (arrange, next to, align, move to)
  * `mobject.types.vectorized_mobject`; Mobject methods
  * partial: groups; label placement
  * C1 (scopes, anchors, positioning)
  * R-10 GroupToTarget
  * position only for text; exact for shapes
*
  * Colors, gradients on one object, opacity
  * `utils.color`; VMobject styling
  * present: `PILean.Color`, paints, opacity
  * S1, C1
  * R-07 SquareTour
  * choice only
*
  * Three-dimensional objects and surfaces
  * `mobject.three_d`
  * absent
  * not supported this round: no 3D
  * none
  * none
:::

## Outputs
%%%
tag := "range-table-6-6-4-outputs"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Animated SVG for the web, no script needed
  * not in Manim (PILean's own)
  * present: SMIL writers (`Anim.Animation.toSvg`, `Plane.MotionPlan`)
  * A2 (`Scene.Web`)
  * every reel scene; built (A2): `Scene.web` (checks of `PILeanTest/SceneWeb.lean`), shown in a
    page with the player (`Trust.SceneFigure`, `verso/manual`)
  * tested only: snapshot against the picture drawn directly at every boundary and inside every
    segment
*
  * Play, pause and scrub controls on a page
  * not in Manim
  * partial: explorers have previous, play, next and a slider; animations have none
  * A2 (standard controls on every animation; the animation still plays with scripts off)
  * every reel scene
  * tested only
*
  * Reduced-motion poster
  * not in Manim
  * present: `Animation.poster`, `prefers-reduced-motion` rule
  * kept (A2)
  * every reel scene
  * exact: the poster is the picture at a stated time
*
  * Key-frame motions of today as a clip of a scene, with the same output bytes
  * not in Manim (PILean's own)
  * present: `Plane.Motion`, `Plane.MotionPlan`
  * A1 (kept; their files stay the same)
  * P-01 ExactClock
  * exact: the key poses, as today; the files: tested equal byte for byte
*
  * GIF
  * Output settings (`--format gif`)
  * present: `FrameSeq.toGif` (writer and reader)
  * A3 (bake from a scene)
  * every reel scene; built (A3): `Scene.toGif`
  * exact: the picture of frame `i` is the scene at time `i / fps`; pixels and file: tested only
*
  * Animated PNG
  * not in Manim
  * present: `FrameSeq.toApng`
  * A3
  * every reel scene; built (A3): `Scene.toApng`
  * as GIF
*
  * PNG sequence
  * Output settings (`--format png`)
  * present: `Scene.writePngs`, `Scene.toPngs`
  * A3 (incremental and parallel drawing, byte-equal to a naive redraw)
  * P-05 FrameExactVideo; built (A3): the draw of changed parts in tasks, byte-equal to the plain
    draw on the sample scenes
  * as GIF
*
  * Video with exact frames (QuickTime, Animation codec)
  * Output settings (`--format mov`; Manim calls an outside encoder)
  * present: `FrameSeq.toMov`, `Scene.toMov`
  * A4 (written in Lean; read back by an independent Lean reader)
  * P-05 FrameExactVideo; built (A4): `Scene.toMov`
  * tested only: the stored frame `i` decodes to the baked frame `i` (round trip by an independent
    reader); frame times as in the GIF row
*
  * Compressed video that plays everywhere (H.264 in MP4, or WebM)
  * Output settings (`--format mp4`, `--format webm`)
  * partial: built in A14, in part: H.264 in MP4 (`FrameSeq.toMp4`, `Scene.toMp4`), which not every
    player opens; no WebM
  * A14: `Scene.toMp4`; a file that every player opens, and WebM, are not built
  * P-05 FrameExactVideo; built (A14): `Scene.toMp4`
  * tested only
*
  * Transparent background video
  * Output settings (`--transparent`)
  * present: `Scene.toMov` with alpha
  * A4 (the Animation codec holds alpha)
  * P-05 FrameExactVideo (variant); built (A4)
  * tested only
*
  * Slides: one page or numbered still for each named break
  * not in Manim core (the plugin manim-slides)
  * present: `Scene.toSlides`, `Scene.writeSlides`
  * A8 (PDF pages in `Pdf.Write`, numbered stills)
  * P-05 FrameExactVideo; built (A8)
  * exact: the picture of page `k` is the scene at the time of break `k`; the file: tested only
*
  * Last frame as a still
  * Output settings (`-s`)
  * present: poster SVG and PNG
  * kept (A2, A3)
  * every reel scene
  * exact: the time of the still
*
  * Light and dark from one scene file
  * not in Manim
  * partial: a motion is drawn in the light or in the dark style (`Style.light`, `Style.dark`,
    roles), and a page restyles an inline picture (`Style.darkColourPairs`); no animated file holds
    both
  * A2, S1
  * P-03 OneFileTwoThemes
  * choice only: roles as data
*
  * Frame rate and resolution presets
  * Output settings (quality flags)
  * partial: `Animation.fps`, sizes by the caller
  * A3, A4
  * P-05 FrameExactVideo
  * exact: frame times are `i / fps`
*
  * A scene linked to a theorem, with a standing for each clip
  * not in Manim
  * partial: motions are build outputs with key stills (`PILean.Trust.Motion`)
  * A9 (`Trust.Scene`: a table of clips, each linked or an illustration)
  * P-02 SortingStrands
  * exact: what each linked clip's theorem states; illustration clips are named as such
:::

# Table 7: Mathlib Figures
%%%
tag := "range-table-7-mathlib-figures"
%%%

The optional package `pilean-mathlib` states figures in the terms of Mathlib. The planned work adds
a mechanism that draws a figure from a Mathlib term (package X0). The mechanism computes the data of
the figure from the term. It generates the theorem that the figure agrees with the term, and the
kernel checks that theorem. It does not use `native_decide`. If the kernel cannot check the theorem,
the build reports this and the figure gets a weaker standing. The Mathlib names in this table are in
Mathlib at the revision that the plan uses (`fc4f59e5`), and the statements of the declarations of
the showpieces were read there. A Mathlib object that uses real numbers cannot be computed. For such
an object, the binding contains a proof that the figure agrees with the object (open question 7).

## Kinds of the Draw-From-Term Mechanism
%%%
tag := "range-table-7-7-1-kinds-of-the-draw-from-term-mechanism"
%%%

In this table, the column "Reference" gives the Mathlib object and the binding that reads it.

:::table +header
*
  * Capability
  * Reference
  * PILean today
  * This round
  * Planned example
  * What a link can state
*
  * Finite simple graphs
  * a `SimpleGraph` on a finite type by `FinGraph.ofGraph`; `SimpleGraph (Fin n)` by
    `FinGraph.ofSimpleGraph`
  * present: any vertex type with a `FinEnum`, with a theorem for every graph
  * X0, X1
  * X-01 Graph families
  * exact: an edge is drawn exactly when `G.Adj` holds
*
  * Finite directed graphs
  * `Digraph (Fin n)` by `ofDigraph`
  * present (by hand)
  * X0, X1
  * X-01 Graph families (variant)
  * exact: the edges
*
  * Finite orders (Hasse diagrams)
  * a finite order by `FinPoset.of`; an order with `Fin n ≃ α` by `FinPoset.ofOrder`
  * present: any finite order with a decidable `≤`; divisors of 60 and 360, subsets, subgroups
  * X0, X1
  * existing: divisors of 60
  * exact: an edge joins `a` to `b` exactly when `a ⋖ b`
*
  * Finite groups: Cayley tables
  * a `Mul` with `Fin n ≃ G` by `FinMagma.ofMul`
  * present (by hand): `DihedralGroup 4`
  * X0, X1
  * X-04 Quaternion and alternating groups
  * exact: cell `(a, b)` holds `a * b`
*
  * Finite groups: Cayley graphs
  * `FinMagma.ofMul` with generators
  * present (by hand)
  * X0, X1
  * X-04 Quaternion and alternating groups
  * exact: every arrow joins `g` to `g * s`
*
  * Subgroup lattices
  * `Subgroup G` by `FinMagma.subgroupLattice`
  * present: any finite group, with the indices and the classes of conjugate subgroups; figures for
    `DihedralGroup 4` and `DihedralGroup 6`
  * X0, X1
  * X-04 Quaternion and alternating groups
  * exact: all subgroups, each once; edges are `⋖`; decidable: which are `Normal`
*
  * Permutations
  * `Equiv.Perm (Fin n)` by `ofPerm`
  * present (by hand): cycles, wiring
  * X0, X1
  * P-02 SortingStrands
  * exact: arrows are `σ a = b`; crossings are the inversions
*
  * Young diagrams and partitions
  * `YoungDiagram` by `ofYoungDiagram`; `Nat.Partition` by `ofPartition`
  * present (by hand)
  * X0, X1
  * G-19 Young's lattice
  * exact: the cells
*
  * Semistandard tableaux
  * `SemistandardYoungTableau` by `ofSSYT`
  * present (by hand)
  * X0, X1
  * existing: highest-weight tableau
  * exact: the entries
*
  * Dyck words and lattice paths
  * `DyckWord` by `ofDyckWord`
  * present (by hand)
  * X0, X1
  * X-02 Catalan objects
  * exact: the steps
*
  * Finite set systems (Venn diagrams)
  * `Finset (Fin n)` by `ofFinsets`
  * present (by hand)
  * X0, X1
  * existing: multiples of 2, 3, 5
  * exact: each element is inside exactly the circles of the sets it belongs to
*
  * Commutative diagrams with a realisation
  * a category by `CommDiagram.Realisation` (`squareRealisation`, `triangleRealisation`,
    `shortExactRealisation`)
  * present (by hand): a square in `Type`, a short exact sequence
  * X0, X1
  * X-11 Snake lemma
  * exact: the drawn arrows are the realisation's morphisms; the claimed paths commute there
*
  * Certified plots of real functions
  * a real function with an approximant, by `CertifiedPlot`
  * present (by hand): exp, cos, log, arctan, square root, sine
  * X0, X1
  * X-09 Bernstein approximation
  * exact: the vertices; proved: the polyline is vertically within a stated bound of the function
    over the whole interval
*
  * Sequences of natural numbers
  * a function `ℕ → ℚ` equal to a Mathlib function (`Nat.totient`, `Nat.primeCounting`,
    `ArithmeticFunction.sigma`)
  * present (by hand)
  * X0, X1
  * X-06 Sums of two squares
  * exact: the points are `(n, f n)`
*
  * Grids of numbers with a marked predicate
  * a decidable predicate (`Nat.Prime`, `legendreSym`)
  * present (by hand): Ulam spiral, residues
  * X0, X1
  * X-03 Pascal mod 2
  * exact: a cell is marked exactly when the predicate holds
*
  * Lattices of the plane
  * `Submodule.span ℤ` of two vectors
  * present (by hand): a lattice, the Gaussian primes
  * X0, X1
  * existing: Gaussian primes
  * exact: the dots are the lattice points of the window, each once
*
  * Zeros and poles
  * `Polynomial ℚ` by `ofCoeffs`, roots over the complex numbers
  * present (by hand)
  * X0, X1
  * G-13 Phase portrait
  * exact: `Polynomial.rootMultiplicity` of each mark; every complex root is marked
*
  * Explorers over a grid of parameters
  * a family of terms, one for each grid point
  * present (by hand): `cayleyExplorer`, `latticeExplorer`
  * X0, X1
  * X-01 Graph families
  * exact: the statement holds for every point of the grid
*
  * Trees
  * Mathlib's `BinaryTree` by `BinTree.ofBinaryTree`; a `SimpleGraph` with `IsTree` by
    `Forest.ofTree`
  * present
  * X0 (new binding)
  * X-02 Catalan objects
  * exact: the parent links
*
  * Quivers
  * Mathlib's `Quiver` on a finite type by `FinQuiver.ofQuiver`
  * present
  * X0 (new binding)
  * manual: Kronecker quiver
  * exact: vertices and arrows
*
  * Polyominoes
  * a `Finset (ℤ × ℤ)` (no Mathlib definition of a polyomino was found)
  * absent (core `Polyomino` exists)
  * X0 (new binding)
  * X-02 Catalan objects (variant)
  * exact: the cells
*
  * Exact plane points
  * `Affine.Triangle K (K × K)` for `K = ℚ` or `K = ℚ(√d)`
  * present: triangles with their centers and circles, each proved to be the one of Mathlib in
    `EuclideanSpace ℝ (Fin 2)`
  * X0 (new binding)
  * X-08 Triangle centers
  * exact: the drawn point is the Mathlib point (by a coordinate lemma of the binding; open
    question 7)
*
  * Probability mass functions
  * `PMF` on a finite type with rational masses
  * absent
  * X0 (new binding)
  * manual: binomial distribution (`PMF.binomial`)
  * exact: each bar's height is the mass, when the masses are rational (the masses of a `PMF` are
    extended non-negative reals, so the agreement needs a lemma of the binding; open question 7)
*
  * 2 by 2 matrices acting on the plane
  * `Matrix (Fin 2) (Fin 2) ℚ`
  * absent
  * X3
  * X-07 Matrix on the grid
  * exact: each image point is the matrix applied to the lattice point
*
  * Finite automata
  * `DFA`, `NFA`, `εNFA` by `Automaton.ofDFA`, `Automaton.ofNFA`, `Automaton.ofεNFA`
  * present
  * X0 (new binding)
  * G-39 DFA
  * exact: the drawn automaton accepts exactly the words of the Mathlib automaton
*
  * Simplicial complexes
  * `PreAbstractSimplicialComplex` with positions for its vertices; `Geometry.SimplicialComplex`
    from the picture to Mathlib only
  * present for faces of at most three vertices; a larger face is a problem of the picture
  * X0 (new binding)
  * existing: border of the octahedron
  * exact: the drawn vertices, edges and triangles are the faces
*
  * Dynkin diagrams from Cartan matrices
  * `CartanMatrix` by `Matrix.dynkin`; `CoxeterMatrix` by `CoxeterMatrix.diagram`
  * present
  * X0 (new binding)
  * existing: E8 and the named Cartan matrices
  * exact: a line for each entry that is not zero, and the marks of the entries
:::

## The Twelve Showpieces
%%%
tag := "range-table-7-7-2-the-twelve-showpieces"
%%%

Each showpiece is one page of the Mathlib gallery (package X5). The standing in the table is the
standing that the checklist expects. The check gives the standing when the build makes the
showpiece.

:::table +header
*
  * Showpiece
  * Mathlib declarations
  * Picture
  * Package
  * Standing expected
  * What the link states
*
  * X-01 Graph families explorer
  * `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `completeBipartiteGraph` (on a sum type;
    drawn through an equivalence with `Fin n`), `SimpleGraph.circulantGraph`,
    `SimpleGraph.turanGraph`, `SimpleGraph.hasse`, `⊤ : SimpleGraph (Fin n)`
  * an explorer: family on the steps, `n` on the slider
  * X2
  * linked
  * for every grid point, an edge is drawn exactly when the Mathlib graph has it
*
  * X-02 Catalan objects
  * `catalan`, `DyckWord`, `DyckWord.card_dyckWord_semilength_eq_catalan`,
    `BinaryTree.treesOfNumNodesEq`, `BinaryTree.treesOfNumNodesEq_card_eq_catalan`,
    `catalan_eq_centralBinom_div`
  * all Dyck paths and all binary trees of size `n` side by side, `n` up to 4
  * X2
  * linked
  * the drawn trees are exactly the elements of `treesOfNumNodesEq n`, each once, and the drawn
    paths are exactly the Dyck words of semilength `n`, each once; the number of each is `catalan n`
*
  * X-03 Pascal mod 2
  * `Nat.choose`, `Choose.choose_modEq_choose_mod_mul_choose_div_nat` (Lucas' theorem, for a prime
    modulus)
  * the first 64 rows of Pascal's triangle, odd entries filled
  * X2
  * linked
  * cell `(n, k)` is filled exactly when `Nat.choose n k` is odd; Lucas' theorem is cited, not drawn
*
  * X-04 Quaternion and alternating groups
  * `QuaternionGroup 2`, `alternatingGroup (Fin 4)`, `Subgroup.Normal`
  * Cayley table, Cayley graph and subgroup lattice of each
  * X2
  * linked
  * the table holds the products; the lattice holds all subgroups; normal ones are in color
*
  * X-05 Burnside necklaces
  * `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`, `MulAction.orbitRel`, the rotation
    action of `Multiplicative (ZMod n)` on the colorings `Fin n → Fin k`
  * all necklaces of `n` beads in `k` colors, one for each orbit, with the count
  * X3
  * linked
  * the drawn necklaces are one from each orbit of the rotation action; the number of orbits times
    `n` is the sum of the numbers of fixed colorings, which is Burnside's formula as Mathlib states
    it
*
  * X-06 Sums of two squares
  * `Nat.Prime.sq_add_sq`, `Nat.eq_sq_add_sq_iff`
  * a grid of `1` to `400`, marked where `n = x² + y²`; the lattice circle for one `n`
  * X3
  * linked
  * a cell is marked exactly when `n` is a sum of two squares; the two theorems are cited beside it
*
  * X-07 Matrix on the grid
  * `Matrix (Fin 2) (Fin 2) ℚ`, `Matrix.mulVec`, `Matrix.det`
  * an animation: the unit grid and the unit square carried to their images
  * X3
  * linked for the end poses and for every rational time; the web playback between key times is
    tested, not proved
  * the pose at time `t` is the stated combination of the identity and the matrix; the shown number
    is `Matrix.det`; that its absolute value is the area of the image square is cited, not proved
    for the picture
*
  * X-08 Triangle centers
  * `Affine.Simplex.centroid`, `Affine.Simplex.circumcenter`, `Affine.Triangle.orthocenter`,
    `Affine.Simplex.incenter`, `Affine.Simplex.ninePointCircle`, `Affine.Simplex.eulerPoint`,
    `Affine.Triangle.orthocenter_eq_smul_vsub_vadd_circumcenter`
  * a triangle with its centers, the Euler line and the nine-point circle
  * X3
  * linked for the points whose coordinate lemma the binding proves (the Mathlib points are
    noncomputable real points, so nothing is evaluated: open question 7); the fifth standing if a
    point is given by an enclosure
  * each drawn point is the Mathlib point of the triangle; the orthocenter is the point that
    Mathlib's identity gives from the centroid and the circumcenter, so the three are on one line
*
  * X-09 Bernstein approximation
  * `bernsteinPolynomial`, `bernsteinApproximation`, `bernsteinApproximation_uniform`
  * an explorer over `n`: a function and its Bernstein polynomials
  * X4
  * linked, for a function whose values at the points `k / n` are rational (the agreement with the
    real-valued `bernsteinApproximation` needs a lemma of the binding: open question 7)
  * the plotted values on the grid are those of `bernsteinApproximation n f`; nothing is stated
    between samples; the convergence theorem is cited, not drawn
*
  * X-10 Riemann sums
  * `BoxIntegral.integralSum`, `intervalIntegral`
  * an explorer over the number of parts: rectangles under a curve, with the sum
  * X4
  * linked for the rectangles and the sum as rational data; the equality with
    `BoxIntegral.integralSum` (boxes in `Fin 1 → ℝ`, a tagged prepartition) needs a lemma of the
    binding (open question 7); the fifth standing if the curve is a floating plot
  * each rectangle's height is the function at its tag; the shown sum is the Riemann sum
*
  * X-11 Snake lemma
  * `CategoryTheory.ShortComplex.SnakeInput`, `SnakeInput.δ`, `SnakeInput.snake_lemma`
  * the two-row diagram with kernels, cokernels and the connecting map as a bent arrow
  * X4
  * linked
  * for every snake input, the drawn arrows are its morphisms and the squares commute (a
    realisation); the exactness of the six-term sequence is `snake_lemma`, cited
*
  * X-12 Modular fundamental domain
  * `ModularGroup.fd`, `ModularGroup.fdo`, `ModularGroup.exists_smul_mem_fd`, `UpperHalfPlane`
  * the domain with its boundary, the points `i` and `ρ`, and its translates
  * X4
  * the fifth standing: the boundary is exact, the tiling beyond it is an illustration
  * the boundary is the two lines of real part one half and minus one half and the arc of the unit
    circle between them, which bound the set `ModularGroup.fd` (its corners need root 3); the
    translates are an illustration
:::

# The Gallery List (Package G1)
%%%
tag := "range-the-gallery-list-package-g1"
%%%

The gallery list has 42 mathematical pictures that are known well. Public TikZ galleries show
pictures of these subjects. PILean makes each picture again from the mathematics, with its own
drawing. It uses no source code and no artwork of a different author. The column "Needs" gives the
packages whose features the picture uses, other than the core (C1, C2) and the themes (S1).

:::table +header
*
  * Id
  * Picture
  * Area
  * The mathematics it shows
  * Capabilities it exercises
  * Needs
*
  * G-01
  * Pythagoras by rearrangement
  * geometry
  * four equal right triangles in a square leave the area `c²` in one place and `a² + b²` in another
  * polygons with exact vertices, fills, right-angle marks, segment labels
  * F1
*
  * G-02
  * Nine-point circle and Euler line
  * geometry
  * midpoints, feet of altitudes and Euler points lie on one circle; three centers lie on one line
  * triangle centers, circle through points, incidences decided on exact data, automatic labels
  * F1
*
  * G-03
  * Inscribed angle theorem
  * geometry
  * an inscribed angle is half the central angle on the same arc
  * arcs, angle marks with labels, equal-angle marks, points on a circle
  * F1
*
  * G-04
  * Conics with foci and directrix
  * geometry
  * ellipse, parabola and hyperbola as loci with one focus-directrix rule
  * conic segments, loci, dashed construction lines, axes
  * F1
*
  * G-05
  * Desargues configuration
  * geometry
  * two triangles in perspective from a point are in perspective from a line
  * lines through exact points, intersections of lines, collinearity decided over the rationals
  * F1
*
  * G-06
  * Steiner chain by inversion
  * geometry
  * a ring of tangent circles between two circles is the image of a ring of equal circles
  * inversion of circles, tangent circles, clipping
  * F1
*
  * G-07
  * Pentagon construction
  * geometry
  * a regular pentagon by ruler and compass, with the golden ratio
  * compass traces, circle intersections, points in the rationals with root 5 or the fifth
    cyclotomic integers
  * F1
*
  * G-08
  * Tangent and secant lines
  * analysis
  * secants through a point of a graph approach the tangent
  * function plot, school axes, lines in data coordinates, direct labels
  * F2a
*
  * G-09
  * Epsilon-delta picture of a limit
  * analysis
  * a band of height two epsilon about the limit and the matching band of width two delta
  * bands, braces, custom ticks with LaTeX labels
  * F2a
*
  * G-10
  * Fourier partial sums of a square wave
  * analysis
  * partial sums approach a square wave, with overshoot at the jumps
  * several function series, legend inside the plot, step series
  * F2a
*
  * G-11
  * Slope field with solution curves
  * analysis
  * the direction field of the logistic equation and three solutions
  * slope field, curves over it, equilibria as lines
  * F2b
*
  * G-12
  * Contours with gradient
  * analysis
  * level curves of a saddle and its gradient field, orthogonal to them
  * contours by marching squares, vector field, color bar
  * F2b
*
  * G-13
  * Phase portrait of a rational function
  * analysis
  * the argument of a rational function as color, with its zeros and poles
  * raster inside a vector picture, exact overlay, color wheel legend
  * F2b
*
  * G-14
  * Polar curves
  * analysis
  * a rose, a cardioid and a lemniscate
  * polar axis, polar plots, equal units
  * F2b
*
  * G-15
  * Dynkin diagrams
  * algebra
  * the diagrams of the finite types A to G
  * Dynkin kind, multiple bonds with arrows, a matrix of small pictures
  * F3, F5
*
  * G-16
  * Root systems of rank 2
  * algebra
  * the root systems A1 x A1, A2, B2 and G2 with a Weyl chamber
  * exact roots, arrows from the origin, a shaded sector
  * F3
*
  * G-17
  * Galois correspondence
  * algebra
  * the subfields of the splitting field of `x⁴ − 2` beside the subgroups of its Galois group
  * two Hasse diagrams, arrows between them, sloped index labels, fit boxes
  * R5, F4
*
  * G-18
  * Free group Cayley graph
  * algebra
  * the Cayley graph of the free group on two generators, to depth 5
  * recursion with scaled scopes, exact transforms, color by generator
  * F3
*
  * G-19
  * Young's lattice
  * algebra
  * partitions ordered by inclusion, each node drawn as its Young diagram
  * small pictures as nodes, Hasse layout, node anchors
  * R5, F4
*
  * G-20
  * Fano plane
  * combinatorics
  * seven points and seven lines, one of them drawn as a circle
  * exact points, a circle through three points, node shapes
  * F1, F4
*
  * G-21
  * Hockey-stick identity
  * combinatorics
  * a diagonal run of Pascal's triangle sums to the entry below its end
  * matrix of nodes, highlighted cells, a fit shape around a run
  * F5
*
  * G-22
  * Stern-Brocot tree
  * number theory
  * every positive fraction once, by mediants
  * tree layout with LaTeX fractions in nodes, multipart nodes
  * F5
*
  * G-23
  * Ford circles
  * number theory
  * circles over the fractions `p/q` of radius `1/(2q²)`; neighbors of a Farey sequence are tangent
  * exact rational circles, tangency decided exactly, number line
  * F1, F2a
*
  * G-24
  * Lozenge tiling of a hexagon
  * combinatorics
  * a tiling by three kinds of rhombus, read as a stack of cubes
  * exact tiles on the triangular lattice, pattern fills, cover check
  * F3
*
  * G-25
  * Trefoil and figure-eight knots
  * topology
  * the two simplest knots as diagrams with crossings
  * knot table (the prime knots up to seven crossings), cross-over gaps, smooth cubic strands
  * F3
*
  * G-26
  * Torus as a square
  * topology
  * the torus, the Klein bottle and the projective plane as squares with identified edges
  * arrow tips in the middle of a path, edge names, text along a path
  * C1 only
*
  * G-27
  * Braid and its closure
  * topology
  * a braid on three strands and the link that its closure gives
  * braid kind, over and under crossings, closing arcs
  * F3
*
  * G-28
  * Simplicial complex with star and link
  * topology
  * the star and the link of a vertex in a small complex
  * faces with opacity, even-odd fills, highlighted subcomplex
  * F3
*
  * G-29
  * Hyperbolic tiling in the disk
  * topology
  * the tiling of the Poincaré disk by regular heptagons, three at each vertex
  * circle arcs orthogonal to the unit circle, clipping, illustration standing
  * F3
*
  * G-30
  * Commutative cube
  * category theory
  * a cube of objects whose six faces commute
  * grid helper, cross-over gaps, description labels, dotted arrows
  * F4
*
  * G-31
  * Pullback square
  * category theory
  * the universal property of a pullback: a cone factors through it by one arrow
  * corner mark, dashed arrow, bent arrows with out and in angles
  * F4
*
  * G-32
  * Zig-zag identities as string diagrams
  * category theory
  * the two triangle identities of an adjunction as string diagrams
  * string diagram kind, caps and cups, equality between pictures
  * F3
*
  * G-33
  * 2-cells and pasting
  * category theory
  * horizontal and vertical composites of natural transformations, and the interchange law
  * 2-cells, bent parallel arrows, double arrows, shifted arrows
  * R5, F4
*
  * G-34
  * Lattice-point count
  * number theory
  * Eisenstein's count of lattice points under a diagonal, as used for quadratic reciprocity
  * lattice dots, a rectangle with its diagonal, braces, two shaded triangles
  * F3
*
  * G-35
  * Times table on a circle
  * number theory
  * chords from `k` to `2k mod n` on a circle of `n` points envelop a cardioid
  * many exact chords, points on a circle, an explorer over the multiplier
  * F1
*
  * G-36
  * Normal density with shaded tail
  * probability
  * the standard normal density, the area beyond two standard deviations shaded
  * smooth curve, fill between, ticks at given places with LaTeX labels
  * F2a, F2b
*
  * G-37
  * Reflection principle
  * probability
  * a walk that reaches a level, and its reflection after the first hit
  * lattice paths, a reflected dashed path, a level line
  * R5, F1
*
  * G-38
  * Markov chain
  * probability
  * a chain of four states with its transition probabilities and stationary distribution
  * graph with loops and bent edges, edge labels, a bar plot beside it
  * F4, F2a
*
  * G-39
  * DFA
  * logic and computer science
  * the automaton that accepts binary numerals divisible by 3
  * automaton kind, start arrow, double circle for accepting states, loops
  * F3
*
  * G-40
  * Sorting network
  * logic and computer science
  * a network of comparators that sorts four inputs
  * horizontal wires, vertical comparators, hv and vh corners
  * C1 only
*
  * G-41
  * Petri net
  * logic and computer science
  * a small net of places and transitions with tokens
  * positioning by distance, node shapes, fit box on a background layer, chains
  * F5
*
  * G-42
  * Venn regions by Boolean operations
  * logic and computer science
  * the eight regions of three sets, each shaded as a Boolean combination
  * path union, intersection and difference (the outline of the result computed and tested for two
    disks; its proof in B1); fill rules
  * C1 only
:::

# The Reel List (Package A11)
%%%
tag := "range-the-reel-list-package-a11"
%%%

The reel has one scene for each two-dimensional example of the Manim gallery, and five scenes of
PILean.

## Scenes that Match Manim's Two-Dimensional Gallery Examples
%%%
tag := "range-the-reel-list-package-a11-scenes-that-match-manim-s-two-dimensional-gallery-examples"
%%%

Each scene shows the same idea as the Manim example, with the drawing of PILean. The five 3D
examples of the Manim gallery have no scene. Scene R-21 does not contain the warp of its example.

:::table +header
*
  * Id
  * Scene
  * Manim example
  * What it shows
  * Features
*
  * R-01
  * LogoAssembly
  * ManimCELogo
  * the PILean mark put together from three shapes and a formula letter
  * shapes, radial paint, LeAnTeX letter, draw-border-then-fill
*
  * R-02
  * BraceOnSegment
  * BraceAnnotation
  * a slanted segment with a brace and its length
  * brace decoration, labels by anchor
*
  * R-03
  * VectorOnGrid
  * VectorArrow
  * a vector from the origin on a number plane, with its coordinates
  * grid, arrow tips, labels
*
  * R-04
  * RasterGradient
  * GradientImageFromArray
  * a gray ramp made from an array of integers, in a frame
  * raster element, fit box
*
  * R-05
  * PathBooleans
  * BooleanOperations
  * two ellipses and their union, intersection, difference and exclusion
  * path Boolean operations, fill rules
*
  * R-06
  * DotOnShapes
  * PointMovingOnShapes
  * a circle is drawn, a dot goes round it, then turns about another point
  * progressive drawing, motion along a path, exact turn
*
  * R-07
  * SquareTour
  * MovingAround
  * a square slides, changes to another theme color, grows and turns
  * clips in sequence, color between theme colors
*
  * R-08
  * OpeningAngle
  * MovingAngle
  * a ray turns and the angle mark with its label follows
  * tracker, dependent elements
*
  * R-09
  * LinkedDots
  * MovingDots
  * two dots move on their own; the segment between them follows
  * two trackers, dependent segment
*
  * R-10
  * GroupToTarget
  * MovingGroupToDestination
  * a row of dots shifts so that one named dot lands on a target
  * group act with a computed vector
*
  * R-11
  * FormulaFrameBox
  * MovingFrameBox
  * a box goes from one factor of a product rule to the other
  * named formula parts, fit box, morph of the box
*
  * R-12
  * SpinningLine
  * RotationUpdater
  * a line turns forward and then back
  * exact turns, two clips
*
  * R-13
  * DotWithTrail
  * PointWithTrace
  * a dot moves and turns; its trail stays
  * trail of a tracked point
*
  * R-14
  * SineCosinePlot
  * SinAndCosFunctionPlot
  * sine and cosine on axes with ticks at multiples of pi and a marked line
  * plot, LaTeX ticks, annotation (a still)
*
  * R-15
  * MinimumSeeker
  * ArgMinExample
  * a dot slides down a parabola to its minimum
  * tracker, dot on a graph
*
  * R-16
  * AreaAndRectangles
  * GraphAreaPlot
  * two curves, the area between them and Riemann rectangles
  * fill between, bars (a still)
*
  * R-17
  * RectangleUnderHyperbola
  * PolygonOnAxes
  * a rectangle with a corner on `x y = k` changes shape; its area stays `k`
  * tracker, dependent polygon, changing number
*
  * R-18
  * LineGraph
  * HeatDiagramPlot
  * a line through data points with labeled axes
  * data line with markers (a still)
*
  * R-19
  * CameraFollowsGraph
  * FollowingGraphCamera
  * the view zooms in and follows a dot along a curve, then zooms out
  * camera clips
*
  * R-20
  * ZoomedInset
  * MovingZoomedSceneAround
  * a magnified inset of a detailed figure, moved and resized
  * zoomed inset
*
  * R-21
  * Opening
  * OpeningManim
  * a title and a formula are written, the title changes, a grid appears; the warp of the Manim
    example is left out (warps are not supported this round)
  * formula writing, matching morph, lagged starts
*
  * R-22
  * SineFromCircle
  * SineCurveUnitCircle
  * a dot goes round the unit circle and its height draws the sine curve
  * tracker, trail, dependent segments
:::

## Scenes of PILean's Own
%%%
tag := "range-the-reel-list-package-a11-scenes-of-pilean-s-own"
%%%

These scenes show what the scene model of PILean does and Manim does not.

:::table +header
*
  * Id
  * Scene
  * What it shows
  * Features
*
  * P-01
  * ExactClock
  * a clock whose hands are at the exact fraction of a turn at every rational time, with the theorem
    beside it
  * exact times and poses; a linked scene
*
  * P-02
  * SortingStrands
  * a permutation is sorted by adjacent swaps; each key picture is a wiring diagram whose crossings
    are the inversions left
  * a scene linked clip by clip to theorems (package A9)
*
  * P-03
  * OneFileTwoThemes
  * one scene file shown in the light and in the dark theme, with a color change between named theme
    colors
  * light and dark from one file
*
  * P-04
  * PentagonTurns
  * a pentagon in the fifth cyclotomic integers turns by fifths of a turn and arrives exactly
  * exact algebraic poses; arrival by equality, with no tolerance
*
  * P-05
  * FrameExactVideo
  * one scene as web SVG, GIF, video and slides; frame `i` of each is the picture at time `i / fps`
  * all outputs from one value; exact frame times
:::

# Counts
%%%
tag := "range-counts"
%%%

These are the counts of the rows of the tables on this page. The column "Delivered this round"
counts the rows that name a package. These include the rows with the word "kept".

:::table +header
*
  * Table
  * Rows
  * Present today
  * Partial today
  * Absent today
  * Delivered this round
  * Not supported this round
*
  * Table 1: TikZ and PGF core
  * 205
  * 138
  * 20
  * 47
  * 186
  * 19
*
  * Table 2: pgfplots
  * 73
  * 39
  * 2
  * 32
  * 60
  * 13
*
  * Table 3: tikz-cd
  * 59
  * 51
  * 4
  * 4
  * 57
  * 2
*
  * Table 4: tkz-euclide
  * 82
  * 71
  * 9
  * 2
  * 80
  * 2
*
  * Table 5: specialized mathematical pictures
  * 41
  * 31
  * 2
  * 8
  * 38
  * 3
*
  * Table 6: Manim Community
  * 115
  * 60
  * 32
  * 23
  * 97
  * 18
*
  * Table 7: Mathlib figures
  * 27
  * 24
  * 0
  * 3
  * 27
  * 0
*
  * All capability tables
  * 602
  * 414
  * 69
  * 119
  * 545
  * 57
:::

The other lists contain 12 Mathlib showpieces, 42 gallery pictures, 22 reel scenes that match the
Manim gallery, and 5 scenes of PILean. The Manim gallery has 27 examples: 22 have a scene, and 5 are
three-dimensional.

# Decisions and Open Questions
%%%
tag := "range-questions"
%%%

The file {sourceFile}`docs/TIKZ-RANGE.md` ends with the decisions of scope
and with numbered questions that are open. Each question has a recommended answer. The questions
are about the unit of angles in an exact picture, the size of the gallery list, rows that are not
in the accepted lists, the rate functions of Manim, and the showpieces that use real numbers of
Mathlib.
