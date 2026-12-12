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

The tables on this page mirror the tables of the file {sourceFile}`docs/TIKZ-RANGE.md`. That
file also contains the questions that the owner of the project answers before the work starts.
The names of the packages (C1, F2, A7 and the others) are the names in the plan of the work.

# How to Read the Tables
%%%
tag := "range-read"
%%%

Each row is one capability. The tables have these columns:

* *Capability* tells what the user of the reference tool looks for.
* *Reference* gives the source, and the name of its section, library or example.
* *PILean today* is `present`, `partial` or `absent`, with the module or the declaration. The
  value `partial` has one of these meanings: a part of the capability is in the library, the
  capability is in only one kind of picture, or the capability is only on the canvas, which uses
  floating point.
* *This round* gives the package that supplies the capability. The word "kept" tells you that the
  capability is in the library now and that the package moves it to the new core. If no package
  supplies the capability, the cell contains "not supported this round" and the reason.
* *Planned example* gives the picture or the animation that will show the capability. An
  identifier that starts with `G-` is a picture of the gallery list. An identifier that starts
  with `R-` or `P-` is a scene of the reel list. An identifier that starts with `X-` is a
  Mathlib showpiece. The words "S1 style sheet" refer to the style-sheet page of package S1. On
  that page, a chart shows each variant of an arrow tip, a pattern, a decoration, a shape or a
  rate. The words "none needed" tell you that the capability is the Lean language
  itself, or that it has nothing of its own to show.
* *What a link can state* tells what a theorem that is linked to a picture can state about the
  part of the picture that uses the capability.

The last column is strict. A label that says more than the proof shows is the most dangerous
defect of this project. The last column uses these words:

:::table +header
*
  * Word
  * Meaning
*
  * exact
  * The theorem can state the data exactly. The data are coordinates in the exact point type of
    the picture (rational numbers, or an exact field such as `QSqrt d`), lists of marks, and
    incidences.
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
    state the balls. It cannot state an exact value.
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

A figure has one of the standings `linked`, `partial`, `conditional` and `illustration`. A fifth
standing is for a picture that mixes exact parts and floating-point parts. The name of the fifth
standing is not chosen at this time, so this page writes "the fifth standing".

# Rows Marked Not Supported This Round
%%%
tag := "range-not-supported"
%%%

The plan of the work excludes these items:

1. All work in three dimensions. This includes the `3d` and `perspective` libraries of TikZ, the
   surfaces and the 3D axes of pgfplots, and the 3D scenes, objects and five 3D gallery examples
   of Manim.
2. The layout of a knot from an arbitrary code.
3. Hyperbolic tilings that are exact and can be the subject of a proof. PILean draws hyperbolic
   tilings as illustrations.
4. Contours that ball arithmetic certifies. Contours have exact signs at the points of the grid.
5. TikZ syntax, and an importer of TikZ.

The checklist adds these items. The owner of the project can accept each item or put it back
into the work:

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
12. In pgfplots: ternary axes, Smith charts, tieline plots, date axes, units, axis
    discontinuities, ColorBrewer palettes and clickable plots.
13. Feynman-style graphs as a kind of picture.
14. Outputs: PostScript, EPS and DVI, and a compressed video that all players can play. The plan
    has a later package (A14) for that video.
15. In Manim: easings that use sine, exponential or elastic functions, text in system fonts, the
    `Code` object, `AnimatedBoundary`, the flash with a stroke that becomes thin, sound, and live
    interaction.
16. In TikZ: relative coordinates with a rotation along the path, references to the nodes of
    other pictures, and the ampersand syntax and other syntax helpers of tikz-cd.
17. Mathlib bindings for `DFA`, `Geometry.SimplicialComplex` and `CartanMatrix`. The work
    supplies the core kinds. The bindings can come in a later round.

# Table 1: TikZ and PGF Core
%%%
tag := "range-table-1-tikz-and-pgf-core"
%%%

The references are the names of sections and libraries of the TikZ and PGF manual (tikz.dev). The
table has one part for each area of that manual.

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
  * C1 sample picture 1; G-05 Desargues
  * exact: every end point
*
  * Horizontal-then-vertical and vertical-then-horizontal line-to
  * Path Specifications, Horizontal and Vertical Lines
  * absent (graph routes have orthogonal edges, no path operation)
  * C1 (`Seg` hv and vh)
  * G-40 Sorting network
  * exact: both ends and the corner
*
  * Cubic curve-to with one or two control points
  * Path Specifications, The Curve-To Operation
  * partial: `Path.cubicTo` and `quadTo` (floating); `CommDiagram` samples its curves at exact
    parameters
  * C1 (`Seg.quad`, `Seg.cubic`), R5
  * C1 sample picture 2; G-31 Pullback square
  * exact: end points and control points, and the curve point at a rational parameter
*
  * Close a path
  * Path Specifications, Closing a path
  * present: `PathCmd.close`
  * C1 (`Seg.close`)
  * G-01 Pythagoras
  * exact
*
  * Rectangle
  * Path Specifications, The Rectangle Operation
  * present: `Path.rect`, `Plane.polygon`
  * C1
  * G-01 Pythagoras
  * exact: the corners
*
  * Rounded corners on any path
  * Path Specifications, Rounding Corners
  * partial: `Path.roundedRect` only
  * C1 (a style of a path)
  * G-41 Petri net
  * exact: the corner points and the radius as data; the rounded outline: illustration
*
  * Circle and ellipse
  * Path Specifications, The Circle and Ellipse Operations
  * partial: `Path.ellipse` (floating), `Plane.circle` and `Plane.disk` (exact center and radius);
    no ellipse in plane figures
  * C1 (`Seg.conic`, `Seg.arc`), F1
  * G-04 Conics; G-03 Inscribed angle
  * exact: center, radius or axes
*
  * Circular arc by angles
  * Path Specifications, The Arc Operation
  * present: `Path.arc`, `Plane.arc`, `Plane.sector` (angles floating)
  * C1 (`Seg.arc`)
  * G-03 Inscribed angle
  * exact: center, radius and end points when they are given as points; an angle in radians:
    illustration
*
  * Elliptical arc
  * Path Specifications, The Arc Operation
  * absent
  * C1 (`Seg.conic`)
  * G-04 Conics
  * exact: the conic and the two end points
*
  * Grid of lines
  * Path Specifications, The Grid Operation
  * partial: plot grids, `CellPlot`, `Layout.grid`; no path operation
  * C1 (a helper that makes line elements)
  * R-03 VectorOnGrid
  * exact: every line
*
  * Parabola through points
  * Path Specifications, The Parabola Operation
  * absent
  * C1 (`Seg.conic`; a parabola arc is one quadratic segment)
  * G-04 Conics
  * exact: the control points
*
  * Sine and cosine quarter curves
  * Path Specifications, The Sine and Cosine Operation
  * absent
  * F2 (as a sampled or cubic curve)
  * R-14 SineCosinePlot
  * illustration: the curve; exact: its end points
*
  * Path from SVG path data
  * Path Specifications, The SVG Operation
  * absent
  * not supported this round: no importer of a text syntax
  * none
  * none
*
  * Plot of points or of a function inside a path
  * Path Specifications, The Plot Operation; Plots of Functions
  * partial: `Plot.Series.function`, `Plot.Exact.ofExact` (in plots only)
  * F2
  * G-08 Tangent and secant
  * exact: the values on a stated rational grid; nothing between two samples
*
  * Curved `to` path with out and in angles, bend, looseness
  * Path Specifications, The To Path Operation; To Path Library
  * partial: bent arrows in `CommDiagram` and `Graph.Fixed`
  * C1, F4
  * G-38 Markov chain
  * exact: end points and the bend as data; control points from an angle in degrees: illustration
    unless the angle is an exact turn
*
  * Loops at a node
  * To Path Library, Loops
  * partial: loops in `FinGraph`, `CommDiagram`, `Graph`
  * F4
  * G-39 DFA
  * exact: the node and the loop's side; position only for the loop's size
*
  * Repeated parts (`foreach`)
  * Repeating Things: Foreach
  * present: Lean functions, `List.map`, `Array.map`
  * kept (C1)
  * G-35 Times table on a circle
  * exact (the list is a Lean value)
*
  * Local computation in a path (`let`)
  * Path Specifications, The Let Operation
  * present: Lean `let`
  * kept (C1)
  * none needed
  * exact
*
  * Reusable small pictures (`pic`)
  * Pics: Small Pictures on Paths
  * partial: a Lean function that returns items; no named anchors on the result
  * C1 (`Elem.scope` with names)
  * G-19 Young's lattice
  * exact: the scope's elements under its transform
*
  * Named paths and named coordinates
  * Specifying Coordinates, Named Coordinates; Intersections Library
  * partial: `Item.withId`, `Item.named` (metadata, not usable in coordinates)
  * C1 (`Elem.coord`, names, read-backs `pathOf`, `center?`)
  * C1 sample picture 3
  * exact: the named point or path
*
  * Bounding box of control hull and tight bounds
  * Bounding Box library
  * present: `Path.controlBounds`, `Path.bounds`
  * kept (C1)
  * none needed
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
  * S1 style sheet
  * choice only
*
  * Miter limit
  * Actions on Paths, Graphic Parameters: Line Join
  * partial: the rasterizer has it; `Canvas.Line` does not
  * C1
  * S1 style sheet
  * choice only
*
  * Dash pattern and dash phase
  * Actions on Paths, Graphic Parameters: Dash Pattern
  * partial: `Line.dash`; no phase on the canvas
  * C1
  * S1 style sheet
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
  * Actions on Paths, Graphic Parameters: Double Lines
  * partial: the equality arrow of `CommDiagram`
  * C1
  * G-33 2-cells and pasting
  * choice only
*
  * Fill with a color
  * Actions on Paths, Filling a Path
  * present: `Canvas.Fill.solid`, `Item.filled`
  * C1
  * G-01 Pythagoras
  * choice only for the color; exact: the filled path
*
  * Fill rules nonzero and even-odd
  * Actions on Paths, Graphic Parameters: Interior Rules
  * partial: the rasterizer and the PDF writer know both; the canvas uses nonzero only
  * C1 (fill rule in canvas, SVG, PDF, PNG)
  * G-28 Simplicial complex
  * choice only for the rule; exact: the path
*
  * Fill and stroke in one action, with separate colors and opacities
  * Actions on Paths, Drawing and Filling
  * present: `Shape.path` with fill and line; `Item.fillTone`, `fillOpacity`
  * C1
  * G-03 Inscribed angle
  * choice only
*
  * Pattern fill
  * Actions on Paths, Filling a Path: Patterns
  * absent
  * C1 (`Picture.Pattern`)
  * G-24 Lozenge tiling
  * choice only
*
  * Shade (gradient fill)
  * Actions on Paths, Shading a Path
  * partial: linear and radial `Raster.Paint` on the canvas only
  * C1
  * S1 style sheet
  * choice only
*
  * Use a path as a clip
  * Actions on Paths, Clipping and Fading
  * present: clip of `Shape.group`; `Plane` view box
  * C1 (clip on a scope)
  * G-06 Steiner chain
  * exact: the clip path; what stays visible: illustration
*
  * Set the bounding box by hand
  * Actions on Paths, Establishing a Bounding Box
  * partial: `Plane.Figure` view
  * C1 (fit to width, or a fixed unit and box)
  * S1 style sheet
  * exact: the box as data
*
  * Actions before and after the main action
  * Actions on Paths, Doing Multiple Actions on a Path
  * absent as a key; the same path can be listed twice
  * C1 (two elements that share one path value)
  * G-25 Trefoil (white under-stroke at a crossing)
  * exact: both elements name the same path
*
  * Arrow tips on a path
  * Actions on Paths, Adding Arrow Tips to a Path
  * partial: one arrowhead kind (`Look.arrowHead`, `Plane.arrow`)
  * C1 (`Picture.Tips`)
  * part 1.7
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
  * C1 (`Coord` absolute, generic point type)
  * every example
  * exact in the point type of the picture
*
  * Polar coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * partial: `Plane.polar` (floating); exact points on a circle for fifth roots (`Zeta5`) and
    rational points (`circlePoint`)
  * C1, F1 (exact turn fractions where the field has them)
  * P-04 PentagonTurns
  * exact when the direction is an exact turn that the point type holds; an angle as a floating
    number: illustration
*
  * Units and scaling of the x and y vectors
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * partial: `Plane.Frame` (one scale, fitted)
  * C1 (fit to width by default, optional fixed unit)
  * S1 style sheet
  * exact: world coordinates; the page scale: tested only
*
  * Three-dimensional coordinates
  * Specifying Coordinates, XYZ; Three Dimensional Drawing Library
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
  * Specifying Coordinates, Node Coordinate System
  * absent
  * C1 (`Coord` anchor)
  * C1 sample picture 3
  * position only
*
  * Point on a node's border at an angle
  * Specifying Coordinates, Node Coordinate System
  * absent
  * C1 for rectangle, circle and ellipse; F4 for the other shapes
  * G-38 Markov chain
  * position only; an angle in degrees: illustration unless it is an exact turn
*
  * Tangent coordinate system
  * Specifying Coordinates, Tangent Coordinate Systems
  * absent
  * F1
  * G-06 Steiner chain
  * exact in a field that holds the needed square root, else enclosure
*
  * Perpendicular combination of two coordinates
  * Specifying Coordinates, Coordinates at Intersections: Intersections of Perpendicular Lines
  * absent
  * C1 (the corner of an hv or vh segment, as a coordinate)
  * G-40 Sorting network
  * exact
*
  * Intersection of two lines as a coordinate
  * Specifying Coordinates, Coordinates at Intersections
  * partial: `Exact.Algebraic` (`foot`, `lineCircle`, `circleCircle`) outside any coordinate
    language
  * C1 (`Coord` meet), F1
  * G-05 Desargues
  * exact in any field
*
  * Relative coordinate that moves the current point
  * Specifying Coordinates, Relative and Incremental Coordinates
  * absent
  * C1 (`Coord` move)
  * C1 sample picture 1
  * exact
*
  * Relative coordinate that does not move the current point
  * Specifying Coordinates, Relative and Incremental Coordinates
  * absent
  * C1 (`Coord` shift)
  * C1 sample picture 1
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
  * partial: `Shape.group` transform (floating)
  * C1 (scope transform, exact for affine maps over the point type)
  * G-18 Free group Cayley graph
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
  * none needed
  * exact
*
  * Point partway between two points
  * Calc Library, The Syntax of Partway Modifiers
  * present: `Point.lerp`, `Exact.midpointQ`, `Exact.lerp`
  * C1 (`Coord` between)
  * G-02 Nine-point circle
  * exact
*
  * Partway point with a rotation about the first point
  * Calc Library, The Syntax of Partway Modifiers
  * absent
  * F1 (rotation by an exact turn)
  * G-07 Pentagon construction
  * exact when the turn is in the field; else illustration
*
  * Point at a given distance along a line
  * Calc Library, The Syntax of Distance Modifiers
  * absent
  * F1
  * G-07 Pentagon construction
  * exact in a field that holds the length, else enclosure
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
  * exact: the squared length; the length: exact in a field with the root, else enclosure; the
    angle: illustration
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
  * partial: `Plane.label`, `Shape.text`, node labels of graphs
  * C1 (`Elem.node`), C2
  * C1 sample picture 3
  * position only
*
  * Node text typeset as LaTeX mathematics
  * Nodes and Edges, The Text of a Node
  * partial: the optional package `pilean-leantex`
  * C2 (LeAnTeX by default; measured boxes)
  * every labeled example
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
  * partial: `Tone` of a label (color; no opacity of its own)
  * C1, S1
  * S1 style sheet
  * choice only
*
  * Text width, alignment and line breaks in a node
  * Nodes and Edges, Text Parameters: Alignment and Width
  * absent
  * C2 (LeAnTeX paragraph box of a given width)
  * G-41 Petri net
  * position only
*
  * Minimum width and height, inner and outer separation
  * Nodes and Edges, Nodes and Their Shapes: Common Options
  * partial: `Graph.Node.size`
  * C1
  * G-38 Markov chain
  * exact: the separations as data; position only for the box
*
  * Shapes rectangle, circle, ellipse and coordinate
  * Nodes and Edges, Predefined Shapes
  * partial: `Graph.NodeShape` (`box`, `round`, `ellipse`) in graphs only
  * C1
  * G-39 DFA
  * position only; choice only for the shape
*
  * Compass anchors, center, base and mid anchors
  * Nodes and Edges, Positioning Nodes: Anchors
  * partial: `Plane.Placement` (eight sides and center) for labels
  * C1 (`anchor?`, `center?`)
  * C1 sample picture 3
  * position only
*
  * Anchor at any angle of the border
  * Nodes and Edges, Predefined Shapes
  * absent
  * C1, F4
  * G-38 Markov chain
  * position only
*
  * Node placed with an anchor at a point, with shifts
  * Nodes and Edges, Positioning Nodes: Basic Placement Options
  * partial: `Placement` and `offset` of a label
  * C1
  * C1 sample picture 3
  * position only
*
  * Node on a path at a fraction of it (`pos`, `midway`, `near start`)
  * Nodes and Edges, Placing Nodes on a Line or Curve Explicitly
  * partial: `labelBeside`, edge labels at the middle
  * C1 (path length and trim)
  * G-31 Pullback square
  * exact on a line segment at a rational fraction; on a curve by arc length: illustration
*
  * Sloped label that follows the path
  * Nodes and Edges, Placing Nodes on a Line or Curve Explicitly
  * partial: rotation of `Shape.text`
  * C1
  * G-26 Torus as a square
  * illustration: the rotation; position only for the anchor
*
  * Label and pin attached to a node
  * Nodes and Edges, The Label and Pin Options
  * partial: `Item.labelFor` with automatic side
  * C1
  * G-02 Nine-point circle
  * position only
*
  * Quotes syntax for labels
  * Quotes Library
  * absent as syntax; labels are fields
  * kept: fields of the element, no syntax
  * none needed
  * position only
*
  * Multipart nodes
  * Shape Library, Shapes with Multiple Text Parts
  * absent
  * F4 (rectangle split, circle split)
  * G-22 Stern-Brocot tree
  * position only
*
  * Node scaling and rotation with the scope (`transform shape`)
  * Nodes and Edges, Transformations
  * absent
  * C1
  * G-18 Free group Cayley graph
  * position only
*
  * Nodes drawn late and referenced from other pictures
  * Nodes and Edges, Referencing Nodes Outside the Current Picture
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
  * Positioning Library, Advanced Placement Options
  * absent
  * C1 (`Coord` anchor with shift)
  * G-41 Petri net
  * position only
*
  * Node distance measured between borders or between centers
  * Positioning Library (`on grid`)
  * absent
  * C1
  * G-41 Petri net
  * exact with centers on a grid; position only between borders
*
  * Diagonal placement (above left and so on)
  * Positioning Library
  * absent
  * C1
  * G-41 Petri net
  * position only
*
  * Box that fits a set of nodes or points
  * Fitting Library
  * absent
  * C1 (`Elem.fit`)
  * G-41 Petri net
  * position only: the box holds the fitted boxes for every measure
*
  * Fit as a circle or other shape
  * Fitting Library
  * absent
  * F4
  * G-38 Markov chain
  * position only
*
  * Matrix of nodes in rows and columns
  * Matrices and Alignment; Matrix Library
  * partial: the grid of objects of `CommDiagram`, `CellPlot`, Cayley tables
  * F4 (grid helper)
  * G-21 Hockey-stick identity
  * exact: row and column of every cell; position only for cell boxes
*
  * Row and column separation, cell alignment by anchor
  * Matrices and Alignment, Row and Column Spacing
  * absent
  * F4
  * G-21 Hockey-stick identity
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
  * Chains library
  * absent
  * F4 (a helper over positioning)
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
  * partial: end tip (`Look.arrowHead`); `CommDiagram` tail and double tips
  * C1 (`Picture.Tips`)
  * G-31 Pullback square
  * exact: which end has which tip, and the end point; choice only for the look
*
  * Barbed tips: Straight Barb, Arc Barb, Tee Barb, Bar, Bracket, Parenthesis, Hooks
  * Arrows, Reference: Barbed Arrow Tips
  * partial: hook and bar marks of `CommDiagram`
  * C1
  * S1 style sheet (tip chart)
  * choice only
*
  * Mathematical tips: Computer Modern Rightarrow, Classical TikZ Rightarrow, To, Implies
  * Arrows, Reference: Mathematical Barbed Arrow Tips
  * partial: one head; the double line of the equality arrow
  * C1
  * S1 style sheet (tip chart)
  * choice only
*
  * Geometric tips: Stealth, Latex, Triangle, Kite, Square, Circle, Diamond, Ellipse, Rectangle,
    Turned Square, round variants
  * Arrows, Reference: Geometric Arrow Tips
  * partial: one filled triangle head
  * C1
  * S1 style sheet (tip chart)
  * choice only
*
  * Cap tips: Butt Cap, Round Cap, Triangle Cap, Fast Round, Fast Triangle
  * Arrows, Reference: Caps
  * partial: stroke caps butt, round, square
  * C1
  * S1 style sheet (tip chart)
  * choice only
*
  * Rays tip
  * Arrows, Reference: Special Arrow Tips
  * absent
  * C1
  * S1 style sheet (tip chart)
  * choice only
*
  * Tip size: length, width, inset, scale
  * Arrows, Arrow Keys: Size and Scaling
  * partial: one size from the style
  * C1
  * S1 style sheet
  * choice only
*
  * Tip shape options: open, fill, color, line width, round, sharp, slant, arc angle
  * Arrows, Arrow Keys: Coloring, Line Styling, Slanting, Arc Angles
  * absent
  * C1
  * S1 style sheet
  * choice only
*
  * Reversed, harpoon (half) and swapped tips
  * Arrows, Arrow Keys: Reversing, Halving, Swapping
  * absent
  * C1
  * Table 3 (harpoon arrows)
  * choice only
*
  * Several tips in a row with separation
  * Arrows, Arrow Tip Specifications: Syntax
  * partial: the two heads of an epimorphism
  * C1
  * G-31 Pullback square
  * exact: the number and order of tips
*
  * Tip in the middle of a path
  * Decoration Library, Markings (the usual idiom)
  * absent
  * C1 (`Picture.Decorate` marks with `Picture.Tips`)
  * G-26 Torus as a square
  * exact on a line at a rational fraction; on a curve: illustration
*
  * Tips that bend with a curved path (`bend`, `flex`)
  * Arrows, Arrow Keys: Bending and Flexing
  * absent (a tip follows the last piece of the path)
  * C1 (flex: the tip is turned to the tangent at the end; no bending of the tip outline)
  * G-33 2-cells and pasting
  * choice only
*
  * Shortening a path at its ends
  * Arrows, Specifying Paddings; `shorten` keys
  * partial: arrows cut at label boxes in `CommDiagram`
  * C1 (stroke trim)
  * G-31 Pullback square
  * exact: the trim length as data; position only when cut at a node border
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
  * Design Principles, Styles; Actions on Paths
  * partial: `Style`, `PlaneStyle` roles (`Item.role`)
  * S1 (`PILean.Theme` named styles)
  * S1 style sheet
  * choice only: the style's name is data; its values are not stated
*
  * Styles with parameters
  * Design Principles, Styles
  * present: Lean functions
  * kept (S1)
  * none needed
  * choice only
*
  * Scope with options inherited by its content
  * Design Principles, Scopes; Hierarchical Structures
  * partial: `Shape.group`, `Plane.group` (no style inheritance)
  * C1 (`Elem.scope`, `StyleDelta` with inheritance)
  * C1 sample picture 4
  * exact: the resolved style of each element is computed by the total `resolve`
*
  * Styles for every node, every path, every edge
  * Nodes and Edges, Common Options
  * absent
  * C1, S1
  * S1 style sheet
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
  * partial: `Affine.translate` on the canvas (floating)
  * C1 (exact over the point type)
  * G-18 Free group Cayley graph
  * exact
*
  * Scale, separate x and y scale
  * Transformations, Coordinate Transformations
  * partial: `Affine.scale` (floating)
  * C1
  * G-18 Free group Cayley graph
  * exact
*
  * Rotate about the origin or about a point
  * Transformations, Coordinate Transformations
  * partial: `Affine.rotate` (floating); exact turns in motions
  * C1, F1
  * P-04 PentagonTurns
  * exact for a turn that the point type holds (quarter turns over the rationals, fifth turns over
    the fifth cyclotomic integers); else illustration
*
  * Slant and general matrix (`cm`)
  * Transformations, Coordinate Transformations
  * partial: `Affine` (floating)
  * C1
  * X-07 Matrix on the grid
  * exact
*
  * Reflection
  * Transformations (by a negative scale); tkz-euclide
  * absent in exact form
  * C1, F1
  * G-37 Reflection principle
  * exact
*
  * Transformations that do not scale line widths and text
  * Transformations, Coordinate versus Canvas Transformations
  * present: pixel sizes stay fixed in plane figures
  * kept (C1)
  * none needed
  * tested only
*
  * Canvas transformation that scales everything
  * Transformations, Canvas Transformations
  * present: `Shape.group` transform scales strokes
  * C1 (camera zoom scales strokes)
  * R-20 ZoomedInset
  * tested only
*
  * Nonlinear transformations
  * Transformations, Nonlinear Transformations
  * absent
  * A7 (a warp clip, sampled), not in static pictures
  * R-21 Opening
  * illustration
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
  * Actions on Paths, Clipping and Fading
  * present: `Shape.group` clip
  * C1
  * G-06 Steiner chain
  * exact: the clip path; what stays visible: illustration
*
  * Inverse clip
  * Actions on Paths (the even-odd idiom)
  * absent
  * C1 (even-odd fill rule on the clip, or a path difference)
  * G-25 Trefoil
  * exact: the clip path
*
  * Stroke and fill opacity
  * Transparency, Specifying a Uniform Opacity
  * present: path opacity, `Item.fillOpacity`
  * C1
  * G-28 Simplicial complex
  * choice only
*
  * Transparency group (a group fades as one)
  * Transparency, Transparency Groups
  * present: group opacity
  * kept (C1)
  * R-21 Opening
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
  * Transparency, Fadings; Fadings library
  * absent
  * not supported this round: needs masks in three writers; rare in mathematical pictures
  * none
  * none
*
  * Drawing order by layers (background, main, foreground)
  * Layered Graphics; Backgrounds Library
  * absent as named layers; order is list order
  * C1 (three fixed layers; see question 8)
  * G-41 Petri net
  * exact: the layer of each element as data
*
  * Background rectangle, grid or frame behind a picture
  * Backgrounds Library
  * partial: page background of a style
  * C1, S1
  * S1 style sheet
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
  * absent
  * C1 (`Picture.Decorate`)
  * S1 style sheet (decoration chart)
  * exact: the base path and the parameters; the generated outline: illustration
*
  * Snake and coil
  * Decoration Library, Path Morphing Decorations
  * absent
  * C1
  * G-33 2-cells and pasting (squiggly arrow)
  * exact: base path and parameters; outline: illustration
*
  * Bumps and bent
  * Decoration Library, Path Morphing Decorations
  * absent
  * C1
  * S1 style sheet (decoration chart)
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
  * absent
  * C1
  * R-02 BraceOnSegment; G-34 Lattice-point count
  * exact: the two ends and the side; outline: illustration
*
  * Ticks along a path
  * Decoration Library, Path Replacing Decorations
  * partial: `Plane.tick`, `tickOn`
  * C1
  * G-36 Normal density
  * exact on a line at rational positions
*
  * Border (hatched side of a line)
  * Decoration Library, Path Replacing Decorations
  * absent
  * C1
  * S1 style sheet (decoration chart)
  * exact: base path; outline: illustration
*
  * Waves and expanding waves
  * Decoration Library, Path Replacing Decorations
  * absent
  * C1
  * S1 style sheet (decoration chart)
  * exact: base path; outline: illustration
*
  * Marks at positions along a path (arrows, nodes, small pictures)
  * Decoration Library, Marking Decorations
  * partial: `tickOn`, tips at ends
  * C1 (path length and marks)
  * G-26 Torus as a square
  * exact on a line at a rational fraction; on a curve by arc length: illustration
*
  * Shapes along a path: crosses, triangles, any shape
  * Decoration Library, Shape Decorations
  * absent
  * C1
  * S1 style sheet (decoration chart)
  * exact: base path and count; outline: illustration
*
  * Footprints
  * Decoration Library, Footprint Decorations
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
  * Fractal decorations: Koch curve, Koch snowflake, Cantor set
  * Decoration Library, Fractal Decorations
  * absent
  * F3 (L-system and IFS builders, exact)
  * manual: Koch curve
  * exact: every vertex, for rules with coordinates in the field
*
  * Decoration of a part of a path, with pre and post lengths
  * Decorated Paths, Decorating a Subpath
  * absent
  * C1 (stroke trim and path length)
  * R-02 BraceOnSegment
  * exact: the lengths as data
*
  * Dashes with their own caps as a morphing
  * Decoration Library (`lineto`, `moveto`, `curveto` segments)
  * present: dash patterns
  * kept (C1)
  * none needed
  * choice only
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
  * absent
  * C1 (`Picture.Pattern`)
  * G-24 Lozenge tiling
  * choice only
*
  * Dot and star patterns, bricks, checkerboard
  * Pattern Library, Form-Only and Inherently Colored Patterns
  * absent
  * C1
  * S1 style sheet (pattern chart)
  * choice only
*
  * Patterns with parameters (distance, angle, line width)
  * Pattern Library, Customizable Patterns (`patterns.meta`)
  * absent
  * C1
  * S1 style sheet (pattern chart)
  * choice only
*
  * User-defined pattern from a small picture
  * Pattern Library, Declaring Patterns
  * absent
  * C1 (a pattern is a small picture with a period)
  * S1 style sheet (pattern chart)
  * choice only
*
  * Axis (linear) shading with several colors
  * Shadings Library; Actions on Paths, Shading a Path
  * partial: `Raster.Paint.linear` on the canvas
  * C1
  * S1 style sheet
  * choice only
*
  * Radial shading and the ball shading
  * Shadings Library
  * partial: `Raster.Paint.radial`
  * C1
  * R-01 LogoAssembly
  * choice only
*
  * Bilinear, color wheel and functional shadings
  * Shadings Library
  * absent (domain coloring draws a color wheel as a raster)
  * not supported this round as vector paints: SVG has no such gradient; a color wheel is given as a
    raster by F2
  * none
  * none
*
  * Drop shadow (a shifted, faded copy)
  * Shadows Library
  * partial: `Raster.Draw.dropShadow` (raster only, blurred)
  * C1 (a shifted copy at an opacity, as a style)
  * S1 style sheet (Lecture theme)
  * choice only
*
  * Blurred shadows and circular glow
  * Shadows Library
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
  * Intersections Library; Specifying Coordinates
  * partial: `Exact.Algebraic` constructions
  * C1 (`Picture.Intersect`), F1
  * G-05 Desargues
  * exact in any field
*
  * Intersection of a line and a circle, and of two circles
  * Intersections Library
  * present: `lineCircle`, `circleCircle` with `Meeting` (two, tangent, none, undecided)
  * F1
  * G-07 Pentagon construction
  * exact in a field that holds the square root; else enclosure; tangency decided only for
    radius-zero balls
*
  * Intersections of arbitrary paths (curves)
  * Intersections Library, Intersections of Arbitrary Paths
  * absent
  * C1 (`Picture.Intersect`, floating)
  * G-12 Contours with gradient
  * illustration
*
  * Choose and name the first, second, or all intersections
  * Intersections Library (`name intersections`, `sort by`)
  * partial: `Meeting.two` gives an ordered pair
  * C1
  * G-07 Pentagon construction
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
  * present: `Plane.angleMark`, `Item.labelFor`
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
  * F4
  * S1 style sheet (shape chart)
  * position only; choice only for the shape
*
  * Regular polygon and star
  * Shape Library, Geometric Shapes
  * partial: `Plane.regularPolygon` as an item, not a node shape
  * F4
  * G-41 Petri net
  * position only
*
  * Circular sector and cylinder
  * Shape Library, Geometric Shapes
  * absent
  * F4
  * S1 style sheet (shape chart)
  * position only
*
  * Rounded rectangle and chamfered rectangle
  * Shape Library, Miscellaneous Shapes
  * partial: `NodeShape.round`
  * C1 (rounded), F4 (chamfered)
  * G-38 Markov chain
  * position only
*
  * Cross out and strike out
  * Shape Library, Miscellaneous Shapes
  * absent
  * F4
  * G-21 Hockey-stick identity
  * position only
*
  * Rectangle split, circle split, circle solidus, ellipse split
  * Shape Library, Shapes with Multiple Text Parts
  * absent
  * F4
  * G-22 Stern-Brocot tree
  * position only
*
  * Single arrow, double arrow, arrow box
  * Shape Library, Arrow Shapes
  * absent
  * F4
  * S1 style sheet (shape chart)
  * position only
*
  * Rectangle, ellipse and cloud callouts
  * Shape Library, Callout Shapes
  * absent
  * F4
  * R-21 Opening
  * position only
*
  * Cloud, signal, tape
  * Shape Library, Symbol Shapes
  * absent
  * F4
  * S1 style sheet (shape chart)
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
  * Shape Library and Circuit Libraries
  * absent
  * not supported this round: circuit packages are out of scope
  * none
  * none
*
  * New shapes declared by the user
  * Nodes and Edges; basic layer, Declaring New Shapes
  * absent
  * C1 (a shape is a value: outline and anchors as functions of the text box)
  * S1 style sheet (shape chart)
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
  * R5, F4
  * G-22 Stern-Brocot tree
  * exact: the parent links and every position (tidy layout over the rationals)
*
  * Growth direction, level and sibling distance
  * Making Trees Grow, Specifying the Placement of Children
  * partial: direction in `LayeredOptions`; fixed distances in `Forest`
  * F4
  * G-22 Stern-Brocot tree
  * exact
*
  * Edge from the parent: straight, fork, or a custom path
  * Making Trees Grow, Edges From the Parent; Trees Library
  * partial: straight edges
  * F4
  * G-22 Stern-Brocot tree
  * exact: the edge's ends; choice only for its kind
*
  * Missing children and labels on tree edges
  * Making Trees Grow
  * partial: `BinTree` keeps the side of a lone child
  * F4
  * G-22 Stern-Brocot tree
  * exact
*
  * Trees that grow on a circle
  * Trees Library (`grow cyclic`, `clockwise from`)
  * absent
  * F4
  * G-18 Free group Cayley graph
  * exact for turns in the field; else illustration
*
  * Graph from lists of nodes and edges
  * Specifying Graphs
  * present: `Graph.ofPairs`, `ofNames`, `ofLabelled`, `FinGraph`
  * R3
  * G-20 Fano plane
  * exact: nodes and edges are the relation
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
  * Graph Drawing, Layered Layouts
  * present: `PILean.Graph.Layered` (splines, orthogonal, bundled)
  * R3
  * G-38 Markov chain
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
  * absent
  * F4 (stress majorization, snapped to a dyadic grid)
  * G-20 Fano plane (variant)
  * exact: the snapped positions are data that the theorem can restate; that they are a good layout:
    not stated
*
  * Circular layout
  * Graph Drawing, Circular Layouts
  * present: `Graph.circularLayout`, `Layout.circular` (exact)
  * R3
  * G-35 Times table on a circle
  * exact for `Layout.circular`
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
  * Edge labels, parallel edges and self-loops in a layout
  * Graph Drawing, Using Graph Drawing in TikZ
  * present: `Graph.Edge.label`, side-by-side parallel edges, loops
  * R3, F4
  * G-38 Markov chain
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
  * Plot handlers: sharp, smooth, constant, comb, bar, marks only
  * Plots of Functions; Plot Handler Library
  * partial: line, step (`pre`, `post`, `mid`), bars, scatter; no smooth and no comb
  * F2
  * Table 2
  * see Table 2
*
  * Plot marks
  * Plot Mark Library
  * partial: `MarkerShape` (dot, ring, square, diamond, cross)
  * F2
  * Table 2
  * choice only
*
  * Data visualization system (axes, visualizers, style sheets, legends)
  * Data Visualization
  * present as PILean's own plot model: `Plot.Figure`, `Panel`, `Axis`, `Series`
  * R4, F2 (one plot model, no second system)
  * Table 2
  * see Table 2
*
  * Magnified part of a picture
  * Spy Library: Magnifying Pictures
  * absent in static pictures
  * A7 (zoomed inset; a scope drawn again under a scale and a clip)
  * R-20 ZoomedInset
  * exact: the region and the scale as data
*
  * Animated attributes in SVG output
  * Animations
  * partial: `Anim.Animation`, `Plane.Motion` (SMIL, no script)
  * A0, A2 (one scene model)
  * Table 6
  * see Table 6
*
  * Three-dimensional drawing and perspective
  * Three Dimensional Drawing Library; Three Point Perspective Library
  * absent
  * not supported this round: no 3D
  * none
  * none
*
  * Output as SVG
  * Supported Formats
  * present: `PILean.Svg`, inert check
  * kept (C1, R1 to R4)
  * every example
  * tested only
*
  * Output as PDF, one page
  * Supported Formats
  * present: `PILean.Pdf`
  * kept (C1)
  * every example
  * tested only
*
  * Output as PDF, several pages
  * Supported Formats
  * absent
  * A8
  * P-05 FrameExactVideo (slides)
  * tested only
*
  * Output as PNG, with a pixel scale for dense screens
  * Supported Formats (through conversion)
  * partial: `Shape.toPng` at a size; no scale option
  * C1 (`pngScale`, default 2)
  * every example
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
  * exact: the record names the declaration; the fingerprint covers the drawing
*
  * Semantic annotations in the output
  * RDF Semantic Annotation Library
  * present: `Canvas.ShapeInfo` (title, description, class, id, Lean declaration), source records
  * kept (C1, T1)
  * every recorded example
  * exact: the declaration named by the record
*
  * Raster image inside a vector picture
  * Nodes (included graphics); basic layer, Declaring and Using Images
  * partial: the PDF writer embeds rasters; the SVG inert check refuses them
  * C1 (`Elem.raster`)
  * G-13 Phase portrait; R-04 RasterGradient
  * illustration: the raster; exact: its frame
*
  * Mind maps, calendars, paper folding, entity-relationship diagrams
  * Mindmap, Calendar, Paper-Folding, Entity-Relationship libraries
  * absent
  * not supported this round: not mathematical pictures
  * none
  * none
*
  * Petri nets
  * Petri-Net Drawing Library
  * absent
  * F4 (node shapes and tokens; no separate kind)
  * G-41 Petri net
  * exact: places, transitions, arcs and token counts as data
*
  * Automata
  * Automata Drawing Library
  * absent
  * F3
  * G-39 DFA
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
  * Axis Descriptions, Axis Lines
  * absent
  * F2 (see question 10)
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
  * partial: categories of `Series.bars` only
  * F2
  * G-38 Markov chain (stationary bars)
  * exact: the category list
*
  * Second y axis on the right
  * Two Ordinates (y axis) or Multiple Axis Labels
  * absent
  * F2
  * Table 2 sample: two scales
  * exact: the data of each axis
*
  * Polar axis
  * Related Libraries, Polar Axes
  * absent
  * F2
  * G-14 Polar curves
  * exact: the data in polar form when radius and turn are rational; the page point: illustration
*
  * Ternary axis
  * Related Libraries, Ternary Axes
  * absent
  * not supported this round: a diagram of chemistry and materials science; see question 2
  * none
  * none
*
  * Smith chart
  * Related Libraries, Smith Charts
  * absent
  * not supported this round: an engineering chart; see question 2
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
  * absent
  * F2
  * Table 2 sample: two scales
  * choice only
*
  * Axis discontinuity mark
  * Axis Descriptions, Axis Discontinuities
  * absent
  * not supported this round: a broken axis hides scale; a log axis or a second panel is used
  * none
  * none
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
  * Two Dimensional Plot Types, Linear Plots; Computing Coordinates with Mathematical Expressions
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
  * F2 (cubic segments with rational control points)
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
  * Two Dimensional Plot Types, Bar Plots; Stacked Bar Plots
  * present: `Series.bars`
  * R4
  * G-38 Markov chain (stationary bars)
  * exact: the values
*
  * Horizontal bars
  * Two Dimensional Plot Types, Bar Plots (`xbar`)
  * absent
  * F2
  * Table 2 sample: horizontal bars
  * exact: the values
*
  * Histogram
  * Two Dimensional Plot Types, Histograms
  * present: `Series.histogram`, `histogramBins` (floating)
  * R4, F2 (exact bins for rational data)
  * G-36 Normal density (variant)
  * decidable: the count of each bin for rational data and rational edges
*
  * Comb (stem) plots
  * Two Dimensional Plot Types, Comb Plots
  * absent
  * F2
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
  * Providing Color Data: Point Meta
  * absent
  * F2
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
  * F2
  * Table 2 sample: stacked areas
  * exact: the values and their partial sums
*
  * Fill between two curves
  * Related Libraries, Fill between
  * partial: `Series.band` between two arrays on shared abscissas
  * F2 (between any two series, with segments split at crossings)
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
  * Three Dimensional Plot Types (2D use of parametric plots); Computing Coordinates with
    Mathematical Expressions
  * absent as a series kind (a line through computed points works)
  * F2
  * G-14 Polar curves (variant)
  * exact on a rational parameter grid for a rational map; else illustration
*
  * Polar plot in a Cartesian or polar axis
  * Two Dimensional Plot Types, Polar Coordinates / Polar Axes
  * absent
  * F2
  * G-14 Polar curves
  * exact on the grid when the map is rational; else illustration
*
  * Vector (quiver) plot
  * Two Dimensional Plot Types, Quiver Plots (Arrows)
  * absent
  * F2
  * G-12 Contours with gradient
  * exact: the base point and the vector of each arrow on a rational grid; the drawn length after
    scaling: choice only
*
  * Slope field
  * not a pgfplots plot type (done with quiver)
  * absent
  * F2
  * G-11 Slope field
  * exact: the slope at each grid point for a rational right-hand side
*
  * Contour lines of a function of two variables
  * Three Dimensional Plot Types, Contour Plots
  * absent
  * F2 (marching squares, exact signs)
  * G-12 Contours with gradient
  * decidable: for each cell, the signs at its corners and so which edges the contour crosses; the
    curve inside a cell: illustration
*
  * Contour lines certified by ball arithmetic
  * not in pgfplots
  * absent
  * not supported this round: decided by the owner
  * none
  * none
*
  * Filled contours
  * Three Dimensional Plot Types, Contour Plots (`contour filled`)
  * absent
  * F2
  * G-12 Contours with gradient (variant)
  * decidable: the level class of each grid value; the region outlines: illustration
*
  * Heat map (matrix plot)
  * Two Dimensional Plot Types, Image (Matrix) Plots
  * absent (`CellPlot` marks cells in two classes)
  * F2
  * X-03 Pascal mod 2 (variant with residues mod 5)
  * exact: the value of each cell; choice only for its color
*
  * Color maps
  * Markers, Linestyles, (Background) Colors and Colormaps: Color Maps
  * absent (domain coloring has a fixed OKLCH map)
  * F2, S1 (own maps, light and dark)
  * G-13 Phase portrait
  * choice only
*
  * Color bar
  * Axis Descriptions, Color Bars
  * absent
  * F2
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
  * F2 (one flat color for each segment)
  * Table 2 sample: colored curve
  * exact: the value of each segment
*
  * Patch plots (triangle meshes, with shading)
  * Two Dimensional Plot Types, Patch Plots; Related Libraries, Patchplots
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
  * Related Libraries, Statistics: Box Plots
  * absent
  * F2 (see question 10)
  * Table 2 sample: box plots
  * decidable: median and quartiles of rational data by a stated rule
*
  * Phase (domain) coloring of a complex function
  * not in pgfplots
  * present: `Raster.DomainColouring` (illustration, PNG and PDF)
  * F2 (raster inside a vector picture, zeros and poles overlaid)
  * G-13 Phase portrait
  * illustration: the raster; exact: the overlaid zeros and poles with multiplicities
    (`RationalPlot.Verified`)
*
  * Plots of sequences with exact points
  * not in pgfplots (PILean's own)
  * present: `Diagram.SeqPlot`
  * R5
  * X-06 Sums of two squares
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
  * exact: tick values are integer multiples of a step (proved ascending and inside the interval)
*
  * Ticks at given positions with given labels
  * Tick Options (`xtick`, `xticklabels`)
  * absent
  * F2 (see question 10)
  * G-36 Normal density
  * exact: the tick positions; position only for the labels
*
  * Tick labels in multiples of pi and as fractions
  * Tick Options; Number Formatting Options
  * absent
  * F2 with C2 (labels are LaTeX)
  * R-14 SineCosinePlot
  * position only; the tick position for pi: illustration (a rational approximation is not pi)
*
  * Tick label number formats, powers of ten
  * Number Formatting Options; Tick Options, Tick Scaling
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
  * Axis Descriptions, Legends (`legend pos`, `legend style`)
  * absent
  * F2 (see question 10)
  * G-10 Fourier partial sums
  * position only
*
  * Direct labels at curves
  * Custom Annotations (nodes at plot positions)
  * partial: `Annotation.text`, `Annotation.point`
  * F2
  * G-08 Tangent and secant
  * position only
*
  * Nodes near coordinates (values printed at points)
  * Scatter Plots, Nodes Near Coords
  * absent
  * F2
  * Table 2 sample: horizontal bars
  * exact: the printed value is the datum; position only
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
  * absent
  * F2 (a panel is a scope of the picture core)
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
  * F2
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
  * Miscellaneous Options (`clip`); Related Libraries, Decoration Soft Clip
  * present: plot area clip
  * R4
  * every plot
  * tested only
*
  * Filters that skip or change coordinates
  * Skipping Or Changing Coordinates: Filters
  * present: Lean functions on the data
  * kept (R4)
  * none needed
  * exact
*
  * Data read from a table file
  * Providing Input Data; PGFPlotsTable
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

The references are the names of sections of the tikz-cd documentation. The names of the arrow styles
are the names that the package uses. The authors wrote this list from their knowledge of the
documentation of version 1.0. They did not compare each line with it.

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
  * Basic usage, Creating a diagram
  * present: `CommDiagram` objects at exact positions
  * R5, F4 (grid helper)
  * G-31 Pullback square
  * exact: the row and column of each object
*
  * Empty cells
  * Basic usage, Creating a diagram
  * present: positions are free
  * R5
  * G-30 Commutative cube
  * exact
*
  * Cells typeset as mathematics
  * Basic usage; Options for the diagram (`math mode`)
  * partial: text labels; LaTeX with `pilean-leantex`
  * C2, R5
  * G-31 Pullback square
  * position only
*
  * Cell size from the content (measured boxes)
  * Basic usage
  * partial: `labelHalf` estimates a box from the text length
  * R5 (measured boxes replace `labelHalf`)
  * G-30 Commutative cube
  * position only: arrows end at the box for every measure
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
  * Basic usage, Inserting arrows
  * present: `CDArrow` source and target by index
  * R5, F4
  * G-31 Pullback square
  * exact: source and target of every arrow, in order
*
  * Plain arrow (`rightarrow`, `leftarrow`, `to head`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.plain`
  * R5
  * G-31 Pullback square
  * exact: the style of each arrow as data
*
  * Two-sided arrow (`leftrightarrow`)
  * Options for arrows, Arrow types
  * absent
  * R5
  * G-17 Galois correspondence
  * exact: the style
*
  * Line without a head (`dash`, `no head`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.line`
  * R5
  * G-17 Galois correspondence
  * exact: the style
*
  * Without a tail mark (`no tail`)
  * Options for arrows, Arrow types
  * present: the default
  * R5
  * none needed
  * exact: the style
*
  * Monomorphism (`tail`, `rightarrowtail`, `leftarrowtail`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.mono`
  * R5
  * X-11 Snake lemma
  * exact: the style
*
  * Epimorphism (`two heads`, `twoheadrightarrow`, `twoheadleftarrow`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.epi`
  * R5
  * X-11 Snake lemma
  * exact: the style
*
  * Inclusion (`hook`, `hook'`, `hookrightarrow`, `hookleftarrow`)
  * Options for arrows, Arrow types
  * partial: `ArrowStyle.inclusion` (one side of the hook)
  * R5
  * G-17 Galois correspondence
  * exact: the style and the side
*
  * Maps-to (`maps to`, `mapsto`, `mapsfrom`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.mapsTo`
  * R5
  * G-31 Pullback square (element chase)
  * exact: the style
*
  * Double-shaft maps-to (`Mapsto`, `Mapsfrom`)
  * Options for arrows, Arrow types
  * absent
  * R5
  * S1 style sheet (arrow chart)
  * exact: the style
*
  * Harpoons (`harpoon`, `harpoon'`, `rightharpoonup`, `rightharpoondown`, `leftharpoonup`,
    `leftharpoondown`)
  * Options for arrows, Arrow types
  * absent
  * R5 (half tips of C1)
  * S1 style sheet (arrow chart)
  * exact: the style and the side
*
  * Dashed (`dashed`, `dashrightarrow`, `dashleftarrow`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.dashed`
  * R5
  * G-31 Pullback square
  * exact: the style
*
  * Dotted
  * Options for arrows (a TikZ key)
  * absent
  * R5
  * G-30 Commutative cube
  * exact: the style
*
  * Squiggly (`squiggly`, `rightsquigarrow`, `leftsquigarrow`, `leftrightsquigarrow`)
  * Options for arrows, Arrow types
  * absent
  * R5 (snake decoration of C1)
  * G-33 2-cells and pasting
  * exact: the style; the wave outline: illustration
*
  * Double arrow (`Rightarrow`, `Leftarrow`, `Leftrightarrow`)
  * Options for arrows, Arrow types
  * partial: the 2-cell arrow
  * R5
  * G-33 2-cells and pasting
  * exact: the style
*
  * Equality (`equal`, `equals`)
  * Options for arrows, Arrow types
  * present: `ArrowStyle.equality`
  * R5
  * G-32 Zig-zag identities (identity sides)
  * exact: the style
*
  * Triple arrow (`Rrightarrow`, `Lleftarrow`)
  * Options for arrows, Arrow types
  * absent
  * R5
  * S1 style sheet (arrow chart)
  * exact: the style
*
  * Isomorphism mark on an arrow
  * Options for labels (a `sim` label; not an arrow style of the package)
  * present: `ArrowStyle.iso`
  * R5
  * G-17 Galois correspondence
  * exact: the style
*
  * Phantom arrow that carries only a label
  * Options for arrows (`phantom`)
  * absent
  * F4
  * G-31 Pullback square (corner mark by a phantom)
  * exact: the label's two cells; position only
*
  * Arrow tips in the font's style or in TikZ's style
  * Options for the diagram (`arrow style`)
  * partial: one tip design
  * C1, S1 (tip designs of the theme)
  * S1 style sheet
  * choice only
*
  * Colored arrows and labels
  * Options for arrows (TikZ keys)
  * partial: series colors in Cayley graphs
  * R5
  * G-18 Free group Cayley graph
  * exact: the color role as data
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
  * Basic usage, Inserting arrows
  * present: `CDArrow.label`
  * R5, C2
  * G-31 Pullback square
  * exact: the label text; position only
*
  * Label on the other side (`swap`, `'`)
  * Options for labels
  * present: `swap`
  * R5
  * G-31 Pullback square
  * exact: the side
*
  * Label on the arrow, over a gap (`description`)
  * Options for labels
  * absent
  * R5
  * G-30 Commutative cube
  * exact: the kind; position only for the gap
*
  * Mark on the arrow without a gap (`marking`)
  * Options for labels
  * absent
  * R5
  * G-31 Pullback square (variant)
  * exact: the kind; position only
*
  * Position along the arrow (`pos`, `near start`, `near end`, `very near start`, `very near end`)
  * Options for labels (TikZ keys)
  * absent (always the middle)
  * R5
  * G-30 Commutative cube
  * exact: the fraction on a straight arrow; on a bent arrow: the parameter of the curve
*
  * Several labels on one arrow
  * Basic usage, Inserting arrows
  * absent
  * R5
  * G-33 2-cells and pasting
  * exact: the list of labels
*
  * Sloped labels
  * Options for labels (TikZ key `sloped`)
  * absent
  * R5
  * G-17 Galois correspondence
  * illustration: the rotation
*
  * Labels typeset in script size mathematics
  * Options for the diagram (`every label`)
  * partial: label size from the style
  * C2, S1
  * G-31 Pullback square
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
  * Options for arrows; Curved arrows
  * present: `CDArrow` bend (quadratic)
  * R5 (cubic arrows)
  * G-33 2-cells and pasting
  * exact: the control points
*
  * Arrows with out and in angles and looseness
  * Curved arrows (TikZ `out`, `in`, `looseness`)
  * absent
  * R5, F4
  * G-31 Pullback square
  * exact: the control points when the angles are exact turns; else illustration
*
  * Loops (`loop`, `loop left`, `loop right`, `loop above`, `loop below`)
  * Options for arrows; Curved arrows
  * present: loops as cubics, sizes growing
  * R5
  * G-39 DFA
  * exact: the loop's vertex and control points
*
  * Shifted arrows (`shift left`, `shift right`, `xshift`, `yshift`)
  * Options for arrows
  * partial: parallel straight arrows stand `1/8` apart (`CDLayout.shift`)
  * R5
  * G-33 2-cells and pasting
  * exact: the shift as data
*
  * Parallel pairs and triples of arrows between two objects
  * Basic usage (the shift idiom)
  * present: side by side by default
  * R5
  * G-32 Zig-zag identities (adjunction pair)
  * exact
*
  * Anchors of an arrow's ends (`start anchor`, `end anchor`)
  * Options for arrows
  * absent
  * F4
  * G-30 Commutative cube
  * position only
*
  * Shorten an arrow at its ends
  * Options for arrows (`shorten`, `shorten <`, `shorten >`)
  * absent
  * R5 (stroke trim of C1)
  * G-33 2-cells and pasting
  * exact: the lengths as data
*
  * Arrow between the centers of cells (`between origins`)
  * Options for the diagram (`row sep`, `column sep` with `between origins`)
  * present: positions are centers
  * R5
  * G-30 Commutative cube
  * exact
*
  * 2-cells between arrows
  * Advanced usage (arrows between arrows, by named nodes on arrows)
  * present: `TwoCell`
  * R5
  * G-33 2-cells and pasting
  * exact: the two arrows it joins and its label
*
  * Arrows to and from points on other arrows
  * Advanced usage (`name` on labels and coordinates on arrows)
  * partial: 2-cells only
  * F4
  * G-33 2-cells and pasting
  * exact on straight arrows at rational fractions
*
  * Crossing over (a gap in the arrow below)
  * Options for arrows (`crossing over`, `crossing over clearance`)
  * absent
  * F4 (cross-over gaps)
  * G-30 Commutative cube
  * exact: which arrow is over which, as data; the gap's width: choice only
*
  * Pullback and pushout corners
  * Advanced usage (corner marks by a phantom arrow with a `very near start` label)
  * absent
  * F4
  * G-31 Pullback square
  * exact: the cell that carries the corner and its direction; that the square is a pullback is a
    statement about the realisation, in `pilean-mathlib`
*
  * Arrows with a custom path (`to path`, `controls`)
  * Advanced usage; TikZ To Path
  * absent
  * F4
  * G-30 Commutative cube (variant)
  * exact: the control points
*
  * Commutation claims of a diagram
  * not in tikz-cd (PILean's own)
  * present: `CommDiagram.paths`, decided for finite maps; `Realisation` in `pilean-mathlib`
  * R5, X0
  * X-11 Snake lemma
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
  * Options for the diagram (`row sep`, `column sep`, `sep`)
  * partial: positions given by the author
  * F4 (grid helper)
  * G-30 Commutative cube
  * exact: the separations as data
*
  * Separate separation for one row or column
  * Basic usage (optional length after a row or column end)
  * partial: positions are free
  * F4
  * G-30 Commutative cube
  * exact
*
  * Cramped style
  * Options for the diagram (`cramped`)
  * absent
  * C2 (a LeAnTeX math style)
  * S1 style sheet
  * choice only
*
  * Styles for every arrow, every label, every cell, the whole matrix
  * Options for the diagram (`arrows`, `labels`, `cells`, `every arrow`, `every label`,
    `every cell`, `every matrix`, `every diagram`)
  * partial: one style record
  * C1, S1
  * S1 style sheet
  * choice only
*
  * Diagram centered on the math axis or on a row
  * Options for the diagram (`center yshift`; TikZ `baseline`)
  * absent
  * C1 (a named baseline point of a picture)
  * manual: inline diagram
  * position only
*
  * Background color for gaps of crossing and description labels
  * Options for the diagram (`background color`)
  * absent
  * C1 (the gap is a true cut of the path, so no background color is needed)
  * G-30 Commutative cube
  * exact: the cut as data
*
  * Scaling a diagram
  * Miscellanea (TikZ `scale` with `transform shape`)
  * present: fitted to the page width
  * kept (C1)
  * none needed
  * tested only
*
  * The ampersand as cell separator, and its replacement
  * Miscellanea, Using the ampersand
  * absent
  * not supported this round: no TikZ syntax
  * none
  * none
*
  * Use with external pictures and other syntax helpers
  * Miscellanea
  * absent
  * not supported this round: no TikZ syntax
  * none
  * none
:::

# Table 4: tkz-euclide
%%%
tag := "range-table-4-tkz-euclide"
%%%

The references are the names of chapters of the tkz-euclide documentation (version 5), with the
family of macros. The authors wrote the macro names from their knowledge of the documentation. They
did not compare each line with it. In this table, "any field" is any ordered field that the point
type of the picture uses; the rational numbers are the usual field. The words "with a root" refer to
a field that contains the necessary square root, for example `QSqrt d`. An enclosure is a point that
certified rational balls give (`Exact.Enclosed`). Package F1 supplies each row, unless the row names
a different package.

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
  * G-05 Desargues
  * exact
*
  * Point by polar coordinates
  * Definition of a point (`\tkzDefPoint` with an angle and a length)
  * partial: `Plane.polar` (floating), `Zeta5`
  * F1
  * G-07 Pentagon construction
  * exact for a turn in the field; else illustration
*
  * Point relative to another (`shift`) and several points at once
  * Definition of a point (`\tkzDefShiftPoint`, `\tkzDefPoints`)
  * present: Lean arithmetic
  * F1
  * G-01 Pythagoras
  * exact
*
  * Midpoint
  * Special points (`\tkzDefMidPoint`)
  * present: `Exact.midpointQ`, `Exact.midpoint`
  * F1
  * G-02 Nine-point circle
  * exact in any field
*
  * Barycenter with weights
  * Special points (`\tkzDefBarycentricPoint`)
  * absent
  * F1
  * G-02 Nine-point circle
  * exact in any field
*
  * Point that divides a segment in a ratio, golden ratio point
  * Special points (`\tkzDefGoldenRatio`; `\tkzDefPointWith` linear)
  * partial: `Exact.lerp`; `QSqrt5.phi`
  * F1
  * G-07 Pentagon construction
  * exact; the golden point: exact over the rationals with root 5
*
  * Harmonic conjugate
  * Special points (`\tkzDefHarmonic`)
  * absent
  * F1
  * G-05 Desargues (variant)
  * exact in any field
*
  * Centers of similitude of two circles
  * Special points (`\tkzDefSimilitudeCenter`)
  * absent
  * F1
  * G-06 Steiner chain
  * exact in any field (radii in the field)
*
  * Points at equal distance on a line from a point
  * Special points (`\tkzDefEquiPoints`)
  * absent
  * F1
  * G-07 Pentagon construction
  * exact with a root, else enclosure
*
  * Middle of an arc
  * Special points (`\tkzDefMidArc`)
  * absent
  * F1
  * G-03 Inscribed angle
  * exact with a root, else enclosure
*
  * Triangle centers: centroid, circumcenter, orthocenter, nine-point (Euler) center
  * Special points relating to a triangle (`\tkzDefTriangleCenter` with `centroid`, `circum`,
    `ortho`, `euler`)
  * absent as helpers
  * F1
  * G-02 Nine-point circle; X-08 Triangle centers
  * exact in any field
*
  * Triangle centers that need side lengths: incenter, excenters, Gergonne, Nagel, Spieker,
    mittenpunkt, Feuerbach
  * Special points relating to a triangle (`in`, `ex`, `gergonne`, `nagel`, `spieker`,
    `mittenpunkt`, `feuerbach`)
  * absent
  * F1
  * X-08 Triangle centers
  * exact when the three side lengths are in the field (for example a Pythagorean triangle); else
    enclosure
*
  * Symmedian (Lemoine) point
  * Special points relating to a triangle (`symmedian`, `lemoine`, `grebe`)
  * absent
  * F1
  * X-08 Triangle centers (variant)
  * exact in any field (weights are squared side lengths)
*
  * Point by translation, central symmetry, reflection in a line, homothety, projection
  * Definition of points by transformation (`\tkzDefPointBy` with `translation`, `symmetry`,
    `reflection`, `homothety`, `projection`)
  * partial: `Exact.foot` (projection)
  * F1
  * G-37 Reflection principle
  * exact in any field
*
  * Point by rotation
  * Definition of points by transformation (`rotation`, `rotation in rad`)
  * partial: exact turns of motions (fifth turns, quarter turns)
  * F1
  * G-07 Pentagon construction
  * exact for a turn in the field; an angle in degrees or radians: illustration
*
  * Point by inversion in a circle
  * Definition of points by transformation (`inversion`, `inversion negative`)
  * absent
  * F1
  * G-06 Steiner chain
  * exact in any field
*
  * Transformations of several points at once
  * Definition of points by transformation (`\tkzDefPointsBy`)
  * present: `List.map`
  * F1
  * G-06 Steiner chain
  * exact
*
  * Point from a vector: collinear, orthogonal, with a given length
  * Defining points using a vector (`\tkzDefPointWith` with `linear`, `orthogonal`, `colinear`, and
    the `normed` forms)
  * absent
  * F1
  * G-01 Pythagoras
  * exact in any field; the normed forms: exact with a root, else enclosure
*
  * Random points on a segment, line, circle, or in a rectangle or disk
  * Random point definition (`\tkzDefRandPointOn`)
  * absent
  * not supported this round: a picture has no randomness; a seeded form can follow
  * none
  * none
*
  * Point on a line or circle at a parameter
  * Definition of a point (`\tkzDefPointOnLine`, `\tkzDefPointOnCircle`)
  * partial: `Exact.lerp`; `circlePoint` (rational points of a circle)
  * F1
  * G-03 Inscribed angle
  * exact on a line; on a circle: exact by the rational parametrization, by angle: illustration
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
  * The straight lines (`\tkzDrawLine`, `\tkzDrawSegment` with `add`)
  * present: `Plane.line`, `ray`, `segment` (lines clipped to the frame)
  * R1, F1
  * G-05 Desargues
  * exact: the two points
*
  * Perpendicular bisector (mediator)
  * The straight lines (`\tkzDefLine` with `mediator`)
  * absent
  * F1
  * G-02 Nine-point circle
  * exact in any field
*
  * Perpendicular and parallel through a point
  * The straight lines (`perpendicular`, `orthogonal`, `parallel`)
  * partial: `Exact.foot`
  * F1
  * G-01 Pythagoras
  * exact in any field
*
  * Angle bisector, inner and outer
  * The straight lines (`bisector`, `bisector out`)
  * absent
  * F1
  * G-03 Inscribed angle
  * exact when the two side lengths are in the field; else enclosure
*
  * Altitude, median, symmedian and Euler line of a triangle
  * The straight lines (`altitude`, `symmedian`, `euler`)
  * absent
  * F1
  * G-02 Nine-point circle
  * exact in any field
*
  * Tangent to a circle at a point
  * The straight lines (`tangent at`)
  * absent
  * F1
  * G-08 Tangent and secant (circle variant)
  * exact in any field
*
  * Tangents to a circle from a point
  * The straight lines (`tangent from`)
  * absent
  * F1
  * G-06 Steiner chain
  * exact with a root, else enclosure
*
  * Common tangents of two circles
  * The circles (tangents by similitude centers)
  * absent
  * F1
  * G-23 Ford circles
  * exact with a root, else enclosure
*
  * Radical axis of two circles
  * The circles (`\tkzDefRadicalAxis`)
  * absent
  * F1
  * G-06 Steiner chain (variant)
  * exact in any field
*
  * Segment marks for equal lengths
  * Marks (`\tkzMarkSegment`, `\tkzMarkSegments`)
  * partial: `Plane.tick`, `tickOn`
  * F1
  * G-02 Nine-point circle
  * decidable: two segments carry the same mark only when their squared lengths are equal
*
  * Marks for parallel lines
  * Marks (arrow marks on segments)
  * absent
  * F1
  * G-01 Pythagoras (variant)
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
  * absent
  * F1
  * G-07 Pentagon construction
  * exact: isosceles right in any field; equilateral and half-equilateral with root 3
*
  * Triangle from a base and two angles
  * Triangles (`two angles`)
  * absent
  * F1
  * G-03 Inscribed angle
  * illustration unless the two directions are given as exact slopes
*
  * Named triangles: 3-4-5 (`pythagore`, `egyptian`), school, golden, Euclid, Cheops
  * Triangles (`pythagore`, `school`, `golden`, `euclid`, `gold`, `cheops`)
  * absent
  * F1
  * G-01 Pythagoras
  * exact: 3-4-5 over the rationals; golden kinds with root 5; school with root 3
*
  * Triangles derived from a triangle: medial, orthic, intouch, excentral, extouch, tangential,
    Euler, Feuerbach
  * Triangles (`\tkzDefSpcTriangle` with `medial`, `orthic`, `intouch`, `excentral`, `extouch`,
    `tangential`, `euler`, `feuerbach`)
  * absent
  * F1
  * G-02 Nine-point circle
  * exact in any field for medial, orthic, tangential and Euler; the others as the incenter row
*
  * Square, rectangle and parallelogram from points
  * Definition of polygons (`\tkzDefSquare`, `\tkzDefRectangle`, `\tkzDefParallelogram`)
  * partial: `Plane.polygon` with computed vertices
  * F1
  * G-01 Pythagoras
  * exact in any field
*
  * Golden rectangle
  * Definition of polygons (`\tkzDefGoldenRectangle`)
  * absent
  * F1
  * G-07 Pentagon construction (variant)
  * exact with root 5
*
  * Regular polygon from center and vertex, or from a side
  * Definition of polygons (`\tkzDefRegPolygon` with `center`, `side`)
  * partial: `Plane.regularPolygon` (floating), exact pentagon with `Zeta5`
  * F1
  * G-07 Pentagon construction
  * exact for 3, 4, 5, 6, 8, 10 and 12 sides in the matching field; other counts: illustration
*
  * Draw and fill polygons, polygonal chains
  * Definition of polygons (`\tkzDrawPolygon`, `\tkzFillPolygon`, `\tkzDrawPolySeg`)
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
  * The circles (`\tkzDefCircle` with `R`; `\tkzDrawCircle`)
  * present: `Plane.circle`, `Plane.Exact.circle`
  * R1, F1
  * G-03 Inscribed angle
  * exact: center and the point; the radius: exact squared, or exact when given
*
  * Circle on a diameter
  * The circles (`diameter`)
  * absent as a helper
  * F1
  * G-03 Inscribed angle (Thales variant)
  * exact in any field
*
  * Circumcircle
  * The circles (`circum`)
  * absent
  * F1
  * G-02 Nine-point circle
  * exact: center in any field; radius squared in the field
*
  * Incircle and excircles
  * The circles (`in`, `ex`)
  * absent
  * F1
  * X-08 Triangle centers
  * as the incenter row
*
  * Nine-point (Euler) circle
  * The circles (`euler`, `nine`)
  * absent
  * F1
  * G-02 Nine-point circle
  * exact: center and squared radius in any field; decidable: the nine points lie on it
*
  * Spieker circle
  * The circles (`spieker`)
  * absent
  * F1
  * X-08 Triangle centers (variant)
  * as the incenter row
*
  * Apollonius circle of two points and a ratio
  * The circles (`apollonius`)
  * absent
  * F1
  * G-04 Conics (locus variant)
  * exact: center and squared radius in any field
*
  * Circle orthogonal to a circle, through one or two points
  * The circles (`orthogonal from`, `orthogonal through`)
  * absent
  * F1
  * G-29 Hyperbolic tiling (one geodesic)
  * exact: center and squared radius in any field
*
  * Circle by transformation: translation, homothety, reflection, symmetry, rotation, inversion
  * The circles (`\tkzDefCircleBy`)
  * absent
  * F1
  * G-06 Steiner chain
  * exact in any field (rotation: for a turn in the field)
*
  * Semicircle
  * The circles (`\tkzDrawSemiCircle`)
  * partial: `Plane.arc`
  * F1
  * G-03 Inscribed angle (Thales variant)
  * exact: the diameter's ends
*
  * Arc by center and two points, or by angles, or by radius
  * Sectors and arcs (`\tkzDrawArc` with `towards`, `rotate`, `R`, `R with nodes`, `angles`,
    `delta`)
  * partial: `Plane.arc` by angles (floating)
  * C1 (`Seg.arc`), F1
  * G-03 Inscribed angle
  * exact: center and end points; by angles: illustration
*
  * Sector, drawn and filled
  * Sectors and arcs (`\tkzDrawSector`, `\tkzFillSector`)
  * present: `Plane.sector`
  * R1, F1
  * G-16 Root systems (Weyl chamber)
  * exact: center and end points
*
  * Regions of two disks: lens, union, difference
  * not a tkz-euclide macro (done with clips)
  * present: `Plane.lens`, `diskUnion`, `diskDifference` with exact arcs
  * R1; C1 (`Picture.Boolean`) for general paths
  * G-42 Venn regions
  * exact: the two disks and the operation; exact: the meeting points with a root
*
  * Ellipse by center and axes
  * The circles and other curves (`\tkzDrawEllipse`)
  * absent in plane figures
  * F1 (`Seg.conic`)
  * G-04 Conics
  * exact: center and axes
*
  * Conics by focus, directrix and eccentricity; by five points
  * not in tkz-euclide (in the companion package tkz-elements)
  * absent
  * F1
  * G-04 Conics
  * exact: the conic's equation in any field; decidable: a given rational point lies on it
*
  * Locus of a point that depends on a parameter
  * Examples (loci by repeated construction)
  * absent
  * F1 (a list of exact points, joined)
  * G-04 Conics (locus variant)
  * exact: each sampled point; the joined curve between samples: illustration
*
  * Power of a point, radical center
  * Miscellaneous tools (`\tkzPowerCircle`; radical axes)
  * absent
  * F1
  * G-06 Steiner chain (variant)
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
  * partial: by hand over the rationals
  * C1 (`Coord` meet), F1
  * G-05 Desargues
  * exact in any field; decidable: parallel lines are refused
*
  * Intersection of a line and a circle
  * Intersections (`\tkzInterLC`, with `R`, `with nodes`)
  * present: `Exact.lineCircle`
  * F1
  * G-07 Pentagon construction
  * exact with a root; else enclosure; tangent and none are told apart only when decided
*
  * Intersection of two circles
  * Intersections (`\tkzInterCC`, with `R`, `with nodes`)
  * present: `Exact.circleCircle`
  * F1
  * G-07 Pentagon construction
  * exact with a root; else enclosure
*
  * Test if two circles meet, if points are collinear, if lines are orthogonal
  * Intersections; Miscellaneous tools (`\tkzTestInterCC`, `\tkzIsLinear`, `\tkzIsOrtho`)
  * partial: `Meeting`, `diskIncidence?`
  * F1
  * G-05 Desargues
  * decidable in any field
*
  * Which of the two intersection points (order by side)
  * Intersections (options `near`, `common`; the documented order rule)
  * partial: `Meeting.two` is an ordered pair
  * F1
  * G-07 Pentagon construction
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
  * Angles (`\tkzMarkAngle` with `arc`, `mark`, `mksize`)
  * partial: `Plane.angleMark` (one arc with an arrowhead option)
  * F1
  * G-03 Inscribed angle
  * exact: the three points; decidable: equal marks only for angles with equal exact cosine and
    orientation
*
  * Right-angle mark, square and dot kinds
  * Angles (`\tkzMarkRightAngle`)
  * absent
  * F1
  * G-01 Pythagoras
  * decidable: only when the dot product is zero
*
  * Filled angle
  * Angles (`\tkzFillAngle`)
  * partial: `Plane.sector`
  * F1
  * G-03 Inscribed angle
  * exact: the three points
*
  * Angle label
  * Angles (`\tkzLabelAngle`)
  * present: `Item.labelFor` on an angle mark
  * F1, C2
  * G-03 Inscribed angle
  * position only
*
  * Measure of an angle or of a slope, as a number
  * Angles (`\tkzFindAngle`, `\tkzGetAngle`, `\tkzFindSlopeAngle`)
  * absent
  * F1
  * G-03 Inscribed angle (measure shown)
  * exact: cosine and sine of the angle in a field with the root; the measure in degrees:
    illustration, or an enclosure by rational balls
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
  * Compass (`\tkzCompass`, `\tkzCompasss` with `delta`, `length`)
  * absent
  * F1
  * G-07 Pentagon construction
  * exact: the center and the point; the extent of the trace: choice only
*
  * Construction traces of a line or of a transformation
  * Compass (`\tkzShowLine`, `\tkzShowTransformation`)
  * absent
  * F1
  * G-07 Pentagon construction
  * exact: the traced centers and points
*
  * Draw and style points
  * Drawing points (`\tkzDrawPoint`, `\tkzDrawPoints` with shape and size)
  * present: `Plane.point`, `MarkerShape`, `Item.size`, halo
  * R1
  * every geometry example
  * choice only for the marker; exact: the point
*
  * Point labels with a side, and automatic sides
  * Labels (`\tkzLabelPoint`, `\tkzLabelPoints`, `\tkzAutoLabelPoints`)
  * present: `Plane.label`, `Placement`, `Placement.auto`
  * R1, C2
  * G-02 Nine-point circle
  * position only
*
  * Labels of segments, lines, circles and arcs
  * Labels (`\tkzLabelSegment`, `\tkzLabelLine`, `\tkzLabelCircle`, `\tkzLabelArc`)
  * partial: `labelBeside`, `Placement.across`
  * F1, C2
  * G-01 Pythagoras
  * position only
*
  * Clip to the frame, to a polygon, a circle or a sector; clip outside
  * Clipping (`\tkzClip`, `\tkzClipPolygon`, `\tkzClipCircle`, `\tkzClipSector`, with `out`)
  * partial: frame clip of lines; group clip on the canvas
  * C1
  * G-06 Steiner chain
  * exact: the clip path
*
  * Frame, bounding box, axes and grid of a figure
  * Bounding box, axes and grid (`\tkzInit`, `\tkzClipBB`, `\tkzGrid`, `\tkzAxeXY`)
  * partial: `Plane.Figure` view; axes in diagrams
  * F1, F2 (a geometry figure over a panel)
  * G-04 Conics
  * exact: the box as data
*
  * Length of a segment as a number; copy a length
  * Miscellaneous tools (`\tkzCalcLength`, `\tkzGetLength`, `\tkzDuplicateSegment`)
  * partial: `Point.dist` (floating), `SqrtOf`
  * F1
  * G-01 Pythagoras
  * exact: the squared length; the length with a root, else enclosure
*
  * Dot product, slope and collinearity as numbers
  * Miscellaneous tools (`\tkzDotProduct`, `\tkzIsLinear`)
  * absent as helpers
  * F1
  * G-05 Desargues
  * exact and decidable in any field
*
  * Protractor and ruler pictograms
  * Tools (`\tkzProtractor`)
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
  * present: `Item.incident`, `diskIncidence?`
  * R1, F1 (marks that the data must satisfy)
  * G-05 Desargues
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
  * absent
  * F3
  * G-15 Dynkin diagrams
  * exact: nodes, bond multiplicities and arrow directions are those of the Cartan matrix given as
    data
*
  * Root systems of rank 2 with chambers
  * rank-2-roots
  * absent
  * F3
  * G-16 Root systems
  * exact: every root, in the rationals with root 3 where needed; decidable: closed under its
    reflections
*
  * Knots from a stored table of diagrams
  * knots; spath3
  * absent
  * F3 (a table of hand-laid diagrams; see question 17)
  * G-25 Trefoil and figure-eight
  * exact: the crossing list (which strand is over) as data; the curve shapes: illustration
*
  * Torus knots
  * knots (by a parametric curve)
  * absent
  * F3
  * G-25 Trefoil (as the torus knot of type 2, 3)
  * exact: the parameters and the crossing pattern; the curve: illustration
*
  * Knot laid out from an arbitrary code
  * no TikZ package does this
  * absent
  * not supported this round: decided by the owner
  * none
  * none
*
  * Braids
  * braids
  * partial: `FinPerm.wiring` (straight strands, crossings without over and under)
  * F3
  * G-27 Braid and its closure
  * exact: the braid word; decidable: the permutation of the strands
*
  * String diagrams of monoidal categories
  * no single standard package (drawn with TikZ nodes and curves)
  * absent
  * F3
  * G-32 Zig-zag identities
  * exact: the boxes, wires and their connections as data; wire shapes: illustration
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
  * F3 as an illustration; exact form not supported this round: decided by the owner
  * G-29 Hyperbolic tiling
  * illustration
*
  * Modular fundamental domain
  * no special package
  * absent
  * F3, X4
  * X-12 Modular fundamental domain
  * exact: the boundary lines and the unit-circle arc; the tiling by translates: illustration (see
    question 12)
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
  * F2 (the raster mechanism of phase coloring)
  * manual: escape-time raster
  * illustration
*
  * Automata and transition diagrams
  * automata library
  * absent
  * F3
  * G-39 DFA
  * exact: the automaton; decidable: accepts or rejects a given word
*
  * Simplicial complexes
  * no special package
  * absent
  * F3
  * G-28 Simplicial complex
  * exact: the faces drawn are the faces of the data; decidable: closed under taking faces
*
  * Feynman-style graphs
  * tikz-feynman
  * absent
  * not supported this round as a kind: a physics convention with its own layout; wavy and curly
    lines come from C1 decorations (see question 3)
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
  * absent
  * F2 (a panel with one axis; see question 10)
  * G-23 Ford circles (base line); manual: intervals
  * exact: every marked point and whether each end is open or closed
*
  * Venn diagrams of up to three sets
  * venndiagram
  * present: `SetSystem.venn`
  * R5; C1 (`Picture.Boolean`) for shaded regions
  * G-42 Venn regions
  * exact: each element is inside exactly the circles of its sets; shaded region: exact for disks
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
  * present: `FinPoset`
  * R5
  * G-17 Galois correspondence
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
  * partial: `Forest` without node text boxes of varying size
  * F4
  * G-22 Stern-Brocot tree
  * exact: the parent links; position only for boxes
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
  * F2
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
  * absent
  * C1 (marks on paths), G1
  * G-26 Torus as a square
  * exact: the edge word as data
*
  * Pictures of proofs without words (dissections)
  * no special package
  * partial: polygons with exact vertices
  * F1
  * G-01 Pythagoras
  * exact: the pieces; decidable: equal areas by exact arithmetic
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
  * C1, F2
  * R-03 VectorOnGrid
  * exact: the vector and the grid lines
*
  * GradientImageFromArray: a raster made from an array, in a frame
  * Example Gallery, Basic Concepts
  * partial: `Image` values; not inside a vector picture in SVG
  * C1 (`Elem.raster`)
  * R-04 RasterGradient
  * exact: the pixel array as data (integers); its place: exact frame
*
  * BooleanOperations: union, intersection, difference and exclusion of two ellipses
  * Example Gallery, Basic Concepts
  * partial: the three operations on two disks (`Plane.lens`, `diskUnion`, `diskDifference`)
  * C1 (`Picture.Boolean`)
  * R-05 PathBooleans
  * exact: the operands and the operation; the result outline: exact for disks, else illustration
*
  * PointMovingOnShapes: a circle grows, a dot moves along it and turns about a point
  * Example Gallery, Animations
  * partial: turns and slides of `Plane.Motion`; no motion along a path
  * A0, A7
  * R-06 DotOnShapes
  * exact: the pose at rational times for turns; along a path by arc length: illustration
*
  * MovingAround: a square shifts, changes color, scales and rotates in turn
  * Example Gallery, Animations
  * partial: slides, turns, fades; no color change, no scale step
  * A0, A2 (color between named theme colors)
  * R-07 SquareTour
  * exact: the poses; choice only for the colors
*
  * MovingAngle: a line turns, an angle mark and its label follow a tracked value
  * Example Gallery, Animations
  * partial: turning actors, labels that stay upright
  * A7 (trackers and dependent elements)
  * R-08 OpeningAngle
  * exact: the pose at rational times when the tracked turn is rational; position only for the label
*
  * MovingDots: two dots move, a line between them follows
  * Example Gallery, Animations
  * partial: slides; no dependent element
  * A7
  * R-09 LinkedDots
  * exact: the ends of the line are the dots at every rational time
*
  * MovingGroupToDestination: a group shifts so that one member reaches a target
  * Example Gallery, Animations
  * partial: an actor can be a group
  * A0
  * R-10 GroupToTarget
  * exact: the shift vector is the difference of the two points
*
  * MovingFrameBox: a box moves from one part of a formula to another
  * Example Gallery, Animations
  * absent (no formula parts)
  * A6, L1 (named parts)
  * R-11 FormulaFrameBox
  * position only: the box surrounds the named part for every measure
*
  * RotationUpdater: a line turns one way, then the other, by an updater
  * Example Gallery, Animations
  * partial: turns by exact fractions
  * A0, A7
  * R-12 SpinningLine
  * exact: the turn at every rational time
*
  * PointWithTrace: a moving dot leaves its path behind it
  * Example Gallery, Animations
  * absent
  * A7 (trail of a tracked point), C1 (stroke trim)
  * R-13 DotWithTrail
  * exact: the trail is the path of the point up to the time, for piecewise-linear and circular
    moves
*
  * SinAndCosFunctionPlot: axes, two curves, labels, a vertical line (a still)
  * Example Gallery, Plotting with Manim
  * present: `Plot.Figure` with annotations
  * R4, F2 (ticks in multiples of pi)
  * R-14 SineCosinePlot
  * illustration: the curves; a bound over the reals with `CertifiedPlot`
*
  * ArgMinExample: a dot slides on a curve to its minimum
  * Example Gallery, Plotting with Manim
  * absent
  * A7, F2
  * R-15 MinimumSeeker
  * exact: the dot is on the graph at rational times for a rational function
*
  * GraphAreaPlot: two curves, an area between them, Riemann rectangles (a still)
  * Example Gallery, Plotting with Manim
  * partial: `Series.area`, `band`, bars
  * F2 (fill between)
  * R-16 AreaAndRectangles
  * exact: the rectangles for rational data; the curves: illustration or certified
*
  * PolygonOnAxes: a rectangle under a hyperbola changes with a tracked value
  * Example Gallery, Plotting with Manim
  * absent
  * A7, F2
  * R-17 RectangleUnderHyperbola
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
  * absent
  * A7 (camera)
  * R-19 CameraFollowsGraph
  * exact: the view box at rational times for exact moves; else illustration
*
  * MovingZoomedSceneAround: a zoomed inset of a region, moved and scaled
  * Example Gallery, Special Camera Settings
  * absent
  * A7 (zoomed inset)
  * R-20 ZoomedInset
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
  * absent
  * A6, A5, A7 (warp clip; see question 15)
  * R-21 Opening
  * position only: the formula; illustration: the warp
*
  * SineCurveUnitCircle: a dot goes round a circle and its height draws a sine curve
  * Example Gallery, Advanced Projects
  * absent
  * A7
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
  * absent
  * A0, A2 (stroke trim; `stroke-dashoffset` on the web)
  * R-06 DotOnShapes
  * exact: the drawn fraction at rational times; its end point on a curve: illustration
*
  * Write and Unwrite: text or a formula is written stroke by stroke
  * `animation.creation`
  * absent
  * A6
  * R-21 Opening
  * choice only: the order of the parts; illustration: the strokes
*
  * DrawBorderThenFill
  * `animation.creation`
  * absent
  * A0, A2
  * R-01 LogoAssembly
  * exact: the two phases and their times
*
  * ShowIncreasingSubsets, ShowSubmobjectsOneByOne
  * `animation.creation`
  * partial: actors appear and vanish at keys
  * A0 (lag starts)
  * R-16 AreaAndRectangles
  * exact: which elements are shown at each rational time
*
  * AddTextLetterByLetter, RemoveTextLetterByLetter, AddTextWordByWord, TypeWithCursor,
    UntypeWithCursor
  * `animation.creation`
  * absent
  * A6 (parts shown in order)
  * R-21 Opening
  * exact: which parts are shown at each time
*
  * SpiralIn
  * `animation.creation`
  * absent
  * A7 (effects)
  * R-01 LogoAssembly
  * illustration
*
  * ShowPartial
  * `animation.creation`
  * absent
  * A0 (stroke trim between two fractions)
  * R-13 DotWithTrail
  * exact: the two fractions
*
  * FadeIn and FadeOut, with shift and scale
  * `animation.fading`
  * partial: fades of `Plane.Motion` (opacity only)
  * A0, A2
  * R-21 Opening
  * exact: the opacity at rational times; choice only for how it looks
*
  * GrowFromCenter, GrowFromPoint, GrowFromEdge, GrowArrow, SpinInFromNothing
  * `animation.growing`
  * absent
  * A0 (scale about a point), A7
  * R-06 DotOnShapes
  * exact: the scale factor and its center at rational times
*
  * Transform, ReplacementTransform, TransformFromCopy
  * `animation.transform`
  * partial: morphs between paths with the same commands; crossfade otherwise
  * A5 (`PILean.Path.Morph`)
  * R-21 Opening
  * exact: the two end pictures; the shapes between them: illustration
*
  * ClockwiseTransform, CounterclockwiseTransform
  * `animation.transform`
  * absent
  * A5 (a morph with a turn)
  * R-06 DotOnShapes (variant)
  * exact: the ends; illustration between
*
  * MoveToTarget, ApplyMethod, the `.animate` syntax
  * `animation.transform`
  * partial: a step states the next key figure
  * A0 (an act from the present pose to a target pose)
  * R-07 SquareTour
  * exact: the target pose
*
  * ApplyMatrix
  * `animation.transform`
  * absent
  * A0 (a linear act, exact)
  * X-07 Matrix on the grid
  * exact: at time t the map is the stated combination of the identity and the matrix
*
  * ApplyFunction, ApplyPointwiseFunction, ApplyPointwiseFunctionToCenter, ApplyComplexFunction
  * `animation.transform`
  * absent
  * A7 (warp clip, sampled)
  * R-21 Opening
  * illustration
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
  * absent
  * A0
  * R-20 ZoomedInset
  * exact
*
  * Swap, CyclicReplace
  * `animation.transform`
  * partial: slides
  * A0
  * P-02 SortingStrands
  * exact: the permutation of the places
*
  * FadeTransform, FadeTransformPieces
  * `animation.transform`
  * partial: crossfade where a morph cannot be made
  * A5
  * R-11 FormulaFrameBox (variant)
  * exact: the ends; illustration between
*
  * TransformMatchingTex
  * `animation.transform_matching_parts`
  * absent
  * A6 (matching named parts of LeAnTeX)
  * R-21 Opening
  * decidable: which part goes to which part; position only for the ends; illustration between
*
  * TransformMatchingShapes
  * `animation.transform_matching_parts`
  * absent
  * A6 (matching equal glyph outlines)
  * R-21 Opening (variant)
  * decidable: the matching; illustration between
*
  * MoveAlongPath
  * `animation.movement`
  * absent
  * A0, A7 (path length from C1)
  * R-06 DotOnShapes
  * exact on line segments and on circles by exact turns; by arc length on a curve: illustration
*
  * Homotopy, ComplexHomotopy, SmoothedVectorizedHomotopy, PhaseFlow
  * `animation.movement`
  * absent
  * A7 (warp clip, sampled; PhaseFlow from the vector field of F2)
  * R-21 Opening
  * illustration
*
  * Rotate and Rotating
  * `animation.rotation`
  * present: turns by exact fractions about a center (`Plane.Motion`)
  * A0, A1
  * P-01 ExactClock
  * exact: the turn at every rational time, as a fraction of a full turn
*
  * Indicate, Flash, FocusOn, Circumscribe, ShowPassingFlash, ApplyWave, Wiggle, Blink
  * `animation.indication`
  * absent
  * A7 (effects)
  * R-11 FormulaFrameBox; R-16 AreaAndRectangles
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
  * absent
  * A7 (effects)
  * R-09 LinkedDots (variant)
  * illustration
*
  * ChangingDecimal, ChangeDecimalToValue, DecimalNumber and Variable displays
  * `animation.numbers`
  * absent
  * A7, C2 (the number is typeset again at each shown value)
  * R-17 RectangleUnderHyperbola
  * exact: the displayed value at each stated time is the tracked value rounded by a stated rule; on
    the web the display changes in steps
*
  * TracedPath
  * `animation.changing`
  * absent
  * A7
  * R-13 DotWithTrail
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
  * absent
  * A7
  * R-08 OpeningAngle
  * exact: the value at rational times (a rational function of time for exact rates)
*
  * Updaters and `always_redraw`
  * mobject updaters; `animation.updaters` (UpdateFromFunc, UpdateFromAlphaFunc,
    MaintainPositionRelativeTo)
  * partial: a figure as a function of a parameter in `Explorer` and `Animation.frame`
  * A7 (dependent elements: a pure function of the tracked values)
  * R-09 LinkedDots
  * exact: the dependent element is the stated function of the values at every rational time
*
  * AnimationGroup
  * `animation.composition`
  * partial: moves of one step run together; panels on one clock
  * A0 (clips in parallel)
  * R-07 SquareTour
  * exact: start and end time of every clip
*
  * Succession
  * `animation.composition`
  * partial: steps in order on a `Timeline`
  * A0 (clips in sequence; tiling proved)
  * R-07 SquareTour
  * exact: clip times tile the scene
*
  * LaggedStart and LaggedStartMap
  * `animation.composition`
  * absent
  * A0 (lag starts)
  * R-21 Opening
  * exact: each start time
*
  * Wait and Add
  * `animation.animation`
  * present: rests of a `Timeline` (`Pacing.hold`)
  * A0
  * every scene
  * exact: the times
*
  * ChangeSpeed
  * `animation.speedmodifier`
  * absent
  * A0 (a rate on a group of clips)
  * P-01 ExactClock (variant)
  * exact for polynomial rates
*
  * Rate functions: linear, smooth, smoothstep and its higher forms, there-and-back, rush into, rush
    from, running start, lingering, double smooth
  * `utils.rate_functions`
  * partial: cubic Bézier `Easing` (floating between key times)
  * A0 (`Scene.Rate`: polynomial and piecewise-polynomial rates, exact)
  * S1 style sheet (rate chart)
  * exact: progress at every rational time
*
  * Standard easing family by polynomials: quad, cubic, quart, quint, back, bounce
  * `utils.rate_functions` (the `ease_in_`, `ease_out_`, `ease_in_out_` functions)
  * partial: `Easing` covers some by cubic Bézier
  * A0
  * S1 style sheet (rate chart)
  * exact
*
  * Easing by sine, exponential, circular and elastic functions
  * `utils.rate_functions`
  * absent
  * not supported this round: they need the platform's math library, and layout bytes must agree on
    every machine; a cubic Bézier easing gives the look
  * none
  * none
*
  * MovingCameraScene: camera frame moved, zoomed, saved and restored
  * `scene.moving_camera_scene`
  * absent
  * A7 (camera; strokes scale with the zoom)
  * R-19 CameraFollowsGraph
  * exact: the view box at rational times
*
  * ZoomedScene
  * `scene.zoomed_scene`
  * absent
  * A7
  * R-20 ZoomedInset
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
  * partial: captions for the steps of a motion
  * A0, A8 (named clips give the slide breaks)
  * P-05 FrameExactVideo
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
  * partial: `pilean-leantex`
  * C2, A6
  * R-21 Opening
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
  * absent
  * A7, C2
  * R-17 RectangleUnderHyperbola
  * exact: the shown value
*
  * Axes, NumberLine, NumberPlane, ComplexPlane, PolarPlane
  * `mobject.graphing.coordinate_systems`; `mobject.graphing.number_line`
  * partial: plot panels; no free number plane in plane figures
  * F2
  * R-03 VectorOnGrid
  * exact: lines and ticks
*
  * Function graphs, parametric and implicit curves
  * `mobject.graphing.functions`
  * partial: function series
  * F2 (implicit curves by the contour builder)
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
  * F2
  * R-16 AreaAndRectangles
  * exact for rational data
*
  * VectorField, ArrowVectorField, StreamLines
  * `mobject.vector_field`
  * absent
  * F2 (fields); stream lines as sampled curves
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
  * partial: Cayley tables, `CellPlot`
  * F4 (grid helper), C2
  * X-04 Quaternion and alternating groups
  * exact: the entries
*
  * ImageMobject
  * `mobject.types.image_mobject`
  * partial: `Image` values
  * C1 (`Elem.raster`)
  * R-04 RasterGradient
  * exact: the pixel data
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
  * every reel scene
  * tested only: snapshot against the baker at every boundary and inside every segment
*
  * Play, pause and scrub controls on a page
  * not in Manim
  * partial: explorers have previous, play, next and a slider; animations have none
  * A2 (standard controls; the animation still plays with script off)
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
  * GIF
  * Output settings (`--format gif`)
  * present: `FrameSeq.toGif` (writer and reader)
  * A3 (bake from a scene)
  * every reel scene
  * exact: frame `i` is the drawing at time `i / fps`; pixels: tested only
*
  * Animated PNG
  * not in Manim
  * present: `FrameSeq.toApng`
  * A3
  * every reel scene
  * as GIF
*
  * PNG sequence
  * Output settings (`--format png`)
  * partial: frames of an `Animation`
  * A3 (incremental and parallel drawing, byte-equal to a naive redraw)
  * P-05 FrameExactVideo
  * as GIF
*
  * Video with exact frames (QuickTime, Animation codec)
  * Output settings (`--format mov`; Manim calls an outside encoder)
  * absent
  * A4 (written in Lean; read back by an independent Lean reader)
  * P-05 FrameExactVideo
  * exact: the stored frame `i` decodes to the baked frame `i` (round trip tested); pixels: tested
    only
*
  * Compressed video that plays everywhere (H.264 in MP4, or WebM)
  * Output settings (`--format mp4`, `--format webm`)
  * absent
  * not supported this round: package A14 is planned for later
  * none
  * none
*
  * Transparent background video
  * Output settings (`--transparent`)
  * absent
  * A4 (the Animation codec holds alpha)
  * P-05 FrameExactVideo (variant)
  * tested only
*
  * Slides: one page or numbered still for each named break
  * not in Manim core (the plugin manim-slides)
  * absent
  * A8 (PDF pages in `Pdf.Write`, numbered stills)
  * P-05 FrameExactVideo
  * exact: page `k` is the picture at the time of break `k`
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
  * present for plane motions (theme rules, roles)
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
the build reports this and the figure gets a weaker standing. The authors made sure that the Mathlib
names in this table are in Mathlib at the revision that the plan uses (`fc4f59e5`). Packages X0 to
X4 must confirm the exact statements.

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
  * `SimpleGraph (Fin n)` by `FinGraph.ofSimpleGraph`
  * present: binding and theorem written by hand for each figure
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
  * an order with `Fin n ≃ α` by `FinPoset.ofOrder`
  * present (by hand): divisors of 60, subsets, subgroups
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
  * `Subgroup G` through `FinPoset.ofOrder`
  * present (by hand): subgroups of `DihedralGroup 4`, normal ones marked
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
  * Mathlib's `BinaryTree`
  * absent
  * X0 (new binding)
  * X-02 Catalan objects
  * exact: the parent links
*
  * Quivers
  * Mathlib's `Quiver` on a finite type
  * absent (core `FinQuiver` exists)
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
  * `EuclideanSpace ℝ (Fin 2)` points with rational or quadratic coordinates
  * absent
  * X0 (new binding)
  * X-08 Triangle centers
  * exact: the drawn point is the Mathlib point
*
  * Probability mass functions
  * `PMF` on a finite type with rational masses
  * absent
  * X0 (new binding)
  * manual: binomial distribution (`PMF.binomial`)
  * exact: each bar's height is the mass, when the masses are rational
*
  * 2 by 2 matrices acting on the plane
  * `Matrix (Fin 2) (Fin 2) ℚ`
  * absent
  * X3
  * X-07 Matrix on the grid
  * exact: each image point is the matrix applied to the lattice point
*
  * Finite automata
  * `DFA`
  * absent
  * not supported this round as a binding: F3 delivers the core kind; a binding is a candidate for a
    later round
  * none
  * none
*
  * Simplicial complexes
  * `Geometry.SimplicialComplex`
  * absent
  * not supported this round as a binding: F3 delivers the core kind; Mathlib's complexes are
    geometric and need real points
  * none
  * none
*
  * Dynkin diagrams from Cartan matrices
  * `CartanMatrix`, `CoxeterMatrix`
  * absent
  * not supported this round as a binding: F3 delivers the core kind; a binding is a candidate for a
    later round
  * none
  * none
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
  * `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `completeBipartiteGraph`,
    `SimpleGraph.circulantGraph`, `SimpleGraph.turanGraph`, `SimpleGraph.hasse`,
    `⊤ : SimpleGraph (Fin n)`
  * an explorer: family on the steps, `n` on the slider
  * X2
  * linked
  * for every grid point, an edge is drawn exactly when the Mathlib graph has it
*
  * X-02 Catalan objects
  * `catalan`, `DyckWord`, `DyckWord.card_dyckWord_semilength_eq_catalan`,
    `BinaryTree.treesOfNumNodesEq`, `catalan_eq_centralBinom_div`
  * all Dyck paths and all binary trees of size `n` side by side, `n` up to 4
  * X2
  * linked
  * the drawn objects are exactly the elements of the Mathlib finite sets, each once; their number
    is `catalan n`
*
  * X-03 Pascal mod 2
  * `Nat.choose`, `Choose.choose_modEq_choose_mod_mul_choose_div_nat` (Lucas)
  * the first 64 rows of Pascal's triangle, odd entries filled
  * X2
  * linked
  * cell `(n, k)` is filled exactly when `Nat.choose n k` is odd
*
  * X-04 Quaternion and alternating groups
  * `QuaternionGroup 2`, `alternatingGroup (Fin 4)`, `Subgroup.Normal`
  * Cayley table, Cayley graph and subgroup lattice of each
  * X2
  * linked
  * the table holds the products; the lattice holds all subgroups; normal ones are in color
*
  * X-05 Burnside necklaces
  * `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`, `MulAction.orbitRel`, `ZMod n`
    acting on colorings
  * all necklaces of `n` beads in `k` colors, one for each orbit, with the count
  * X3
  * linked
  * the drawn necklaces are one from each orbit of the rotation action; their number satisfies
    Burnside's formula
*
  * X-06 Sums of two squares
  * `Nat.Prime.sq_add_sq`, `Nat.eq_sq_add_sq_iff`
  * a grid of `1` to `400`, marked where `n = x² + y²`; the lattice circle for one `n`
  * X3
  * linked
  * a cell is marked exactly when `n` is a sum of two squares
*
  * X-07 Matrix on the grid
  * `Matrix (Fin 2) (Fin 2) ℚ`, `Matrix.mulVec`, `Matrix.det`
  * an animation: the unit grid and the unit square carried to their images
  * X3
  * linked for the end poses and for every rational time; the web playback between key times is
    tested, not proved
  * the pose at time `t` is the stated combination of the identity and the matrix; the image square
    has area `det`
*
  * X-08 Triangle centers
  * `Affine.Simplex.centroid`, `circumcenter`, `orthocenter`, `incenter`, `ninePointCircle`,
    `eulerPoint`
  * a triangle with its centers, the Euler line and the nine-point circle
  * X3
  * linked for a triangle whose needed points are in the field; the fifth standing if a point is
    given by an enclosure
  * each drawn point is the Mathlib point of the triangle; the centroid, circumcenter and
    orthocenter are collinear
*
  * X-09 Bernstein approximation
  * `bernsteinPolynomial`, `bernsteinApproximation`, `bernsteinApproximation_uniform`
  * an explorer over `n`: a function and its Bernstein polynomials
  * X4
  * linked
  * the plotted values on the grid are those of `bernsteinApproximation n f`; nothing is stated
    between samples; the convergence theorem is cited, not drawn
*
  * X-10 Riemann sums
  * `BoxIntegral.integralSum`, `intervalIntegral`
  * an explorer over the number of parts: rectangles under a curve, with the sum
  * X4
  * linked for the rectangles and the sum; the fifth standing if the curve is a floating plot
  * each rectangle's height is the function at its tag; the shown sum is the Riemann sum
*
  * X-11 Snake lemma
  * `CategoryTheory.ShortComplex.SnakeInput`, `SnakeInput.δ`, `SnakeInput.snake_lemma`
  * the two-row diagram with kernels, cokernels and the connecting map as a bent arrow
  * X4
  * linked
  * for every snake input, the drawn arrows are its morphisms, the squares commute and the six-term
    sequence is exact
*
  * X-12 Modular fundamental domain
  * `ModularGroup.fd`, `ModularGroup.fdo`, `ModularGroup.exists_smul_mem_fd`, `UpperHalfPlane`
  * the domain with its boundary, the points `i` and `ρ`, and its translates
  * X4
  * the fifth standing: exact boundary, illustration tiling (see question 12)
  * the boundary is the two lines and the arc that define `ModularGroup.fd`; the translates are an
    illustration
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
  * F2
*
  * G-09
  * Epsilon-delta picture of a limit
  * analysis
  * a band of height two epsilon about the limit and the matching band of width two delta
  * bands, braces, custom ticks with LaTeX labels
  * F2
*
  * G-10
  * Fourier partial sums of a square wave
  * analysis
  * partial sums approach a square wave, with overshoot at the jumps
  * several function series, legend inside the plot, step series
  * F2
*
  * G-11
  * Slope field with solution curves
  * analysis
  * the direction field of the logistic equation and three solutions
  * slope field, curves over it, equilibria as lines
  * F2
*
  * G-12
  * Contours with gradient
  * analysis
  * level curves of a saddle and its gradient field, orthogonal to them
  * contours by marching squares, vector field, color bar
  * F2
*
  * G-13
  * Phase portrait of a rational function
  * analysis
  * the argument of a rational function as color, with its zeros and poles
  * raster inside a vector picture, exact overlay, color wheel legend
  * F2
*
  * G-14
  * Polar curves
  * analysis
  * a rose, a cardioid and a lemniscate
  * polar axis, polar plots, equal units
  * F2
*
  * G-15
  * Dynkin diagrams
  * algebra
  * the diagrams of the finite types A to G
  * Dynkin kind, multiple bonds with arrows, a matrix of small pictures
  * F3, F4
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
  * F4
*
  * G-22
  * Stern-Brocot tree
  * number theory
  * every positive fraction once, by mediants
  * tree layout with LaTeX fractions in nodes, multipart nodes
  * F4
*
  * G-23
  * Ford circles
  * number theory
  * circles over the fractions `p/q` of radius `1/(2q²)`; neighbors of a Farey sequence are tangent
  * exact rational circles, tangency decided exactly, number line
  * F1, F2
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
  * knot table, cross-over gaps, smooth cubic strands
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
  * F2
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
  * F4, F2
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
  * F4
*
  * G-42
  * Venn regions by Boolean operations
  * logic and computer science
  * the eight regions of three sets, each shaded as a Boolean combination
  * true path union, intersection and difference; fill rules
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
examples of the Manim gallery have no scene.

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
  * a title and a formula are written, the title changes, a grid appears and is warped
  * formula writing, matching morph, lagged starts, warp clip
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
  * 196
  * 40
  * 68
  * 88
  * 178
  * 18
*
  * Table 2: pgfplots
  * 69
  * 27
  * 4
  * 38
  * 56
  * 13
*
  * Table 3: tikz-cd
  * 56
  * 21
  * 12
  * 23
  * 54
  * 2
*
  * Table 4: tkz-euclide
  * 78
  * 16
  * 20
  * 42
  * 76
  * 2
*
  * Table 5: specialized mathematical pictures
  * 35
  * 13
  * 5
  * 17
  * 32
  * 3
*
  * Table 6: Manim Community
  * 110
  * 14
  * 40
  * 56
  * 94
  * 16
*
  * Table 7: Mathlib figures
  * 27
  * 18
  * 0
  * 9
  * 24
  * 3
*
  * All capability tables
  * 571
  * 149
  * 149
  * 273
  * 514
  * 57
:::

The other lists contain 12 Mathlib showpieces, 42 gallery pictures, 22 reel scenes that match the
Manim gallery, and 5 scenes of PILean. The Manim gallery has 27 examples: 22 have a scene, and 5 are
three-dimensional.

# Questions for the Owner
%%%
tag := "range-questions"
%%%

The file {sourceFile}`docs/TIKZ-RANGE.md` ends with numbered questions for the owner of the
project. Each question has a recommended answer. The questions are about the rows that the
checklist marks "not supported this round", and about work that the checklist shows to be
missing from a package of the plan or too large for it. The work on the capabilities starts
after the owner answers them.
