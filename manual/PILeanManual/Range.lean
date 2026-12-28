/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.Meta

/-!
# The TikZ and Manim range

The capabilities that a user of TikZ, pgfplots, tikz-cd, tkz-euclide and Manim looks for: what
PILean has, the names of the declarations, where to look, and which data of the picture are exact.
The page mirrors the tables of `docs/TIKZ-RANGE.md`.
-/

open Verso.Genre Manual
open PILeanManual

#doc (Manual) "The TikZ and Manim Range" =>
%%%
tag := "range"
%%%

This part compares PILean with TikZ, pgfplots, tikz-cd, tkz-euclide and Manim. It lists the
capabilities that a user of these tools looks for in a drawing library. For each capability, it
tells you these things:

* if PILean has the capability, and the names of the declarations that give it
* where to look at it
* which data of the picture are exact.

PILean gives these capabilities as Lean functions and Lean values. PILean does not read the
syntax of TikZ, and it has no importer.

The file {sourceFile}`docs/TIKZ-RANGE.md` is the master copy of the tables. The program
{sourceFile}`tools/range-page.py` writes the tables of this page from that file. The tests of
the manual fail if the tables of the two files are different. They also fail if a name in the
column "PILean" is not a declaration or a module of PILean.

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
* *PILean* is `present`, `partial` or `absent`. After it, the cell gives the declarations or the
  modules that supply the capability, without the namespace `PILean`. The value `partial` has
  one of these meanings: a part of the capability is in the library, the capability is in only
  one kind of picture, or the capability is only on the canvas, which uses floating point. The
  cell then tells what is missing. The value `absent` tells you that no function of the library
  gives the capability. The words "outside the scope" tell you that PILean does not contain the
  capability because of a decision, and the cell gives the reason.
* *Where to look* gives a picture of the folder `examples/`, a test module or a source file. The
  name of a picture has no extension. Some pictures have many cells. For these pictures, the
  table gives the row and the cell, and you count them from the top left. A test module draws the
  capability or examines it. A source file contains the declarations.
* *What is exact* tells which data are exact in the part of the picture that uses the capability,
  and which parts the renderer calculates in floating point.

The last column uses these words:

:::table +header
*
  * Word
  * Meaning
*
  * exact
  * The data are exact. They are coordinates in the field of numbers of the picture (a picture is
    `Picture Rat`, or a picture over an exact field such as `QSqrt d`), lists of marks, and
    incidences.
*
  * decidable
  * Lean decides the property on the exact data. Examples are a count, the cells that are marked,
    the strands that cross, and a point that is on a circle.
*
  * position only
  * This word applies to text. The position where the box of the text is attached is exact. The
    size of the box and the glyphs come from the measure of the text.
*
  * choice only
  * The style, the arrow tip, the pattern or the color role is data. The renderer makes the
    appearance.
*
  * floating
  * The renderer finds the location. Examples are a direction that the field does not contain, a
    position that the length of a curve gives, and an intersection of curves.
*
  * tested only
  * The step comes after the exact data. Examples are the conversion to floating point, the
    layout of a floating-point kind, the rasterizer and the file writers. Tests compare the
    result with reference files and with other programs.
*
  * illustration
  * The part shows an idea and has no exact data.
*
  * none
  * The capability is absent, so there is nothing to say.
:::

One cell can contain two of these words, each for a different part.

These rules apply to each row:

* The drawing is not exact. The drawing includes the point where the border of a node cuts a line,
  the outline of an arrow tip, of a decoration or of a pattern, the shapes of the glyphs, a sampled
  curve between its samples, and colors.
* The border of a node can cut the end of an arrow. This cut is a convention of drawing. The cut
  does not make the part floating.
* A construction can give a point that is not rational. The construction works over all fields.
  The author uses a field that contains the necessary root (`QSqrt d`, the fifth cyclotomic
  integers).
* For the union, the intersection and the difference of paths, the two paths and the operation are
  exact. The picture core calculates the outline of the result. For two disks, tests make sure
  that the outline is correct.
* An angle is an exact fraction of a turn. It is not a number of degrees. A rotation and a bend are
  exact fractions also.

A reference to a node or to a path is a string, for example `"P"`. The type of a path in the
picture core is `Picture.Path`. The floating-point path of the canvas has the name `Outline`.

# What Is outside the Scope
%%%
tag := "range-outside"
%%%

PILean does not contain these capabilities. This is a decision:

1. All work in three dimensions. This includes the `3d` and `perspective` libraries of TikZ, the
   surfaces and the 3D axes of pgfplots, and the 3D scenes, objects and five 3D gallery examples
   of Manim.
2. The layout of a knot from an arbitrary code.
3. Hyperbolic tilings that are exact. PILean draws hyperbolic tilings as illustrations.
4. Contours that ball arithmetic encloses. PILean has no function that draws contours.
5. TikZ syntax, and an importer of TikZ.
6. Readers of other text formats: SVG path data, SVG files, and table files for plots.
7. Blend modes, fadings (opacity masks), and blurred shadows and glows in a vector picture.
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
14. Outputs: PostScript, EPS and DVI. `Scene.toMp4` writes MP4 files, but some players cannot open
    these files.
15. In Manim: easings that use sine, exponential, elastic or circular functions, text in system
    fonts, the `Code` object, `AnimatedBoundary`, `TransformAnimations`, the flash with a stroke
    that becomes thin, sound, and live interaction.
16. In TikZ: relative coordinates with a rotation along the path, references to the nodes of
    other pictures, and the ampersand syntax and other syntax helpers of tikz-cd.
17. Pictures of an arbitrary `Geometry.SimplicialComplex` of Mathlib, and simplicial complexes that
    have a face with more than three vertices.
18. Warps. A warp moves each point of a grid or of a shape through a function. This includes the
    nonlinear transformations of TikZ in a still picture, and `Homotopy`, `PhaseFlow`,
    `ApplyPointwiseFunction`, `ApplyComplexFunction` and the warp of the grid in `OpeningManim`
    in an animation. PILean supports `ApplyMatrix`, which is a linear map.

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
  * PILean
  * Where to look
  * What is exact
*
  * Move-to and line-to
  * Path Specifications, The Move-To and Line-To Operations
  * present: `Picture.Path.moveTo`, `Picture.Path.lineTo`, `Picture.Path.polyline`
  * `examples/picture-range-paths` (row 1, cell 1)
  * exact: every end point
*
  * Horizontal-then-vertical and vertical-then-horizontal line-to
  * Path Specifications, Horizontal and Vertical Lines
  * present: `Picture.Path.hvTo`, `Picture.Path.vhTo`
  * `examples/picture-range-paths` (row 1, cell 2)
  * exact: both ends and the corner
*
  * Cubic curve-to with one or two control points
  * Path Specifications, The Curve-To Operation
  * present: `Picture.Path.quadTo`, `Picture.Path.cubicTo`
  * `examples/picture-range-paths` (row 1, cell 3); `examples/picture-range-paths` (row 1, cell 4)
  * exact: end points and control points, and the point of the curve at a rational parameter
    (arithmetic on the data); the drawn curve: tested only
*
  * Close a path
  * Path Specifications, The Line-To Operation: Straight Lines (the `cycle` target)
  * present: `Picture.Path.close`
  * `examples/picture-range-paths` (row 1, cell 1)
  * exact
*
  * Rectangle
  * Path Specifications, The Rectangle Operation
  * present: `Picture.rect`, `Picture.Path.rect`
  * `examples/picture-range-paths` (row 1, cell 5)
  * exact: the corners
*
  * Rounded corners on any path
  * Path Specifications, Rounding Corners
  * present: `Picture.Elem.rounded`
  * `examples/picture-range-paths` (row 1, cell 6)
  * exact: the corner points and the radius as data; the rounded outline: illustration
*
  * Circle and ellipse
  * Path Specifications, The Circle and Ellipse Operations
  * present: `Picture.circle`, `Picture.disk`, `Picture.ellipse`
  * `examples/picture-range-paths` (row 1, cell 7)
  * exact: the center and a point of the circle, or the center and the ends of the two axes
*
  * Circular arc by angles
  * Path Specifications, The Arc Operation
  * present: `Picture.Path.arcTo`, `Picture.Path.arcBy`
  * `examples/picture-range-paths` (row 2, cell 1); `examples/picture-range-paths` (row 2, cell 2)
  * exact: center and end points when the end is given by a point; by a sweep: exact when the field
    holds the turn, else floating
*
  * Elliptical arc
  * Path Specifications, The Arc Operation
  * present: `Picture.Path.conicTo`
  * `examples/picture-range-paths` (row 2, cell 3)
  * exact: the conic and the two end points
*
  * Grid of lines
  * Path Specifications, The Grid Operation
  * present: `Picture.grid`
  * `examples/picture-range-paths` (row 1, cell 8)
  * exact: every line
*
  * Parabola through points
  * Path Specifications, The Parabola Operation
  * present: `Picture.Path.quadTo`, `Picture.Path.conicTo`
  * `examples/picture-range-paths` (row 1, cell 4)
  * exact: the control points
*
  * Sine and cosine quarter curves
  * Path Specifications, The Sine and Cosine Operation
  * partial: `Picture.sampledFloat`, `Picture.curve`; a curve through sampled points; there is no
    path operation of its own
  * `PILean/Axes/Sample.lean`; `PILean/Axes/Series.lean`
  * illustration: the curve; exact: its end points
*
  * Path from SVG path data
  * Path Specifications, The SVG Operation; SVG-Path Library
  * absent; outside the scope: no importer of a text syntax
  * none
  * none
*
  * Plot of points or of a function inside a path
  * Path Specifications, The Plot Operation; Plots of Functions
  * present: `Picture.curve`, `Picture.samples`, `Picture.sampledFloat`
  * `PILean/Axes/Series.lean`; `PILean/Axes/Sample.lean`
  * exact: the values on a rational grid; nothing between two samples
*
  * Curved `to` path with out and in angles, bend, looseness
  * Path Specifications, The To Path Operation; To Path Library
  * present: `Picture.Path.outInTo`, `Picture.Path.bendTo`, `Picture.Path.curved`; the directions
    are fractions of a turn, not degrees
  * `examples/picture-range-paths` (row 2, cell 4); `examples/picture-range-paths` (row 2, cell 5)
  * exact: end points and the bend; control points from out and in directions: exact when the field
    holds the turns, else floating
*
  * Loops at a node
  * To Path Library, Loops
  * present: `Picture.loop`
  * `PILeanTest/PanelGraphs.lean`
  * exact: the node and the loop's side; position only for the loop's size
*
  * Repeated parts (`foreach`)
  * Repeating Things: Foreach
  * present: `Picture.scope`; Lean's own `List.map` and `for` make the elements
  * `examples/picture-range-paths` (row 2, cell 6)
  * exact (the list is a Lean value)
*
  * Local computation in a path (`let`)
  * Path Specifications, The Let Operation
  * present: `Picture.Path.segs`; Lean's own `let` in the function that makes the path
  * `examples/picture-triangle`
  * exact
*
  * Mathematical expressions in coordinates and options
  * Mathematical and Object-Oriented Engines; Math Library; Floating Point Unit Library; Fixed Point
    Arithmetic Library
  * present: `Picture.Scalar`; Lean's arithmetic on the field of the picture
  * `examples/picture-triangle`
  * exact for arithmetic in the field of the picture
*
  * Reusable small pictures (`pic`)
  * Pics: Small Pictures on Paths
  * present: `Picture.scope`, `Picture.pics`
  * `examples/picture-rosette`
  * exact: the scope's elements under its transform
*
  * Named paths and named coordinates
  * Specifying Coordinates, Named Coordinates; Intersections Library
  * present: `Picture.Elem.named`, `Picture.coord`
  * `examples/picture-range-nodes` (row 3, cell 2); `examples/picture-lens`
  * exact: the named point or path
*
  * Bounding box of control hull and tight bounds
  * Actions on Paths, Establishing a Bounding Box (`bbox` library)
  * present: `Outline.controlBounds`, `Outline.bounds`
  * `PILeanTest/PictureRender.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Stroke with color, width, cap and join
  * Actions on Paths, Drawing a Path
  * present: `Picture.Elem.stroke`, `Picture.Elem.width`, `Picture.Elem.cap`, `Picture.Elem.join`
  * `examples/picture-range-paths` (row 3, cell 1)
  * choice only
*
  * Miter limit
  * Actions on Paths, Graphic Parameters: Line Width, Line Cap, and Line Join
  * present: `Picture.StyleDelta.miterLimit`
  * `examples/picture-range-paths` (row 3, cell 1)
  * choice only
*
  * Dash pattern and dash phase
  * Actions on Paths, Graphic Parameters: Dash Pattern
  * present: `Picture.Elem.dash`, `Picture.Dash.pattern`
  * `examples/picture-range-paths` (row 3, cell 2)
  * choice only
*
  * Named line styles (thin, thick, dashed, dotted, densely and loosely variants)
  * Actions on Paths, Graphic Parameters
  * partial: `Picture.Elem.thin`, `Picture.Elem.thick`, `Picture.Elem.dashed`,
    `Picture.Elem.dotted`; there are no names for the densely and loosely spaced dashes
  * `PILean/Picture/Build.lean`
  * choice only
*
  * Double line
  * Actions on Paths, Graphic Parameters: Double Lines and Bordered Lines
  * present: `Picture.Elem.double`
  * `examples/picture-range-paths` (row 3, cell 3)
  * choice only
*
  * Fill with a color
  * Actions on Paths, Filling a Path
  * present: `Picture.fill`, `Picture.Elem.paint`, `Picture.Elem.tint`
  * `examples/picture-range-paths` (row 3, cell 4); `examples/picture-range-fills` (third row)
  * choice only for the color; exact: the filled path
*
  * Fill rules nonzero and even-odd
  * Actions on Paths, Graphic Parameters: Interior Rules
  * present: `Picture.Elem.evenOdd`, `Picture.FillRule`
  * `examples/picture-range-paths` (row 3, cell 5)
  * choice only for the rule; exact: the path
*
  * Fill and stroke in one action, with separate colors and opacities
  * Actions on Paths, Drawing and Filling
  * present: `Picture.Elem.paint`, `Picture.Elem.stroke`, `Picture.Elem.fillOpacity`,
    `Picture.Elem.strokeOpacity`
  * `examples/picture-range-paths` (row 3, cell 4)
  * choice only
*
  * Pattern fill
  * Actions on Paths, Graphic Parameters: Fill Pattern
  * present: `Picture.Elem.pattern`, `Picture.Pattern`
  * `examples/picture-range-fills` (bottom row)
  * choice only
*
  * Fill a path with a picture (`path picture`)
  * Actions on Paths, Generalized Filling: Using Arbitrary Pictures to Fill a Path
  * present: `Picture.Elem.clip`, `Picture.scope`
  * `examples/picture-range-paths` (row 3, cell 6)
  * exact: the clip path and the elements of the scope; what stays visible: illustration
*
  * Shade (gradient fill)
  * Actions on Paths, Shading a Path
  * present: `Picture.Elem.shade`, `Picture.Shading`
  * `examples/picture-range-fills` (third row)
  * choice only
*
  * Use a path as a clip
  * Actions on Paths, Clipping and Fading (Soft Clipping)
  * present: `Picture.Elem.clip`, `Picture.Elem.clipWith`
  * `examples/picture-range-paths` (row 3, cell 6); `examples/picture-parabola`
  * exact: the clip path; what stays visible: illustration
*
  * Set the bounding box by hand
  * Actions on Paths, Establishing a Bounding Box
  * present: `Picture.view`, `Picture.unit`
  * `PILeanTest/PictureRender.lean`
  * exact: the box as data
*
  * View box: a region of the world mapped to a rectangle of the page
  * Views Library; basic layer, Canvas Transformations: Establishing View Boxes
  * present: `Picture.view`, `Scene.cameraTo`
  * `PILeanTest/PictureRender.lean`
  * exact: the view box as data; the page scale: tested only
*
  * Actions before and after the main action
  * Actions on Paths, Doing Multiple Actions on a Path
  * present: `Picture.draw`, `Picture.fill`; two elements can share one path value
  * `examples/picture-range-paths` (row 3, cell 8)
  * exact: both elements name the same path
*
  * Arrow tips on a path
  * Actions on Paths, Adding Arrow Tips to a Path
  * present: `Picture.arrow`, `Picture.Elem.tips`, `Picture.Tip`
  * `examples/picture-range-tips`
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
  * PILean
  * Where to look
  * What is exact
*
  * Cartesian coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * present: `Picture.Coord.pt`
  * `examples/picture-triangle`
  * exact in the field of the picture
*
  * Polar coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * present: `Picture.Coord.polar`
  * `examples/picture-range-paths` (row 2, cell 6)
  * exact when the field of the picture holds the direction of the turn; else floating
*
  * Units and scaling of the x and y vectors
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems
  * present: `Picture.unit`, `Picture.width`
  * `PILeanTest/PictureRender.lean`
  * exact: world coordinates; the page scale: tested only
*
  * Three-dimensional coordinates
  * Specifying Coordinates, Canvas, XYZ, and Polar Coordinate Systems; Three Dimensional Drawing
    Library
  * absent; outside the scope: no 3D
  * none
  * none
*
  * Barycentric coordinates
  * Specifying Coordinates, Barycentric Systems
  * present: `Picture.Geo.barycentric`
  * `PILean/Euclid/Line.lean`
  * exact in any field
*
  * Node anchor as a coordinate
  * Specifying Coordinates, Node Coordinate System; Nodes and Edges, Connecting Nodes: Using Nodes
    as Coordinates
  * present: `Picture.Coord.anchor`, `Picture.Anchor`
  * `examples/picture-range-nodes` (row 1, cell 2)
  * position only (a cut at the node's border is not exact, and it does not make the part floating)
*
  * Point on a node's border at an angle
  * Specifying Coordinates, Node Coordinate System
  * partial: `Picture.Anchor.angle`, `Picture.Coord.border`; for a node shape with a round or a
    rectangular outline; the direction is a fraction of a turn
  * `examples/picture-range-nodes` (row 1, cell 3)
  * position only; the direction is an exact fraction of a turn
*
  * Tangent coordinate system
  * Specifying Coordinates, Tangent Coordinate Systems
  * present: `Picture.Geo.tangents`, `Picture.Geo.tangentAt`; functions on points, not a kind of
    coordinate
  * `PILean/Euclid/Circle.lean`
  * exact in a field that holds the needed square root; else there is no exact value
*
  * Perpendicular combination of two coordinates
  * Specifying Coordinates, Coordinates at Intersections: Intersections of Perpendicular Lines
  * present: `Picture.Coord.corner`
  * `examples/picture-range-paths` (row 2, cell 8)
  * exact
*
  * Intersection of two lines as a coordinate
  * Specifying Coordinates, Coordinates at Intersections
  * present: `Picture.Coord.lineMeet`, `Picture.Coord.meet`
  * `examples/picture-range-paths` (row 2, cell 7)
  * exact in any field
*
  * Relative coordinate that moves the current point
  * Specifying Coordinates, Relative and Incremental Coordinates
  * partial: `Picture.Coord.shift`; relative to a written or named coordinate, not to the current
    point of a path
  * `PILean/Picture/Basic.lean`
  * exact
*
  * Relative coordinate that does not move the current point
  * Specifying Coordinates, Relative and Incremental Coordinates
  * present: `Picture.Coord.shift`, `Picture.Coord.nudge`
  * `examples/picture-range-paths` (row 3, cell 7)
  * exact
*
  * Relative coordinates with rotation along the path
  * Specifying Coordinates, Rotational Relative Coordinates
  * absent; outside the scope: a Lean function computes the points of a path that turns
  * none
  * none
*
  * Coordinate transformed by the current scope
  * Transformations
  * present: `Picture.Elem.xform`, `Picture.Xform`
  * `examples/picture-range-paths` (row 4, cell 1)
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
  * PILean
  * Where to look
  * What is exact
*
  * Sums, differences and scalar multiples of coordinates
  * Calc Library, Coordinate Calculations
  * present: `Picture.Coord.pt`; Lean's arithmetic on the points
  * `examples/picture-range-paths` (row 2, cell 7)
  * exact
*
  * Point partway between two points
  * Calc Library, The Syntax of Partway Modifiers
  * present: `Picture.Coord.between`, `Picture.Coord.mid`
  * `examples/picture-range-paths` (row 2, cell 7)
  * exact
*
  * Partway point with a rotation about the first point
  * Calc Library, The Syntax of Partway Modifiers
  * present: `Picture.Geo.rotate?`, `Picture.Geo.between`
  * `PILean/Picture/Geometry.lean`
  * exact when the field holds the turn; else floating
*
  * Point at a given distance along a line
  * Calc Library, The Syntax of Distance Modifiers
  * present: `Picture.Geo.atDistance?`
  * `PILean/Euclid/Line.lean`
  * exact in a field that holds the length; else there is no exact value
*
  * Projection of a point on a line
  * Calc Library, The Syntax of Projection Modifiers
  * present: `Picture.Coord.foot`, `Picture.Geo.foot`
  * `PILean/Picture/Basic.lean`; `PILean/Picture/Geometry.lean`
  * exact in any field
*
  * Length of a vector and angle of a direction in a computation
  * Calc Library; Math library
  * partial: `Picture.Geo.lengthProduct?`, `Picture.Geo.Line.distSq`, `Picture.cosineSq`; exact
    squares and products of lengths; there is no function that gives a length or an angle as a
    number
  * `PILean/Euclid/Line.lean`; `PILean/Euclid/Draw.lean`
  * exact: the squared length; the length: exact in a field with the root, else there is no exact
    value; the angle as a number: illustration
:::

## Nodes
%%%
tag := "range-table-1-1-5-nodes"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Text node at a point
  * Nodes and Edges, Nodes and Their Shapes
  * present: `Picture.node`
  * `examples/picture-range-nodes` (row 1, cell 1)
  * position only
*
  * Node text typeset as LaTeX mathematics
  * Nodes and Edges, The Node Text
  * present: `Picture.node`, `Text.TeX.engine`
  * `PILeanTest/TeX.lean`
  * position only: the anchor and facts true for all measures; the glyphs: illustration
*
  * Single-stroke lettering as an alternative text style
  * not in TikZ (PILean's own)
  * present: `Text.Lettering`
  * `PILean/Text/Lettering.lean`
  * position only
*
  * Font size, weight and shape of node text
  * Nodes and Edges, Text Parameters: Font
  * partial: `Picture.Elem.textSize`; weight and shape are commands of the text (`\textbf`,
    `\textit`)
  * `PILean/Picture/Build.lean`
  * choice only
*
  * Text color and text opacity
  * Nodes and Edges, Text Parameters: Color and Opacity
  * present: `Picture.Elem.textInk`, `Picture.StyleDelta.textOpacity`
  * `examples/picture-range-nodes` (row 1, cell 5)
  * choice only
*
  * Text width, alignment and line breaks in a node
  * Nodes and Edges, Text Parameters: Alignment and Width for Multi-Line Text
  * present: `Picture.Elem.textWidth`, `Picture.TextAlign`
  * `PILean/Picture/Build.lean`; `PILean/Picture/Style.lean`
  * position only
*
  * Text height and depth set by hand, so that the baselines of nodes agree
  * Nodes and Edges, Text Parameters: Height and Depth of Text
  * partial: `Picture.Anchor.base`, `Picture.Anchor.baseWest`; nodes can stand on one baseline;
    there is no height or depth set by hand
  * `PILean/Picture/Basic.lean`
  * position only
*
  * Minimum width and height, inner and outer separation
  * Nodes and Edges, Common Options: Separations, Margins, Padding and Border Rotation
  * present: `Picture.Elem.minSize`, `Picture.Elem.innerSep`, `Picture.Elem.outerSep`
  * `examples/picture-range-nodes` (row 1, cell 6)
  * exact: the separations as data; position only for the box
*
  * Shapes rectangle, circle, ellipse and coordinate
  * Nodes and Edges, Predefined Shapes
  * present: `Picture.Elem.shape`, `Picture.NodeShape`, `Picture.coord`
  * `examples/picture-range-fills` (second row)
  * position only; choice only for the shape
*
  * Compass anchors, center, base and mid anchors
  * Nodes and Edges, Positioning Nodes Using Anchors
  * present: `Picture.Anchor`
  * `examples/picture-range-nodes` (row 1, cell 2)
  * position only
*
  * Anchor at any angle of the border
  * Nodes and Edges, Predefined Shapes
  * partial: `Picture.Anchor.angle`; for a node shape with a round or a rectangular outline
  * `examples/picture-range-nodes` (row 1, cell 3)
  * position only
*
  * Node placed with an anchor at a point, with shifts
  * Nodes and Edges, Positioning Nodes: Basic Placement Options
  * present: `Picture.Elem.placedAt`, `Picture.Elem.shift`, `Picture.Coord.nudge`
  * `examples/picture-range-nodes` (row 1, cell 4)
  * position only
*
  * Node on a path at a fraction of it (`pos`, `midway`, `near start`)
  * Nodes and Edges, Placing Nodes on a Line or Curve Explicitly; Placing Nodes on a Line or Curve
    Implicitly
  * present: `Picture.Elem.label`, `Picture.Label.pos`
  * `examples/picture-range-nodes` (row 2, cell 1)
  * exact on a line segment at a rational fraction; on a curve by its length: floating
*
  * Sloped label that follows the path
  * Nodes and Edges, Placing Nodes on a Line or Curve Explicitly
  * present: `Picture.Label.sloped`
  * `examples/picture-range-nodes` (row 2, cell 2)
  * illustration: the rotation; position only for the anchor
*
  * Label and pin attached to a node
  * Nodes and Edges, The Label and Pin Options
  * present: `Picture.Elem.label`, `Picture.Elem.pin`
  * `examples/picture-range-nodes` (row 2, cell 3); `examples/picture-automaton`
  * position only
*
  * Quotes syntax for labels
  * Nodes and Edges, The Quotes Syntax (`quotes` library)
  * absent; a label is a value (`Picture.Label`), and there is no syntax for it
  * none
  * none
*
  * Multipart nodes
  * Nodes and Edges, Multi-Part Nodes; Shape Library, Shapes with Multiple Text Parts
  * absent
  * none
  * none
*
  * Node scaling and rotation with the scope (`transform shape`)
  * Nodes and Edges, Transformations
  * absent; a node is upright: the transformation of its scope moves its center and does not turn or
    scale its box
  * none
  * none
*
  * Nodes drawn late and referenced from other pictures
  * Nodes and Edges, Referencing Nodes Outside the Current Picture; Late Code and Late Options
  * absent; outside the scope: a picture is one value; pages place pictures
  * none
  * none
*
  * Automatic label placement that avoids overlaps
  * not in TikZ (PILean's own)
  * present: `Plane.Placement.auto`, `Plane.Check`
  * `PILean/Plane/Basic.lean`; `PILean/Plane/Check.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Place a node above, below, left or right of another by a distance
  * Nodes and Edges, Advanced Placement Options (`positioning` library)
  * present: `Picture.Elem.aboveOf`, `Picture.Elem.belowOf`, `Picture.Elem.leftOf`,
    `Picture.Elem.rightOf`
  * `examples/picture-range-nodes` (row 2, cell 4)
  * position only
*
  * Node distance measured between borders or between centers
  * Nodes and Edges, Advanced Placement Options (`on grid`)
  * present: `Picture.Coord.nudge`, `Picture.Elem.rightOf`
  * `examples/picture-range-nodes` (row 2, cell 4); `examples/picture-range-nodes` (row 2, cell 5)
  * exact with centers on a grid; position only between borders
*
  * Diagonal placement (above left and so on)
  * Nodes and Edges, Advanced Placement Options
  * present: `Picture.Elem.beside`, `Picture.Side`
  * `examples/picture-range-nodes` (row 2, cell 4)
  * position only
*
  * Box that fits a set of nodes or points
  * Fitting Library; Nodes and Edges, Fitting Nodes to a Set of Coordinates
  * present: `Picture.fit`
  * `examples/picture-range-nodes` (row 2, cell 6); `examples/picture-automaton`
  * position only: the box holds the fitted boxes for every measure
*
  * Fit as a circle or other shape
  * Fitting Library
  * partial: `Picture.fit`, `Picture.Elem.shape`; the frame is a rectangle that the style can
    change; there is no circle that is computed to hold the nodes
  * `PILean/Picture/Build.lean`
  * position only
*
  * Matrix of nodes in rows and columns
  * Matrices and Alignment; Matrix Library
  * present: `Logic.matrix`, `Logic.table`, `Logic.blocks`
  * `examples/picture-logic-matrices`; `examples/picture-logic-block-matrix`
  * exact: row and column of every cell; position only for cell boxes
*
  * Row and column separation, cell alignment by anchor
  * Matrices and Alignment, Setting and Adjusting Column and Row Spacing
  * present: `Logic.Table.colSep`, `Logic.Table.rowSep`, `Logic.Table.aligned`
  * `examples/picture-logic-matrices`
  * choice only for the separations; position only
*
  * Matrix delimiters
  * Matrix Library, Delimiters
  * present: `Logic.Delim`, `Logic.matrix`
  * `PILean/Logic/Table.lean`
  * position only
*
  * Chains of nodes with joins
  * Chains; Nodes and Edges, Advanced Arrangements of Nodes
  * absent; nodes and arrows are placed and drawn one by one
  * none
  * none
:::

## Arrow Tips (`arrows.meta`)
%%%
tag := "range-table-1-1-7-arrow-tips-arrows-meta"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Tip at the start, the end, or both
  * Arrows, Where and When Arrow Tips Are Placed
  * present: `Picture.Elem.tips`
  * `examples/picture-range-nodes` (row 3, cell 3)
  * exact: which end has which tip, and the authored end point (a cut at a node's border is not
    exact); choice only for the look
*
  * Barbed tips: Straight Barb, Arc Barb, Tee Barb, Bar, Bracket, Parenthesis, Hooks
  * Arrows, Reference: Arrow Tips, Barbed Arrow Tips
  * present: `Picture.TipKind.straightBarb`, `Picture.TipKind.arcBarb`, `Picture.TipKind.teeBarb`,
    `Picture.TipKind.bar`, `Picture.TipKind.bracket`, `Picture.TipKind.parenthesis`,
    `Picture.TipKind.hooks`
  * `examples/picture-range-tips` (bottom row)
  * choice only
*
  * Mathematical tips: Computer Modern Rightarrow, Classical TikZ Rightarrow, To, Implies
  * Arrows, Reference: Arrow Tips, Mathematical Barbed Arrow Tips
  * present: `Picture.TipKind.cmRightarrow`, `Picture.TipKind.classical`, `Picture.TipKind.to`,
    `Picture.TipKind.implies`
  * `examples/picture-range-tips` (second row from the bottom)
  * choice only
*
  * Geometric tips: Stealth, Latex, Triangle, Kite, Square, Circle, Diamond, Ellipse, Rectangle,
    Turned Square, round variants
  * Arrows, Reference: Arrow Tips, Geometric Arrow Tips
  * present: `Picture.TipKind.stealth`, `Picture.TipKind.latex`, `Picture.TipKind.triangle`,
    `Picture.TipKind.kite`, `Picture.TipKind.square`, `Picture.TipKind.circle`,
    `Picture.TipKind.diamond`, `Picture.TipKind.ellipse`, `Picture.TipKind.rectangle`,
    `Picture.TipKind.turnedSquare`
  * `examples/picture-range-tips` (second and third rows from the bottom)
  * choice only
*
  * Cap tips: Butt Cap, Round Cap, Triangle Cap, Fast Round, Fast Triangle
  * Arrows, Reference: Arrow Tips, Caps
  * present: `Picture.TipKind.buttCap`, `Picture.TipKind.roundCap`, `Picture.TipKind.triangleCap`,
    `Picture.TipKind.fastRound`, `Picture.TipKind.fastTriangle`
  * `examples/picture-range-tips` (fourth row from the bottom)
  * choice only
*
  * Rays tip
  * Arrows, Reference: Arrow Tips, Special Arrow Tips
  * present: `Picture.TipKind.rays`
  * `examples/picture-range-tips` (fourth row from the bottom, last)
  * choice only
*
  * Tip size: length, width, inset, scale
  * Arrows, Arrow Keys: Size and Scaling
  * present: `Picture.Tip.length`, `Picture.Tip.width`, `Picture.Tip.inset`, `Picture.Tip.scale`
  * `examples/picture-range-tips` (top row, the wide line); `PILeanTest/PictureRender.lean`
  * choice only
*
  * Tip shape options: open, fill, color, line width, round, sharp, slant, arc angle
  * Arrows, Arrow Keys: Coloring, Line Styling, Slanting, Arc Angles
  * present: `Picture.Tip.hollow`, `Picture.Tip.fill`, `Picture.Tip.ink`, `Picture.Tip.lineWidth`,
    `Picture.Tip.round`, `Picture.Tip.slant`, `Picture.Tip.arc`
  * `examples/picture-range-tips` (top row: hollow)
  * choice only
*
  * Reversed, harpoon (half) and swapped tips
  * Arrows, Arrow Keys: Reversing, Halving, Swapping
  * present: `Picture.Tip.reversed`, `Picture.Tip.half`, `Picture.Tip.swapped`
  * `examples/picture-range-tips` (top row, the last two)
  * choice only
*
  * Several tips in a row with separation
  * Arrows, Arrow Tip Specifications: Syntax
  * present: `Picture.Elem.tips`, `Picture.Tip.sep`
  * `examples/picture-range-tips` (top row, first)
  * exact: the number and order of the tips, as data
*
  * Tip in the middle of a path
  * Decoration Library, Markings (the usual idiom)
  * present: `Picture.Marking.tip`, `Picture.DecorationKind.markings`
  * `examples/picture-range-nodes` (row 3, cell 4)
  * exact: the position on a line at a rational fraction; on a curve by its length: floating; the
    outline of the tip: not exact
*
  * Tips that bend with a curved path (`bend`, `flex`)
  * Arrows, Arrow Keys: Bending and Flexing
  * partial: `Picture.TipFit`; `Picture.TipFit.flex` turns the tip to the path;
    `Picture.TipFit.bend` is drawn in the same way, so the outline of a tip does not bend
  * `examples/picture-range-tips` (top row, second: a tip on an arc)
  * choice only
*
  * Shortening a path at its ends
  * Arrows, Arrow Tip Specifications: Specifying Paddings; the `shorten` keys
  * present: `Picture.Elem.shorten`, `Picture.Elem.trim`
  * `examples/picture-range-nodes` (row 3, cell 3)
  * exact: the trim length as data; a cut at a node's border: not exact, and the part stays exact
:::

## Styles, Keys, Scopes
%%%
tag := "range-table-1-1-8-styles-keys-scopes"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Named styles
  * Hierarchical Structures, Using Styles to Manage How Pictures Look
  * present: `Picture.styles`, `Picture.Elem.use`, `Picture.StyleDelta`
  * `PILean/Picture/Basic.lean`; `PILean/Picture/Build.lean`
  * choice only: the style's name is data; its values are not exact
*
  * Styles with parameters
  * Hierarchical Structures, Using Styles to Manage How Pictures Look
  * present: `Picture.StyleDelta`; a Lean function that returns a style
  * `PILean/Picture/Style.lean`
  * choice only
*
  * Scope with options inherited by its content
  * Hierarchical Structures, Using Scopes to Structure a Picture
  * present: `Picture.scope`, `Picture.Elem.style`
  * `examples/picture-range-nodes` (row 3, cell 1); `examples/picture-rosette`
  * exact: which elements the scope holds; choice only: the resolved style of each element is data
    that the total `resolve` computes
*
  * Baseline of a picture, for a picture in a line of text
  * Hierarchical Structures, Creating a Picture (`baseline`)
  * present: `Picture.baseline`
  * `PILeanTest/PictureRender.lean`
  * position only
*
  * Styles for every node, every path, every edge
  * Nodes and Edges, Common Options
  * present: `Picture.Elem.nodeStyle`, `Picture.Elem.pathStyle`, `Picture.Elem.mapStyle`
  * `examples/picture-range-nodes` (row 3, cell 1)
  * choice only
*
  * Light and dark from one picture
  * not in TikZ (PILean's own)
  * present: `Picture.Theme.light`, `Picture.Theme.dark`, `Picture.Role`
  * `PILean/Picture/Theme.lean`; `PILean/Picture/Style.lean`
  * choice only: roles are data; color values are not exact
*
  * Colors by name, mixtures, and color models
  * Actions on Paths, Specifying a Color; xcolor
  * present: `Color`, `Picture.Ink.mix`, `Picture.Role`
  * `PILean/Color.lean`; `PILean/Picture/Style.lean`
  * choice only
*
  * Key handlers and key trees (`pgfkeys`)
  * Key Management
  * absent; styles and options are Lean structures with defaults
  * none
  * none
:::

## Transformations
%%%
tag := "range-table-1-1-9-transformations"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Shift
  * Transformations, Coordinate Transformations
  * present: `Picture.Elem.shift`
  * `examples/picture-range-paths` (row 4, cell 1)
  * exact
*
  * Scale, separate x and y scale
  * Transformations, Coordinate Transformations
  * present: `Picture.Elem.scale`, `Picture.Elem.scaleXY`
  * `examples/picture-range-paths` (row 4, cell 2)
  * exact
*
  * Rotate about the origin or about a point
  * Transformations, Coordinate Transformations
  * present: `Picture.Elem.rotate`
  * `examples/picture-range-paths` (row 4, cell 3)
  * exact for a turn that the field of the picture holds (quarter turns over the rationals, eighth
    turns over `QSqrt 2`, twelfth turns over `QSqrt 3`, fifth turns over the fifth cyclotomic
    integers, every multiple of the turn `1 / m` over `RealCyc m` when 4 divides `m`); else floating
*
  * Slant and general matrix (`cm`)
  * Transformations, Coordinate Transformations
  * present: `Picture.Elem.matrix`
  * `examples/picture-range-paths` (row 4, cell 4)
  * exact
*
  * Reflection
  * Transformations (by a negative scale); tkz-euclide
  * present: `Picture.Elem.reflect`, `Picture.Elem.mirror`
  * `examples/picture-range-paths` (row 4, cell 5)
  * exact
*
  * Transformations that do not scale line widths and text
  * Transformations, The Different Coordinate Systems
  * present: `Picture.Elem.xform`; lengths of the page are not scaled
  * `examples/picture-range-paths` (row 4, cell 2)
  * tested only
*
  * Canvas transformation that scales everything
  * Transformations, Canvas Transformations
  * present: `Picture.scaleLengths`
  * `PILeanTest/PictureRender.lean`
  * tested only
*
  * Nonlinear transformations
  * basic layer, Coordinate, Canvas, and Nonlinear Transformations: Nonlinear Transformations
  * absent; outside the scope: no warps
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
  * PILean
  * Where to look
  * What is exact
*
  * Clip a scope to a path
  * Actions on Paths, Clipping and Fading (Soft Clipping)
  * present: `Picture.Elem.clip`
  * `examples/picture-range-paths` (row 3, cell 6)
  * exact: the clip path; what stays visible: illustration
*
  * Inverse clip
  * Actions on Paths (the even-odd idiom)
  * present: `Picture.Elem.clipOut`
  * `PILeanTest/PictureRender.lean`
  * exact: the clip path
*
  * Union, intersection and difference of two paths, as a path
  * not in TikZ (done there with clips and fill rules; PILean's own)
  * present: `Picture.Path.op`, `Picture.BoolOp`
  * `examples/picture-range-fills` (top row); `examples/picture-lens`
  * exact: the operands and the operation; the outline of the result: computed and tested for two
    disks, else illustration
*
  * Stroke and fill opacity
  * Transparency, Specifying a Uniform Opacity
  * present: `Picture.Elem.strokeOpacity`, `Picture.Elem.fillOpacity`, `Picture.Elem.opacity`
  * `examples/picture-range-paths` (row 3, cell 4)
  * choice only
*
  * Transparency group (a group fades as one)
  * Transparency, Transparency Groups
  * present: `Picture.Elem.groupOpacity`
  * `examples/picture-range-paths` (row 4, cell 8)
  * choice only
*
  * Blend modes
  * Transparency, Blend Modes
  * absent; outside the scope: the result depends on the page color, so one file cannot serve light
    and dark; an overlap is drawn as a true intersection region
  * none
  * none
*
  * Fadings (opacity masks)
  * Transparency, Fadings; Fading Library
  * absent; outside the scope: needs masks in three writers; rare in mathematical pictures
  * none
  * none
*
  * Drawing order by layers (background, main, foreground)
  * basic layer, Layered Graphics; Background Library
  * present: `Picture.Elem.onLayer`, `Picture.Layer`
  * `examples/picture-range-paths` (row 4, cell 7); `examples/picture-rosette`
  * exact: the layer of each element as data
*
  * Background rectangle, grid or frame behind a picture
  * Background Library; Hierarchical Structures, Adding a Background
  * present: `Picture.frame`, `Picture.grid`, `Picture.Elem.onLayer`
  * `PILeanTest/PictureRender.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Zigzag, straight zigzag and saw
  * Decoration Library, Path Morphing Decorations
  * present: `Picture.DecorationKind.zigzag`, `Picture.DecorationKind.straightZigzag`,
    `Picture.DecorationKind.saw`
  * `examples/picture-range-decorations` (bottom row)
  * exact: the base path and the parameters; the generated outline: illustration
*
  * Snake and coil
  * Decoration Library, Path Morphing Decorations
  * present: `Picture.DecorationKind.snake`, `Picture.DecorationKind.coil`
  * `examples/picture-range-decorations` (bottom row, and the top row on curves)
  * exact: base path and parameters; outline: illustration
*
  * Bumps and bent
  * Decoration Library, Path Morphing Decorations
  * present: `Picture.DecorationKind.bumps`, `Picture.DecorationKind.bent`
  * `examples/picture-range-decorations` (bottom row, last; second row, first)
  * exact: base path and parameters; outline: illustration
*
  * Random steps
  * Decoration Library, Path Morphing Decorations
  * absent; outside the scope: a picture has no randomness
  * none
  * none
*
  * Brace
  * Decoration Library, Path Replacing Decorations
  * present: `Picture.brace`, `Picture.DecorationKind.brace`
  * `examples/picture-range-decorations` (second row); `examples/picture-parabola`
  * exact: the two ends and the side; outline: illustration
*
  * Ticks along a path
  * Decoration Library, Path Replacing Decorations
  * present: `Picture.DecorationKind.ticks`
  * `examples/picture-range-decorations` (second row)
  * exact on a line at rational positions
*
  * Border (hatched side of a line)
  * Decoration Library, Path Replacing Decorations
  * present: `Picture.DecorationKind.border`
  * `examples/picture-range-decorations` (second row)
  * exact: base path; outline: illustration
*
  * Waves and expanding waves
  * Decoration Library, Path Replacing Decorations
  * present: `Picture.DecorationKind.waves`, `Picture.DecorationKind.expandingWaves`
  * `examples/picture-range-decorations` (second and third rows)
  * exact: base path; outline: illustration
*
  * Marks at positions along a path (arrows, nodes, small pictures)
  * Decoration Library, Marking Decorations: Arbitrary Markings, Arrow Tip Markings
  * present: `Picture.DecorationKind.markings`, `Picture.Marking`
  * `examples/picture-range-decorations` (third row); `examples/picture-range-nodes` (row 3, cell 4)
  * exact on a line at a rational fraction; on a curve by its length: floating
*
  * Shapes along a path: crosses, triangles, any shape
  * Decoration Library, Marking Decorations: Shape Background Markings
  * present: `Picture.DecorationKind.crosses`, `Picture.DecorationKind.triangles`,
    `Picture.DecorationKind.shapes`
  * `examples/picture-range-decorations` (second row: crosses; third row: triangles, circles)
  * exact: base path and count; outline: illustration
*
  * Footprints
  * Decoration Library, Marking Decorations: Footprint Markings
  * absent; outside the scope: a pictogram, not mathematics
  * none
  * none
*
  * Text along a path
  * Decoration Library, Text Decorations
  * present: `Picture.DecorationKind.text`
  * `PILean/Picture/Style.lean`
  * illustration: glyph positions; exact: the base path
*
  * Text effects along a path
  * Decoration Library, Text Decorations
  * absent; outside the scope: per-character effects are typography, not mathematics
  * none
  * none
*
  * Fractal decorations: Koch curve of type 1 and of type 2, Koch snowflake, Cantor set
  * Decoration Library, Fractal Decorations
  * absent; a list of points that a Lean function computes can be drawn with `Picture.polyline`
  * none
  * none
*
  * Decoration of a part of a path, with pre and post lengths
  * Decorated Paths, Decorating a Subpath Using the Decorate Path Command; Adjusting Decorations:
    Starting and Ending Decorations Early or Late
  * present: `Picture.Decoration.pre`, `Picture.Decoration.post`
  * `examples/picture-range-decorations` (top row, first: a snake between two ends that are not
    decorated)
  * exact: the lengths as data
*
  * The plain decorations `lineto`, `curveto` and `moveto`, used as parts of other decorations
  * Decoration Library, Path Morphing Decorations; Path Replacing Decorations
  * present: `Picture.draw`; a path without a decoration
  * `PILean/Picture/Build.lean`
  * exact: the path
*
  * Path construction shown part by part (`show path construction`)
  * Decoration Library, Path Replacing Decorations
  * present: `Picture.Path.segs`; the segments of a path are a Lean value
  * `PILean/Picture/Basic.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Line patterns: horizontal, vertical, north east, north west, grid, crosshatch
  * Pattern Library, Form-Only Patterns
  * present: `Picture.Elem.hatch`, `Picture.Pattern.lines`, `Picture.Pattern.grid`
  * `examples/picture-range-fills` (bottom row)
  * choice only
*
  * Dot and star patterns, bricks, checkerboard
  * Pattern Library, Form-Only and Inherently Colored Patterns
  * present: `Picture.Pattern.dots`, `Picture.Pattern.stars`, `Picture.Pattern.bricks`,
    `Picture.Pattern.checkerboard`
  * `examples/picture-range-fills` (bottom row)
  * choice only
*
  * Patterns with parameters (distance, angle, line width)
  * Pattern Library, User-Defined Patterns (`patterns.meta`: `Lines`, `Hatch`, `Dots`, `Stars`)
  * present: `Picture.Pattern.lines`, `Picture.Density`
  * `examples/picture-range-fills` (bottom row); `PILeanTest/PictureRender.lean`
  * choice only
*
  * User-defined pattern from a small picture
  * Pattern Library, User-Defined Patterns (`\tikzdeclarepattern`)
  * present: `Picture.Pattern.tile`, `Picture.PicDef`
  * `PILeanTest/PictureRender.lean`
  * choice only
*
  * Axis (linear) shading with several colors
  * Shadings Library; Actions on Paths, Shading a Path
  * present: `Picture.Shading.axis`
  * `examples/picture-range-fills` (third row)
  * choice only
*
  * Radial shading and the ball shading
  * Shadings Library
  * present: `Picture.Shading.radial`, `Picture.Shading.ball`
  * `examples/picture-range-fills` (third row)
  * choice only
*
  * Bilinear, color wheel and functional shadings
  * Shadings Library
  * absent; outside the scope: as vector paints, because SVG has no such gradient;
    `Raster.DomainColouring` gives a color wheel as a raster
  * none
  * none
*
  * Drop shadow and copy shadow (shifted copies, not blurred)
  * Shadows Library, Drop Shadows; Copy Shadows
  * present: `Picture.Elem.shadow`, `Picture.Shadow`
  * `examples/picture-range-fills` (top row, last)
  * choice only
*
  * Blurred shadows and circular glow
  * Shadows Library, Shadows for Special Paths and Nodes (circular glow and circular drop shadow,
    made with fadings); blurred shadows are not in the TikZ manual (the package pgf-blur: name not
    confirmed)
  * partial: `Raster.Draw.dropShadow`, in a raster only; outside the scope: a filter is necessary in
    SVG, and the check for inert files refuses it
  * `PILean/Raster/Draw.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Intersection of two lines
  * Specifying Coordinates, Coordinates at Intersections
  * present: `Picture.Coord.lineMeet`, `Picture.Geo.lineMeet?`
  * `examples/picture-range-paths` (row 2, cell 7)
  * exact in any field
*
  * Intersection of a line and a circle, and of two circles
  * Specifying Coordinates, Intersections of Arbitrary Paths (`intersections` library)
  * present: `Picture.Geo.lineCircle?`, `Picture.Geo.circleCircle?`, `Picture.Geo.Circ.meets?`
  * `PILean/Picture/Geometry.lean`; `PILean/Euclid/Circle.lean`
  * exact in a field that holds the square root; else there is no exact value; a tangency is decided
    only on exact data
*
  * Intersections of arbitrary paths (curves)
  * Specifying Coordinates, Intersections of Arbitrary Paths (`intersections` library)
  * present: `Picture.Intersect.meets`, `Picture.Coord.meet`
  * `PILeanTest/PictureRender.lean`
  * floating
*
  * Choose and name the first, second, or all intersections
  * Specifying Coordinates, Intersections of Arbitrary Paths (`name intersections`, `sort by`)
  * present: `Picture.Coord.meet`
  * `examples/picture-lens`
  * exact for lines and circles: the order is fixed by the data
*
  * Circle through a point
  * Through Library
  * present: `Picture.Geo.Circ.around`, `Picture.Geo.Circ.draw`
  * `PILean/Euclid/Circle.lean`; `PILean/Euclid/Draw.lean`
  * exact: center and the point; the radius: exact squared
*
  * Angle mark with a label
  * Angle Library
  * present: `Picture.angleMark`, `Picture.angleLabel`
  * `PILean/Picture/Build.lean`; `PILean/Euclid/Draw.lean`
  * exact: the three points; decidable: equal-angle and right-angle marks are checked on the data
*
  * Right-angle mark
  * Angle Library (`right angle` pic)
  * present: `Picture.rightAngle`
  * `PILean/Picture/Build.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Diamond, trapezium, semicircle, isosceles triangle, kite, dart
  * Shape Library, Geometric Shapes
  * partial: `Picture.NodeShape.diamond`, `Picture.NodeShape.named`; the diamond; the others only as
    outlines that the picture defines
  * `PILean/Picture/Style.lean`
  * position only; choice only for the shape
*
  * Regular polygon and star
  * Shape Library, Geometric Shapes
  * partial: `Picture.Geo.regularPolygon?`, `Picture.NodeShape.named`; as a path, or as an outline
    that the picture defines
  * `PILean/Euclid/Triangle.lean`; `PILean/Picture/Style.lean`
  * position only
*
  * Circular sector and cylinder
  * Shape Library, Geometric Shapes
  * partial: `Picture.sector`; the sector as a drawing, not a node shape; no cylinder
  * `PILean/Euclid/Draw.lean`
  * position only
*
  * Rounded rectangle and chamfered rectangle
  * Shape Library, Miscellaneous Shapes
  * partial: `Picture.NodeShape.rounded`, `Picture.Elem.rounded`; no chamfered corners
  * `examples/picture-range-fills` (second row: rounded)
  * position only
*
  * Cross out and strike out
  * Shape Library, Miscellaneous Shapes
  * absent; a line over a node is a path of its own
  * none
  * none
*
  * Rectangle split, circle split, circle solidus, ellipse split
  * Shape Library, Shapes with Multiple Text Parts
  * absent
  * none
  * none
*
  * Single arrow, double arrow, arrow box
  * Shape Library, Arrow Shapes
  * absent
  * none
  * none
*
  * Rectangle, ellipse and cloud callouts
  * Shape Library, Callout Shapes
  * absent
  * none
  * none
*
  * Cloud, signal, tape
  * Shape Library, Symbol Shapes
  * absent
  * none
  * none
*
  * Forbidden signs, magnifying glass, starburst, magnetic tape
  * Shape Library, Symbol Shapes
  * absent; outside the scope: pictograms with no use in mathematical pictures; starburst is random
  * none
  * none
*
  * Logic gate shapes and circuit symbols
  * Shape Library; Circuit Libraries
  * absent; outside the scope: circuit packages are out of scope
  * none
  * none
*
  * New shapes declared by the user
  * basic layer, Nodes and Shapes: Declaring New Shapes
  * present: `Picture.ShapeDef`, `Picture.shapes`, `Picture.NodeShape.named`
  * `PILeanTest/PictureRender.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Tree from parent and child data
  * Making Trees Grow
  * present: `Diagram.Forest`, `Diagram.BinTree`, `Graph.treeLayout`
  * `examples/diagram-tree`; `examples/diagram-binary-tree`
  * exact: the parent links, and every position for nodes of one size (the tidy layout over the
    rationals); with measured boxes: position only
*
  * Growth direction, level and sibling distance
  * Making Trees Grow, Placing Child Nodes: Default Growth Function
  * partial: `Diagram.Forest.layout`, `Graph.LayeredOptions`; the direction for a layered graph; the
    distances in a tree are fixed
  * `PILean/Diagram/Tree.lean`; `PILean/Graph/Layout.lean`
  * exact
*
  * Edge from the parent: straight, fork, or a custom path
  * Making Trees Grow, Edges From the Parent Node; Tree Library, Edges From Parent
  * partial: `Diagram.Forest.draw`; straight edges
  * `PILean/Diagram/Tree.lean`
  * exact: the edge's ends; choice only for its kind
*
  * Missing children and labels on tree edges
  * Making Trees Grow, Placing Child Nodes: Missing Children
  * partial: `Diagram.BinTree`; a tree keeps the side of a lone child; its edges have no labels
  * `PILean/Diagram/Tree.lean`
  * exact
*
  * Trees that grow on a circle
  * Tree Library, Growth Functions (`grow cyclic`, `clockwise from`)
  * absent
  * none
  * none
*
  * Graph from lists of nodes and edges
  * Specifying Graphs
  * present: `Graph.ofPairs`, `Graph.ofNames`, `Graph.ofLabelled`, `Diagram.FinGraph`
  * `PILeanTest/PanelGraphs.lean`
  * exact: nodes and edges are the relation, and each node is at its point
*
  * Graph given in a text syntax (the `graph` path command)
  * Specifying Graphs, Syntax of the Graph Path Command
  * absent; outside the scope: no TikZ syntax; `Graph.Dot` reads a bounded part of DOT
  * none
  * none
*
  * Standard graphs: complete, cycle, path, grid, bipartite
  * Specifying Graphs, Reference: Predefined Elements
  * partial: `Graph.circularLayout`, `Diagram.Layout.grid`; the edges are written as data;
    `pilean-mathlib` draws the graphs of Mathlib
  * `PILean/Graph/Simple.lean`; `PILean/Diagram/Graph.lean`
  * exact: the edges are those of the Mathlib graph
*
  * Layered layout
  * Graph Drawing, Layered Layouts; Edge Routing
  * present: `Graph.layered`, `Graph.LayeredOptions`
  * `PILeanTest/PanelGraphs.lean`
  * decidable: one route for each edge; coordinates: tested only
*
  * Tree layout
  * Graph Drawing, Layouts: Trees
  * present: `Graph.treeLayout`, `Diagram.tidy`
  * `PILean/Graph/Simple.lean`; `PILean/Diagram/Tree.lean`
  * exact for `Diagram.tidy`; tested only for `Graph.treeLayout`
*
  * Force-based layout
  * Graph Drawing, Force-Based Methods
  * present: `Graph.stressPlaces`
  * `PILeanTest/PanelGraphs.lean`
  * exact: the positions, written into the figure as rational data; decidable for a small graph:
    that the layout gives them; that they are a good layout: not exact
*
  * Planar layout
  * Graph Drawing, the library `planar` in the sources of PGF (section of the manual: name not
    confirmed)
  * present: `Graph.planarPlaces?`, `Graph.barycentres?`
  * `PILeanTest/PanelGraphs.lean`
  * decidable: the straight edges do not cross (`Graph.straightCrossings`); that a graph without
    such a drawing is not planar: not decided
*
  * Circular layout
  * Graph Drawing, Circular Layouts
  * present: `Graph.circularLayout`, `Diagram.Layout.circular`
  * `PILean/Graph/Simple.lean`; `PILean/Diagram/Graph.lean`
  * exact for `Layout.circular`: its positions are rational data
*
  * Phylogenetic tree layout
  * Graph Drawing, Phylogenetic Trees
  * absent; outside the scope: a biology layout with no Lean object behind it
  * none
  * none
*
  * Clusters and nested graphs
  * Graph Drawing, Using Graph Drawing in TikZ: sublayouts
  * present: `Graph.Cluster`, `Graph.Compound`
  * `PILean/Graph/Model.lean`; `PILean/Graph/Compound.lean`
  * tested only
*
  * Connected components laid out apart and packed
  * Graph Drawing, Using Graph Drawing in TikZ: Packing of Connected Components
  * present: `Graph.layoutPacked`
  * `PILean/Graph/Pack.lean`
  * tested only
*
  * Edge labels, parallel edges and self-loops in a layout
  * Graph Drawing, Using Graph Drawing in TikZ
  * present: `Graph.at`, `GraphPanel.loopSide`, `GraphPanel.bends`
  * `PILeanTest/PanelGraphs.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Plot handlers: sharp, smooth, constant, jump, comb, bar, gapped, marks only
  * Plots of Functions; Plot Handler Library
  * partial: `Picture.curve`, `Picture.steps`, `Picture.bars`, `Picture.points`; no smooth curves,
    combs or gapped bars
  * `PILean/Axes/Series.lean`
  * see Table 2
*
  * Plot marks
  * Plot Mark Library
  * partial: `Picture.dot`, `Picture.points`, `Plane.MarkerShape`; the plots on the canvas have five
    shapes
  * `PILean/Picture/Build.lean`; `PILean/Axes/Series.lean`
  * choice only
*
  * Data visualization system (axes, visualizers, style sheets, legends)
  * Data Visualization
  * partial: `Picture.Axes.plot`, `Plot.Figure`; axes, series and legends as Lean values; there is
    no system that maps data to a look by itself
  * `PILean/Axes/Basic.lean`; `PILean/Plot/Figure.lean`
  * see Table 2
*
  * Magnified part of a picture
  * Spy Library: Magnifying Parts of Pictures
  * present: `Picture.lenses`, `Scene.inset`
  * `PILeanTest/SceneCamera.lean`
  * exact: the region and the scale as data
*
  * Animated attributes in SVG output
  * Animations
  * present: `Scene.web`, `Anim.Animation`
  * `PILeanTest/SceneWeb.lean`; `PILeanTest/SceneWebCamera.lean`
  * see Table 6
*
  * Three-dimensional drawing and perspective
  * Three Dimensional Drawing Library; Three Point Perspective Drawing Library
  * absent; outside the scope: no 3D
  * none
  * none
*
  * Output as SVG
  * Supported Formats
  * present: `Svg`, `Picture.toSvg`
  * `PILean/Svg.lean`; `PILean/Picture/Render.lean`
  * tested only
*
  * Output as PDF, one page
  * Supported Formats
  * present: `Picture.toPdf`, `Pdf.Object`
  * `PILean/Picture/Render.lean`; `PILean/Pdf/Object.lean`
  * tested only
*
  * Output as PDF, several pages
  * Supported Formats
  * present: `Pdf.ofSheets`, `Scene.toSlides`
  * `PILean/Pdf/Write.lean`; `PILean/Scene/Slides.lean`
  * tested only
*
  * Output as PNG, with a pixel scale for dense screens
  * Supported Formats (through conversion)
  * present: `Picture.toPng`
  * `PILeanTest/PictureRender.lean`
  * tested only
*
  * PostScript, EPS and DVI output
  * Supported Formats
  * absent; outside the scope: no present use; PDF and SVG cover papers and the web
  * none
  * none
*
  * Pictures built once and reused (externalization)
  * Externalization Library
  * present: `Trust.build`
  * `PILean/Trust/Build.lean`
  * tested only: the record names the declaration and the fingerprint identifies the drawing; the
    audit checks both again
*
  * Semantic annotations in the output
  * Resource Description Framework Library
  * present: `Picture.title`, `Picture.description`, `Picture.Elem.named`
  * `PILean/Picture/Basic.lean`; `PILean/Picture/Build.lean`
  * tested only: the build writes the record, and the audit checks it again
*
  * Raster image inside a vector picture
  * Nodes (included graphics); basic layer, Declaring and Using Images
  * present: `Picture.raster`, `Picture.Pixels`; in the vector drawing each run of one color is one
    cell
  * `PILeanTest/PictureRender.lean`
  * illustration: the raster; exact: its frame
*
  * Mind maps, calendars, paper folding, entity-relationship diagrams
  * Mindmap Drawing Library; Calendar Library; Paper-Folding Diagrams Library; Entity-Relationship
    Diagram Drawing Library
  * absent; outside the scope: not mathematical pictures
  * none
  * none
*
  * Petri nets
  * Petri-Net Drawing Library
  * absent; circles, bars and arrows can be drawn one by one
  * none
  * none
*
  * Automata
  * Automata Drawing Library
  * present: `Logic.Automaton`
  * `examples/picture-logic-machines`; `examples/picture-logic-silent-moves`
  * exact: states, start, accepting set and transitions are the automaton
*
  * Lindenmayer systems and turtle graphics
  * Lindenmayer System Drawing Library; Turtle Graphics Library
  * absent
  * none
  * none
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
  * PILean
  * Where to look
  * What is exact
*
  * Linear axis in a box
  * Axis Descriptions; The Axis Environments
  * present: `Picture.Axes`, `Picture.Axes.plot`
  * `PILean/Axes/Basic.lean`
  * exact: the data points; the scale to the page: tested only
*
  * Axis lines through the origin with arrow tips (school axes)
  * Axis Descriptions, Axis Lines; Moving Axis Lines
  * present: `Picture.AxisPlace.origin`, `Picture.Axis.tip`
  * `PILean/Axes/Basic.lean`
  * choice only for the axis style; exact: the data
*
  * Logarithmic axes: x, y, or both
  * The Axis Environments (`semilogxaxis`, `semilogyaxis`, `loglogaxis`)
  * present: `Picture.Axis.decades`, `Plot.ScaleKind.log`
  * `PILean/Axes/Basic.lean`; `PILean/Plot/Scale.lean`
  * exact: the data; the logarithm for the page position: tested only
*
  * Equal units on both axes
  * Scaling Options (`axis equal`)
  * present: `Picture.Axes.map`, `Plot.Panel.equalAspect`; one scale for both axes
  * `PILean/Axes/Basic.lean`; `PILean/Plot/Figure.lean`
  * choice only
*
  * Fixed domain and automatic limits widened to ticks
  * Specifying the Plotted Range
  * present: `Picture.Axis.lo`, `Picture.Axis.hi`, `Plot.Axis.domain`
  * `PILean/Axes/Basic.lean`; `PILean/Plot/Figure.lean`
  * exact: the domain as data
*
  * Symbolic (category) coordinates
  * Symbolic Coordinates and User Transformations
  * present: `Picture.Axis.names`
  * `PILean/Axes/Basic.lean`
  * exact: the category list
*
  * Second y axis on the right
  * Axis Descriptions, Two Ordinates (y-axis) or Multiple Axes
  * present: `Picture.Axes.y2`, `Picture.Axes.right`
  * `PILean/Axes/Basic.lean`
  * exact: the data of each axis
*
  * Polar axis
  * Related Libraries, Polar Axes
  * absent
  * none
  * none
*
  * Ternary diagram
  * Related Libraries, Ternary Diagrams
  * absent; outside the scope: a diagram of chemistry and materials science, with its own axis
    system
  * none
  * none
*
  * Smith chart
  * Related Libraries, Smith Charts
  * absent; outside the scope: an engineering chart, with its own axis system
  * none
  * none
*
  * Three-dimensional axis
  * Three Dimensional Plot Types; 3D Axis Configuration
  * absent; outside the scope: no 3D
  * none
  * none
*
  * Dates as input coordinates
  * Related Libraries, Dates as Input Coordinates
  * absent; outside the scope: no use in mathematical pictures
  * none
  * none
*
  * Units on axis labels
  * Related Libraries, Units in Labels
  * absent; outside the scope: a label is LaTeX text; the author writes the unit
  * none
  * none
*
  * Reversed axis and axis direction
  * Scaling Options (`x dir`, `y dir`)
  * present: `Picture.Axis.reversed`
  * `PILean/Axes/Basic.lean`
  * choice only
*
  * Axis discontinuity mark
  * Axis Descriptions, Axis Discontinuities
  * absent; outside the scope: a broken axis hides scale; a log axis or a second panel is used
  * none
  * none
*
  * Width and height of a plot
  * The Picture's Size: Bounding Box and Clipping; Scaling Options
  * present: `Picture.Axes.size`, `Plot.Figure.width`
  * `PILean/Axes/Basic.lean`; `PILean/Plot/Figure.lean`
  * tested only
*
  * Order of the axis lines, the grid and the plots (layers)
  * Layers
  * present: `Picture.Elem.onLayer`
  * `PILean/Picture/Build.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Line plot of data
  * Two Dimensional Plot Types, Linear Plots
  * present: `Picture.curve`, `Plot.Series.line`
  * `PILean/Axes/Series.lean`; `PILean/Plot/Figure.lean`
  * exact: the points
*
  * Function plot, sampled
  * Two Dimensional Plot Types, Linear Plots; The `\addplot` Command: Computing Coordinates with
    Mathematical Expressions
  * present: `Picture.samples`, `Picture.sampledFloat`, `Plot.Series.function`
  * `PILean/Axes/Sample.lean`; `PILean/Plot/Figure.lean`
  * exact on a rational grid for a rational function; illustration for a floating function
*
  * Plot of a real function through an exact approximant
  * not in pgfplots (PILean's own)
  * present: `PILeanMathlib.ApproximantPlot`; in `pilean-mathlib`, for exp, cos, log, arctan, the
    square root and sine
  * `with-mathlib/PILeanMathlib/ApproximantPlot.lean`
  * exact: the vertices; between two vertices the line is a straight line, not the function
*
  * Smooth curve through data points
  * Two Dimensional Plot Types, Smooth Plots
  * absent
  * none
  * none
*
  * Constant (step) plots
  * Two Dimensional Plot Types, Constant Plots
  * present: `Picture.steps`, `Plot.Series.step`
  * `PILean/Axes/Series.lean`; `PILean/Plot/Figure.lean`
  * exact: the points
*
  * Bar plots, grouped and stacked
  * Two Dimensional Plot Types, Bar Plots; Stacked Plots: Stacked Bar Plots and Nodes Near Coords
  * partial: `Picture.bars`, `Plot.Series.bars`; grouped and stacked bars only on the canvas
  * `PILean/Axes/Series.lean`; `PILean/Plot/Figure.lean`
  * exact: the values
*
  * Horizontal bars
  * Two Dimensional Plot Types, Bar Plots (`xbar`)
  * present: `Picture.bars`; with `across := true`
  * `PILean/Axes/Series.lean`
  * exact: the values
*
  * Histogram
  * Two Dimensional Plot Types, Histograms; Related Libraries, Statistics: Histograms
  * present: `Picture.histogram`, `Picture.binCounts`
  * `PILean/Axes/Series.lean`
  * decidable: the count of each bin for rational data and rational edges
*
  * Comb (stem) plots
  * Two Dimensional Plot Types, Comb Plots
  * absent; each stem can be drawn with `Picture.segment`
  * none
  * none
*
  * Scatter plot
  * Two Dimensional Plot Types, Scatter Plots
  * present: `Picture.points`, `Plot.Series.scatter`
  * `PILean/Axes/Series.lean`; `PILean/Plot/Figure.lean`
  * exact: the points
*
  * Scatter with color or size from a third value
  * Providing Color Data – Point Meta
  * absent
  * none
  * none
*
  * Area under a curve
  * Two Dimensional Plot Types, Area Plots; Closing Plots
  * present: `Picture.area`
  * `PILean/Axes/Series.lean`
  * exact: the boundary points
*
  * Stacked areas and stacked lines
  * Two Dimensional Plot Types, Stacked Plots
  * absent; stacked bars only
  * none
  * none
*
  * Fill between two curves
  * Related Libraries, Fill between; Area Plots: Filling Under/Between Named Plots
  * partial: `Plot.Series.band`; two arrays over the same abscissas, on the canvas
  * `PILean/Plot/Figure.lean`
  * exact: both boundaries; the crossing points: exact for piecewise-linear rational data
*
  * Error bars
  * Error Bars
  * present: `Picture.errorBars`, `Picture.intervals`
  * `PILean/Axes/Series.lean`
  * exact: the points and the two errors
*
  * Parametric curve
  * Three Dimensional Plot Types, Parameterized Plots (used in two dimensions); The `\addplot`
    Command: Computing Coordinates with Mathematical Expressions
  * partial: `Picture.curve`; through points that the author computes
  * `PILean/Axes/Series.lean`
  * exact on a rational parameter grid for a rational map; else illustration
*
  * Polar plot in a Cartesian or polar axis
  * Two Dimensional Plot Types, Polar Coordinates / Polar Axes
  * partial: `Picture.curve`; through points that the author computes; there is no polar axis
  * `PILean/Axes/Series.lean`
  * exact on the grid when the map is rational; else illustration
*
  * Vector (quiver) plot
  * Two Dimensional Plot Types, Quiver Plots (Arrows)
  * absent; each arrow can be drawn with `Picture.arrow`
  * none
  * none
*
  * Slope field
  * not a pgfplots plot type (done with quiver)
  * absent; each line can be drawn with `Picture.segment`
  * none
  * none
*
  * Contour lines of a function of two variables
  * Three Dimensional Plot Types, Contour Plots
  * absent
  * none
  * none
*
  * Contour lines enclosed by ball arithmetic
  * not in pgfplots
  * absent; outside the scope: no function draws contours
  * none
  * none
*
  * Filled contours
  * Three Dimensional Plot Types, Filled Contour Plots
  * absent
  * none
  * none
*
  * Heat map (matrix plot)
  * Two Dimensional Plot Types, Image (Matrix) Plots
  * absent; `Diagram.CellPlot` marks cells in two classes
  * none
  * none
*
  * Color maps
  * Markers, Linestyles, (Background) Colors and Colormaps: Color Maps; Related Libraries, Colormaps
  * absent; `Raster.DomainColouring` has one fixed map
  * none
  * none
*
  * Color bar
  * Axis Descriptions, Color Bars
  * absent
  * none
  * none
*
  * ColorBrewer palettes
  * Related Libraries, ColorBrewer
  * absent; outside the scope: the author gives the colors of a series in the theme; a palette of a
    third party needs its own license record
  * none
  * none
*
  * Line colored by a value (1D mesh)
  * Two Dimensional Plot Types, 1D Colored Mesh Plots
  * absent
  * none
  * none
*
  * Patch plots (triangle meshes, with shading)
  * Two Dimensional Plot Types, Patch Plots; Related Libraries, Patchplots Library
  * absent; outside the scope: interpolated shading needs mesh gradients, which SVG does not have;
    flat triangles are a `Topology.SimplicialComplex`
  * none
  * none
*
  * Surface and mesh plots
  * Three Dimensional Plot Types, Surface Plots, Mesh Plots
  * absent; outside the scope: no 3D
  * none
  * none
*
  * Interrupted plots (gaps at missing or unbounded values)
  * Two Dimensional Plot Types, Interrupted Plots
  * present: `Plot.Series.function`; on the canvas: a value that is not finite and a jump break the
    line
  * `PILean/Plot/Figure.lean`
  * exact: which points are present
*
  * Box plots
  * Two Dimensional Plot Types, Box Plots; Related Libraries, Statistics: Box Plots
  * absent
  * none
  * none
*
  * Regression line fitted to data
  * Fitting Lines – Regression
  * absent
  * none
  * none
*
  * A raster image as the source of a plot, placed in axis coordinates
  * The `\addplot` Command: Using External Graphics as Plot Sources
  * present: `Picture.raster`, `Picture.Axes.plot`
  * `PILean/Picture/Build.lean`; `PILean/Axes/Basic.lean`
  * illustration: the raster; exact: its frame in data coordinates
*
  * Phase (domain) coloring of a complex function
  * not in pgfplots
  * present: `Raster.DomainColouring`; a raster, for PNG and PDF
  * `PILean/Raster/DomainColouring.lean`
  * illustration: the raster; exact: the overlaid zeros and poles with multiplicities
    (`RationalPlot.Verified`)
*
  * Plots of sequences with exact points
  * not in pgfplots (PILean's own)
  * present: `Picture.points`, `Diagram.SeqPlot`
  * `examples/diagram-totient`
  * exact: every point
*
  * Tieline plots
  * Two Dimensional Plot Types, Tieline Plots
  * absent; outside the scope: belongs to ternary diagrams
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
  * PILean
  * Where to look
  * What is exact
*
  * Automatic ticks and minor ticks
  * Tick Options
  * present: `Picture.Axis.every`, `Picture.Axis.withMinor`, `Plot.niceTicks`
  * `PILean/Axes/Basic.lean`; `PILean/Plot/Ticks.lean`
  * decidable: the integer multipliers of the step; the tick values as floating numbers: tested only
*
  * Ticks at given positions with given labels
  * Tick Options, Tick Coordinates and Label Texts (`xtick`, `xticklabels`)
  * present: `Picture.Axis.ticks`, `Picture.Tick.label`
  * `PILean/Axes/Basic.lean`
  * exact: the tick positions; position only for the labels
*
  * Tick labels in multiples of pi and as fractions
  * Tick Options; Number Formatting Options
  * present: `Picture.Axis.pi`, `Picture.piText`, `Picture.ratText`
  * `PILean/Axes/Basic.lean`
  * position only; the tick is exact on an axis that counts in units of pi
*
  * Tick label number formats, powers of ten
  * Number Formatting Options; Tick Options, Tick Scaling – Common Factors In Ticks
  * present: `Picture.decadeText`, `Picture.decimalText`, `Plot.formatTick`
  * `PILean/Axes/Sample.lean`; `PILean/Axes/Basic.lean`
  * tested only
*
  * Grid lines, major and minor
  * Grid Options
  * present: `Picture.Axis.grid`, `Picture.Axis.minor`
  * `PILean/Axes/Basic.lean`
  * choice only
*
  * Axis labels and title
  * Axis Descriptions, Labels
  * present: `Picture.Axis.label`, `Picture.title`
  * `PILean/Axes/Basic.lean`; `PILean/Picture/Basic.lean`
  * position only
*
  * Legend
  * Axis Descriptions, Legends
  * present: `Picture.Axes.plot`, `Picture.Axes.legendElems`
  * `PILean/Axes/Basic.lean`
  * exact: the legend entries are the series labels; position only
*
  * Legend inside the plot area or at a chosen place
  * Axis Descriptions, Legends; Legend Appearance (`legend pos`, `legend style`); Legends Outside Of
    an Axis
  * present: `Picture.Axes.plot`; with `legend` and `legendAt`
  * `PILean/Axes/Basic.lean`
  * position only
*
  * Direct labels at curves
  * Custom Annotations, Placing Nodes on Coordinates of a Plot
  * present: `Picture.Elem.label`, `Picture.Elem.beside`
  * `PILean/Picture/Build.lean`
  * position only
*
  * Nodes near coordinates (values printed at points)
  * Two Dimensional Plot Types, Scatter Plots (`nodes near coords`); Stacked Bar Plots and Nodes
    Near Coords
  * present: `Picture.valuesAt`
  * `PILean/Axes/Series.lean`
  * exact: the text of each label is the stated format of the datum; position only
*
  * Lines, bands and points as annotations
  * Custom Annotations
  * present: `Picture.segment`, `Picture.fill`, `Plot.Annotation`
  * `PILean/Picture/Build.lean`; `PILean/Plot/Figure.lean`
  * exact: the annotated values
*
  * Free drawing in axis coordinates
  * Custom Annotations, Accessing Axis Coordinates in Graphical Elements
  * present: `Picture.Axes.plot`
  * `PILean/Axes/Basic.lean`
  * exact in data coordinates
*
  * Several panels in a grid, shared axes
  * Related Libraries, Grouping plots
  * present: `Picture.Panel.row`, `Picture.Panel.column`, `Plot.Figure.columns`
  * `PILean/Panel/Basic.lean`; `PILean/Plot/Figure.lean`
  * exact: the data of each panel
*
  * Markers: kinds, sizes, repeat and phase
  * Markers, Linestyles, (Background) Colors and Colormaps: Markers
  * partial: `Plane.MarkerShape`, `Picture.dot`; no repeat and no phase
  * `PILean/Plane/Basic.lean`; `PILean/Picture/Build.lean`
  * choice only
*
  * Cycle lists of line styles and colors
  * Markers, Linestyles, (Background) Colors and Colormaps: Cycle Lists
  * present: `Picture.Ink.series`, `Picture.Theme.series`
  * `PILean/Picture/Style.lean`; `PILean/Picture/Theme.lean`
  * choice only
*
  * Clipping of the plot to the axis box, soft clip
  * The Picture's Size: Bounding Box and Clipping (`clip`); Related Libraries, Decoration: Soft
    Clipping
  * present: `Picture.Axes.cut`, `Picture.Elem.clip`
  * `PILean/Axes/Series.lean`; `PILean/Picture/Build.lean`
  * tested only
*
  * Filters that skip or change coordinates
  * Skipping Or Changing Coordinates – Filters
  * present: `Picture.samples`; Lean's functions on lists
  * `PILean/Axes/Sample.lean`
  * exact
*
  * Data read from a table file, or computed by an outside program
  * The `\addplot` Command: Reading Coordinates From Tables, Computing Coordinates with External
    Programs (shell); PGFplotsTable
  * absent; outside the scope: data are Lean values; a file reader adds an untrusted input path
  * none
  * none
*
  * Labeling checks
  * not in pgfplots (PILean's own)
  * present: `Plot.Check`, `Picture.Axes.outsideText`, `Picture.Axes.overflow`
  * `PILean/Plot/Check.lean`; `PILean/Axes/Basic.lean`
  * tested only
*
  * Clickable plots
  * Related Libraries, Clickable Plots
  * absent; outside the scope: as a feature of a PDF file; a page has explorers with sliders and
    steps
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
  * PILean
  * Where to look
  * What is exact
*
  * Objects in a matrix of rows and columns
  * Getting started, Creating a diagram
  * present: `Diagram.CDGrid`, `Diagram.CommDiagram`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the row and column of each object
*
  * Empty cells
  * Getting started, Creating a diagram
  * present: `Diagram.CDGrid.cells`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact
*
  * Cells typeset as mathematics
  * Getting started, Creating a diagram; General options (`math mode`)
  * present: `Diagram.cdObject`, `Diagram.cdText`
  * `PILeanTest/PanelCommDiagrams.lean`
  * position only
*
  * Cell size from the content (measured boxes)
  * Getting started, Creating a diagram
  * present: `Diagram.CDGrid`, `Diagram.CDGrid.measured`
  * `PILeanTest/PanelCommDiagrams.lean`
  * position only: arrows end at the box for every measure
*
  * Cell shape whose center anchor is on the math axis, so that horizontal arrows are level
  * Additional goodies, The `asymmetrical rectangle` shape (`center yshift`)
  * present: `Diagram.CDGrid.center`; an arrow goes toward the exact center of its object
  * `PILeanTest/PanelCommDiagrams.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Arrow by direction letters or by target cell
  * Getting started, Inserting arrows (direction letters); Absolute placement of arrows (`from`,
    `to`)
  * present: `Diagram.cdArrow`, `Diagram.CDArrow`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: source and target of every arrow, in order
*
  * Plain arrow (`rightarrow`, `leftarrow`, `to head`)
  * Getting started, Changing arrow tips: Basic arrows
  * present: `Diagram.ArrowStyle.plain`
  * `examples/panel-commutative-arrows`
  * exact: the style of each arrow as data
*
  * Two-sided arrow (`leftrightarrow`)
  * Getting started, Changing arrow tips: Basic arrows
  * present: `Diagram.CDStyle.source`, `Diagram.CDEnd.head`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Line without a head (`dash`, `no head`)
  * Getting started, Changing arrow tips: Non-arrows
  * present: `Diagram.CDStyle.line`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Without a tail mark (`no tail`)
  * Getting started, Changing arrow tips: Non-arrows
  * present: `Diagram.CDEnd.none`; the default
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Monomorphism (`tail`, `rightarrowtail`, `leftarrowtail`)
  * Getting started, Changing arrow tips: Arrows with tail
  * present: `Diagram.CDStyle.mono`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Epimorphism (`two heads`, `twoheadrightarrow`, `twoheadleftarrow`)
  * Getting started, Changing arrow tips: Two-headed arrows
  * present: `Diagram.CDStyle.epi`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Inclusion (`hook`, `hook'`, `hookrightarrow`, `hookleftarrow`)
  * Getting started, Changing arrow tips: Arrows with hook
  * present: `Diagram.CDStyle.inclusion`
  * `examples/panel-commutative-arrows`
  * exact: the style and the side
*
  * Maps-to (`maps to`, `mapsto`, `mapsfrom`)
  * Getting started, Changing arrow tips: Arrows from bar
  * present: `Diagram.CDStyle.mapsTo`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Double-shaft maps-to (`Mapsto`, `Mapsfrom`)
  * Getting started, Changing arrow tips: Arrows from bar
  * present: `Diagram.CDShaft.double`, `Diagram.CDEnd.bar`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Harpoons (`harpoon`, `harpoon'`, `rightharpoonup`, `rightharpoondown`, `leftharpoonup`,
    `leftharpoondown`)
  * Getting started, Changing arrow tips: Harpoons
  * present: `Diagram.CDEnd.harpoon`
  * `examples/panel-commutative-arrows`
  * exact: the style and the side
*
  * Dashed (`dashed`, `dashrightarrow`, `dashleftarrow`)
  * Getting started, Changing arrow tips: Dashed arrows
  * present: `Diagram.CDStyle.dash`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Dotted
  * Controlling the appearance of diagrams (TikZ key `dotted`)
  * present: `Diagram.CDStyle.dash`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Squiggly (`squiggly`, `rightsquigarrow`, `leftsquigarrow`, `leftrightsquigarrow`)
  * Getting started, Changing arrow tips: Squiggly arrows
  * present: `Diagram.CDStyle.squiggly`
  * `examples/panel-commutative-arrows`
  * exact: the style; the wave outline: illustration
*
  * Double arrow (`Rightarrow`, `Leftarrow`, `Leftrightarrow`)
  * Getting started, Changing arrow tips: Basic arrows
  * present: `Diagram.CDShaft.double`, `Diagram.CDStyle.implies`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Equality (`equal`; the code of the package also has `equals`, which its documentation does not
    list)
  * Getting started, Changing arrow tips: Non-arrows
  * present: `Diagram.CDStyle.equality`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Triple arrow
  * not in tikz-cd: the package has no triple arrow (PILean's own)
  * present: `Diagram.CDShaft.triple`
  * `examples/panel-commutative-arrows`
  * exact: the style
*
  * Isomorphism mark on an arrow
  * Getting started, Inserting arrows (a label such as `\simeq`; not an arrow style of the package)
  * present: `Diagram.ArrowStyle.iso`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the style
*
  * Phantom arrow that carries only a label
  * Phantom arrows (`phantom`)
  * present: `Diagram.CDStyle.phantom`
  * `examples/panel-commutative-arrows`
  * exact: the label's two cells; position only
*
  * Arrow tips in the style of the math font, of Latin Modern, or of TikZ; tips made from font
    glyphs
  * Global options for arrows (`arrow style` with `Latin Modern`, `math font`, `tikz`); Additional
    goodies, Computer Modern arrow tips, Glyph arrow tips
  * partial: `Picture.TipKind`, `Diagram.CDEnd.tips`; the tips of PILean, drawn as outlines; no tip
    is a glyph of a font
  * `PILean/Picture/Style.lean`; `PILean/Panel/CommDiagram.lean`
  * choice only
*
  * Colored arrows and labels
  * Getting started, Inserting arrows (TikZ keys such as a color)
  * present: `Diagram.CDStyle.ink`
  * `examples/panel-commutative-arrows`
  * exact: the color role as data
*
  * Several styles on one arrow (for example `tail`, `two heads` and `dashed` together)
  * Getting started, Changing arrow tips
  * present: `Diagram.CDStyle`
  * `examples/panel-commutative-arrows`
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
  * PILean
  * Where to look
  * What is exact
*
  * Label on the left of an arrow
  * Getting started, Inserting arrows (the quotes syntax)
  * present: `Diagram.CDSide.left`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the label text; position only
*
  * Label on the other side (`swap`, `'`)
  * Getting started, Inserting arrows (`'`); Options for labels (`swap`)
  * present: `Diagram.CDSide.right`, `Diagram.CDSide.flip`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the side
*
  * Label on the arrow, over a gap (`description`)
  * Options for labels (`description`)
  * present: `Diagram.CDSide.on`
  * `examples/panel-commutative-arrows`
  * exact: the kind; position only for the gap
*
  * Mark on the arrow without a gap (`marking`)
  * Options for labels (`marking`)
  * present: `Diagram.CDSide.over`
  * `examples/panel-commutative-arrows`
  * exact: the kind; position only
*
  * Position along the arrow (`pos`, `near start`, `near end`, `very near start`, `very near end`)
  * Controlling the appearance of diagrams (TikZ keys `pos`, `near start`, `near end`,
    `very near start`, `very near end`)
  * present: `Diagram.CDLabel.pos`
  * `examples/panel-commutative-arrows`
  * exact: the fraction on a straight arrow; on a bent arrow: the parameter of the curve
*
  * Several labels on one arrow
  * Getting started, Inserting arrows
  * present: `Diagram.CDStyle.labels`
  * `examples/panel-commutative-arrows`
  * exact: the list of labels
*
  * Sloped labels
  * Controlling the appearance of diagrams (TikZ key `sloped`)
  * present: `Diagram.CDLabel.sloped`
  * `examples/panel-commutative-arrows`
  * illustration: the rotation
*
  * Labels typeset in script size mathematics
  * Options for labels (`every label`, `labels`)
  * present: `Diagram.CDOptions.labelSize`; a text size in points
  * `PILeanTest/PanelCommDiagrams.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Bent arrows (`bend left`, `bend right`, with an angle)
  * Controlling the appearance of diagrams (TikZ keys `bend left`, `bend right`); Advanced usage,
    Tweaking `to` paths
  * present: `Diagram.CDPath.bend`
  * `examples/panel-commutative-arrows`
  * exact: the control points (the bend is a rational fraction of the chord)
*
  * Arrows with out and in angles and looseness
  * Controlling the appearance of diagrams (TikZ keys `out`, `in`); Advanced usage, Tweaking `to`
    paths
  * present: `Diagram.CDPath.outIn`
  * `examples/panel-commutative-arrows`
  * exact: the control points when the field holds the two directions; else floating
*
  * Loops (`loop`, `loop left`, `loop right`, `loop above`, `loop below`)
  * Controlling the appearance of diagrams (TikZ key `loop`); Advanced usage, Tweaking `to` paths
    (`loop right` and the like)
  * present: `Diagram.CDPath.loop`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the object and the side of the loop; the size of the loop depends on the box of the
    label: position only
*
  * Shifted arrows (`shift left`, `shift right`, `xshift`, `yshift`)
  * Fine-tuning the placement of arrows (`shift left`, `shift right`, `shift`, `xshift`, `yshift`)
  * present: `Diagram.CDStyle.shift`
  * `examples/panel-commutative-arrows`
  * exact: the shift as data
*
  * Parallel pairs and triples of arrows between two objects
  * Fine-tuning the placement of arrows (the shift idiom)
  * present: `Diagram.CDOptions.parallel`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact
*
  * Anchors of an arrow's ends (`start anchor`, `end anchor`)
  * Fine-tuning the placement of arrows (`start anchor`, `end anchor`)
  * present: `Diagram.CDStyle.sourceAnchor`, `Diagram.CDStyle.targetAnchor`
  * `examples/panel-commutative-arrows`
  * position only
*
  * Shorten an arrow at its ends
  * Fine-tuning the placement of arrows (`shorten`; TikZ keys `shorten <`, `shorten >`)
  * present: `Diagram.CDStyle.shorten`
  * `examples/panel-commutative-arrows`
  * exact: the lengths as data
*
  * Arrow between the centers of cells (`between origins`)
  * not in the tikz-cd documentation: the TikZ matrix option `between origins` of `row sep` and
    `column sep` (Matrices and Alignment)
  * present: `Diagram.CDGrid.origins`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact
*
  * 2-cells between arrows
  * Absolute placement of arrows (arrows between named label nodes)
  * present: `Diagram.CDCell`, `Diagram.TwoCell`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the two arrows it joins and its label
*
  * Arrows to and from points on other arrows
  * Absolute placement of arrows (`name` on a label); Advanced usage, Tweaking `to` paths (a named
    coordinate on a phantom arrow)
  * present: `Diagram.CDCell`, `Diagram.CommDiagram.onArrow`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact on straight arrows at rational fractions
*
  * Crossing over (a gap in the arrow below)
  * Three-dimensional diagrams (`crossing over`, `crossing over clearance`)
  * present: `Diagram.CommDiagram.crossings`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: which arrow is over which, as data; the gap's width: choice only
*
  * Pullback and pushout corners
  * Phantom arrows (the example with a corner symbol as a `very near start` label)
  * present: `Diagram.CDOptions.corners`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the cell that carries the corner and its direction; that the square is a pullback is a
    statement about the realisation, in `pilean-mathlib`
*
  * Arrows with a custom path (`to path`, `controls`)
  * Advanced usage, Tweaking `to` paths (`to path`, `controls`, `rounded corners`)
  * present: `Diagram.CDPath.curve`, `Diagram.CDPath.through`
  * `examples/panel-commutative-arrows`
  * exact: the control points
*
  * Free drawing in a diagram, and the styles of diagrams in a plain picture
  * Advanced usage, Internals of `tikzcd` and the arrow commands; Drawing diagrams directly with
    TikZ
  * present: `Diagram.CommDiagram.panel`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the elements, as in Table 1
*
  * Commuting paths of a diagram
  * not in tikz-cd (PILean's own)
  * present: `Diagram.CommDiagram.paths`
  * `PILean/Diagram/CommDiagram.lean`
  * exact: which pairs of paths the author names as equal; decidable for maps between finite sets
:::

## Diagram-Wide Options
%%%
tag := "range-table-3-3-5-diagram-wide-options"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Row and column separation, named sizes from tiny to huge
  * General options (`row sep`, `column sep`, `sep`; the sizes `tiny`, `small`, `scriptsize`,
    `normal`, `large`, `huge`)
  * present: `Diagram.CDSep`, `Diagram.CDGrid.rowSep`, `Diagram.CDGrid.colSep`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: the separations as data
*
  * Separate separation for one row or column
  * Getting started, Inserting arrows (an example with a length after a cell separator: TikZ matrix
    syntax)
  * present: `Diagram.CDGrid.extraRow`, `Diagram.CDGrid.extraCol`
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact
*
  * Cramped style
  * General options (`cramped`)
  * absent
  * none
  * none
*
  * Styles for every arrow, every label, every cell, the whole matrix
  * General options (`every diagram`, `diagrams`, `every matrix`, `every cell`, `cells`); Global
    options for arrows (`every arrow`, `arrows`); Options for labels (`every label`, `labels`)
  * partial: `Diagram.CDOptions.styles`, `Diagram.CDOptions.cells`; each arrow and each 2-cell has
    its own style; there is no style for all cells
  * `PILean/Panel/CommDiagram.lean`
  * choice only
*
  * Baseline of a diagram: on the math axis, or on the base of a diagram of one row
  * General options (`every diagram` sets the TikZ key `baseline`)
  * partial: `Picture.baseline`; the name of a node; the math axis cannot be chosen
  * `PILean/Picture/Basic.lean`
  * position only
*
  * Background color for gaps of crossing and description labels
  * General options (`background color`)
  * present: `Diagram.CommDiagram.crossings`; a gap is a cut of the path, so no background color is
    necessary
  * `PILeanTest/PanelCommDiagrams.lean`
  * exact: which arrow is cut and by which arrow, as data; the ends of the cut: not exact
*
  * Scaling a diagram
  * not in the tikz-cd documentation (TikZ `scale` with `transform shape`)
  * present: `Diagram.CDOptions.scale`, `Picture.width`
  * `PILean/Panel/CommDiagram.lean`; `PILean/Picture/Basic.lean`
  * tested only
*
  * The ampersand as cell separator, and its replacement
  * Advanced usage, Issues with active characters (`ampersand replacement`)
  * absent; outside the scope: no TikZ syntax
  * none
  * none
*
  * The other forms of the arrow command (`\arrow{r}{f}`, `\rar`, `\dar` and the like), and use in
    plain TeX and ConTeXt
  * Getting started, Alternative syntax for arrows; Usage in plain TeX; Usage in ConTeXt
  * absent; outside the scope: no TikZ syntax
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
square root, for example `QSqrt d`. A function whose name ends with `?` has no value when the field
does not contain the root.

## Points
%%%
tag := "range-table-4-4-1-points"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Point by Cartesian coordinates
  * Definition of a point (`\tkzDefPoint`)
  * present: `Picture.Coord.pt`, `Picture.coord`
  * `examples/geometry-desargues`
  * exact
*
  * Point by polar coordinates
  * Definition of a point (`\tkzDefPoint` with an angle and a length)
  * present: `Picture.Geo.rotate?`, `Picture.Coord.polar`
  * `examples/geometry-steiner`
  * exact for a turn that the field holds; else floating
*
  * Point relative to another (`shift`) and several points at once
  * Definition of a point (`\tkzDefShiftPoint`, `\tkzDefPoints`)
  * present: `Picture.Coord.shift`; Lean's arithmetic on the points
  * `examples/geometry-pythagoras`
  * exact
*
  * Midpoint
  * Special points (`\tkzDefMidPoint`)
  * present: `Picture.Geo.midpoint`
  * `examples/geometry-nine-point`
  * exact in any field
*
  * Barycenter with weights
  * Special points (`\tkzDefBarycentricPoint`)
  * present: `Picture.Geo.barycentric`
  * `PILean/Euclid/Line.lean`
  * exact in any field
*
  * Point that divides a segment in a ratio, golden ratio point
  * Special points (`\tkzDefGoldenRatio`); Defining points using a vector (`\tkzDefPointWith` with
    `linear`)
  * present: `Picture.Geo.between`, `Picture.Geo.goldenPoint?`
  * `examples/geometry-golden`
  * exact; the golden point: exact over the rationals with root 5
*
  * Harmonic conjugate
  * Special points (`\tkzDefHarmonic` with `both`, `ext`, `int`)
  * present: `Picture.Geo.harmonicConjugate?`
  * `PILean/Euclid/Line.lean`
  * exact in any field
*
  * Centers of similitude of two circles
  * Special points (`\tkzDefSimilitudeCenter` with `ext`, `int`)
  * present: `Picture.Geo.outerSimilitude?`, `Picture.Geo.innerSimilitude?`
  * `PILean/Euclid/Circle.lean`
  * exact in any field (radii in the field)
*
  * Points at equal distance on a line from a point
  * Special points (`\tkzDefEquiPoints`)
  * present: `Picture.Geo.atDistance?`
  * `examples/geometry-golden`
  * exact with a root, else there is no exact value
*
  * Middle of an arc
  * Special points (`\tkzDefMidArc`)
  * present: `Picture.Geo.midArc?`
  * `PILean/Euclid/Circle.lean`
  * exact with a root, else there is no exact value
*
  * Triangle centers: centroid, circumcenter, orthocenter, nine-point (Euler) center
  * Special points relating to a triangle (`\tkzDefTriangleCenter` with `centroid` or `median`,
    `circum`, `ortho` or `orthic`, `euler`)
  * present: `Picture.Geo.centroid`, `Picture.Geo.circumcenter`, `Picture.Geo.orthocenter`,
    `Picture.Geo.ninePointCenter`
  * `examples/geometry-nine-point`
  * exact in any field
*
  * Triangle centers that need side lengths: incenter, excenters, Gergonne, Nagel, Spieker,
    mittenpunkt, Feuerbach
  * Special points relating to a triangle (`in`, `ex`, `gergonne`, `nagel`, `spieker`,
    `mittenpunkt`, `feuerbach`)
  * present: `Picture.Geo.incenter?`, `Picture.Geo.excenter?`, `Picture.Geo.gergonne?`,
    `Picture.Geo.nagel?`, `Picture.Geo.spieker?`, `Picture.Geo.mittenpunkt?`,
    `Picture.Geo.feuerbach?`
  * `examples/geometry-touching`
  * exact when the three side lengths are in the field (for example a Pythagorean triangle); else
    there is no exact value
*
  * Symmedian (Lemoine) point
  * Special points relating to a triangle (`symmedian`, `lemoine`, `grebe`)
  * present: `Picture.Geo.symmedianPoint`
  * `PILean/Euclid/Triangle.lean`
  * exact in any field (weights are squared side lengths)
*
  * Point by translation, central symmetry, reflection in a line, homothety, projection
  * Definition of points by transformation (`\tkzDefPointBy` with `translation`, `symmetry`,
    `reflection`, `homothety`, `projection`)
  * present: `Picture.Geo.reflectPoint`, `Picture.Geo.reflectLine`, `Picture.Geo.homothety`,
    `Picture.Geo.foot`
  * `examples/geometry-reflection`; `examples/geometry-inscribed`
  * exact in any field
*
  * Point by rotation
  * Definition of points by transformation (`rotation`, `rotation in rad`, `rotation with nodes`)
  * present: `Picture.Geo.rotate?`, `Picture.Geo.quarterTurn`
  * `examples/geometry-steiner`; `examples/geometry-times-table`
  * exact for a turn that the field holds; `rotation with nodes`: exact with a root; else floating
*
  * Point by inversion in a circle
  * Definition of points by transformation (`inversion`, `inversion negative`)
  * present: `Picture.Geo.invert`
  * `examples/geometry-chain`
  * exact in any field
*
  * Transformations of several points at once
  * Definition of points by transformation (`\tkzDefPointsBy`)
  * present: `Picture.Geo.Tri.map`; Lean's `List.map` for other points
  * `examples/geometry-reflection`
  * exact
*
  * Point from a vector: collinear, orthogonal, with a given length
  * Defining points using a vector (`\tkzDefPointWith` with `linear`, `orthogonal`, `colinear`, the
    `normed` forms and `K`; `\tkzGetVectxy`)
  * present: `Picture.Geo.quarterTurn`, `Picture.Geo.atDistance?`
  * `examples/geometry-golden`
  * exact in any field; the normed forms: exact with a root, else there is no exact value
*
  * Random points on a segment, line, circle, or in a rectangle or disk
  * Random points (`\tkzDefRandPointOn`)
  * absent; outside the scope: a picture has no randomness
  * none
  * none
*
  * Point on a line or circle at a parameter
  * Point on line or circle (`\tkzDefPointOnLine`, `\tkzDefPointOnCircle`)
  * present: `Picture.Geo.between`, `Picture.Geo.rotate?`
  * `examples/geometry-loci`
  * exact on a line; on a circle: exact by the rational parametrization, or by a turn that the field
    holds; else floating
:::

## Lines and Segments
%%%
tag := "range-table-4-4-2-lines-and-segments"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Line, ray and segment through two points, with extensions
  * Drawing, Draw a straight line (`\tkzDrawLine` with `add`); Draw a segment (`\tkzDrawSegment`)
  * present: `Picture.segment`, `Picture.lineIn`, `Picture.rayIn`
  * `PILeanTest/PanelPlane.lean`
  * exact: the two points, and the two ends on the border of the box
*
  * Dimension line beside a segment, with a label
  * Drawing, Draw a segment (`\tkzDrawSegment` with `dim`)
  * present: `Picture.dimension`
  * `examples/geometry-marks`
  * exact: the two ends and the offset as data; position only for the label
*
  * Perpendicular bisector (mediator)
  * Straight lines (`\tkzDefLine` with `mediator`)
  * present: `Picture.Geo.perpBisector`, `Picture.perpBisectorTrace`
  * `examples/geometry-compass`; `examples/geometry-traces`
  * exact in any field
*
  * Perpendicular and parallel through a point
  * Straight lines (`perpendicular`, `orthogonal`, `parallel`)
  * present: `Picture.Geo.perpendicular`, `Picture.Geo.parallel`
  * `examples/geometry-traces`
  * exact in any field
*
  * Angle bisector, inner and outer
  * Straight lines (`bisector`, `bisector out`)
  * partial: `Picture.Geo.bisector`, `Picture.Geo.outerBisector`; for lengths that the field of the
    picture holds; else the picture has a problem
  * `examples/geometry-traces`
  * exact when the two side lengths are in the field; else there is no exact value
*
  * Altitude, median, symmedian and Euler line of a triangle
  * Straight lines (`altitude`, `symmedian`, `euler`; `\tkzDefLine` has no option for the median,
    which is drawn through the midpoint)
  * present: `Picture.Geo.altitude`, `Picture.Geo.median`, `Picture.Geo.symmedian`,
    `Picture.Geo.eulerLine`
  * `examples/geometry-nine-point`; `examples/geometry-fano`
  * exact in any field
*
  * Tangent to a circle at a point
  * Straight lines (`tangent at`)
  * present: `Picture.Geo.tangentAt`
  * `PILean/Euclid/Circle.lean`
  * exact in any field
*
  * Tangents to a circle from a point
  * Straight lines (`tangent from`)
  * partial: `Picture.Geo.tangents`; for a root that the field of the picture holds; else the
    picture has a problem
  * `examples/geometry-tangents`
  * exact with a root, else there is no exact value
*
  * Common tangents of two circles
  * Special points, Internal and external similitude centers (an example builds the common tangents)
  * present: `Picture.Geo.outerTangents`, `Picture.Geo.innerTangents`
  * `PILean/Euclid/Circle.lean`
  * exact with a root, else there is no exact value
*
  * Radical axis of two circles
  * Miscellaneous and mathematical tools, Radical axis (`\tkzDefRadicalAxis`)
  * present: `Picture.Geo.radicalAxis`
  * `examples/geometry-radical`
  * exact in any field
*
  * Marks on segments and arcs for equal lengths
  * Marking (`\tkzMarkSegment`, `\tkzMarkSegments`, `\tkzMarkArc`)
  * present: `Picture.equalLengths`, `Picture.equalArcs`, `Picture.tickAt`
  * `examples/geometry-compass`; `examples/geometry-parabola`; `PILeanTest/PanelPlane.lean`
  * decidable: two segments carry the same mark only when their squared lengths are equal
*
  * Marks for parallel lines
  * Predefined styles, How to use arrows (arrows on the middle point of a line segment)
  * present: `Picture.parallelMarks`
  * `examples/geometry-marks`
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
  * PILean
  * Where to look
  * What is exact
*
  * Triangle from a base: equilateral, isosceles right, half-equilateral
  * Triangles (`\tkzDefTriangle` with `equilateral`, `isosceles right`, `half`)
  * present: `Picture.Geo.equilateral?`, `Picture.Geo.isoscelesRight`,
    `Picture.Geo.halfEquilateral?`
  * `PILean/Euclid/Triangle.lean`
  * exact: isosceles right in any field; equilateral and half-equilateral with root 3
*
  * Triangle from a base and two angles
  * Triangles (`two angles`)
  * present: `Picture.Geo.triangleOn?`
  * `PILean/Euclid/Triangle.lean`
  * exact when the field holds the two directions; else floating
*
  * Named triangles: 3-4-5, school, the golden kinds, Cheops
  * Triangles (`pythagore`, `pythagoras`, `egyptian`, `school`, `gold`, `euclid`, `golden`,
    `sublime`, `cheops`; `swap` for the other side)
  * partial: `Picture.Geo.rightTriangle`, `Picture.Geo.ofRatios?`, `Picture.Geo.halfEquilateral?`;
    no function has the name of a golden triangle or of the Cheops triangle
  * `examples/geometry-pythagoras`
  * exact: 3-4-5 over the rationals; `school` with root 3; `euclid`, `golden` and `sublime` in the
    fifth cyclotomic integers; `gold` and `cheops` need one more square root: exact in a field that
    holds it, else there is no exact value
*
  * Triangles derived from a triangle: medial, orthic, incentral, intouch, excentral, extouch,
    tangential, symmedial, Euler, Feuerbach
  * Triangles (`\tkzDefSpcTriangle` with `orthic`, `centroid` or `medial`, `in` or `incentral`, `ex`
    or `excentral`, `extouch`, `intouch` or `contact`, `euler`, `symmedial`, `tangential`,
    `feuerbach`)
  * present: `Picture.Geo.medialTriangle`, `Picture.Geo.orthicTriangle`,
    `Picture.Geo.incentralTriangle?`, `Picture.Geo.intouchTriangle?`,
    `Picture.Geo.excentralTriangle?`, `Picture.Geo.extouchTriangle?`,
    `Picture.Geo.tangentialTriangle?`, `Picture.Geo.symmedialTriangle`, `Picture.Geo.eulerTriangle`,
    `Picture.Geo.feuerbachTriangle?`
  * `examples/geometry-nine-point`; `examples/geometry-touching`
  * exact in any field for medial, orthic, tangential, symmedial and Euler; the others as the
    incenter row
*
  * Square, rectangle and parallelogram from points
  * Definition of polygons (`\tkzDefSquare`, `\tkzDefRectangle`, `\tkzDefParallelogram`)
  * present: `Picture.Geo.squareOn`, `Picture.Geo.rectangleOn`, `Picture.Geo.parallelogram`
  * `examples/geometry-pythagoras`; `examples/geometry-marks`
  * exact in any field
*
  * Golden rectangle
  * Definition of polygons (`\tkzDefGoldenRectangle`, `\tkzDefGoldRectangle`)
  * present: `Picture.Geo.goldenRectangle?`
  * `PILean/Euclid/Triangle.lean`
  * exact with root 5
*
  * Regular polygon from center and vertex, or from a side
  * Definition of polygons (`\tkzDefRegPolygon` with `center`, `side`)
  * present: `Picture.Geo.regularPolygon?`, `Picture.Geo.regularPolygonOn?`
  * `examples/geometry-steiner`; `examples/geometry-disk`
  * exact for every number `n` of sides over `PolygonField n` (`Picture.vertex`)
*
  * Draw and fill polygons, polygonal chains
  * Drawing (`\tkzDrawPolygon`, `\tkzDrawPolySeg`); Filling (`\tkzFillPolygon`)
  * present: `Picture.polygon`, `Picture.polyline`, `Picture.polygonOf`
  * `PILean/Picture/Build.lean`; `PILean/Euclid/Draw.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Circle by center and point, or center and radius
  * Circles (`\tkzDefCircle` with `R`); Drawing (`\tkzDrawCircle`, `\tkzDrawCircles`)
  * present: `Picture.circle`, `Picture.disk`, `Picture.Geo.Circ.around`
  * `examples/geometry-radical`
  * exact: center and the point; the radius: exact squared, or exact when given
*
  * Circle on a diameter
  * Circles (`diameter`)
  * present: `Picture.Geo.circleOnDiameter`
  * `PILean/Euclid/Circle.lean`
  * exact in any field
*
  * Circumcircle
  * Circles (`circum`)
  * present: `Picture.Geo.circumcircle`
  * `PILean/Euclid/Circle.lean`
  * exact: center in any field; radius squared in the field
*
  * Incircle and excircles
  * Circles (`in`, `ex`; `\tkzDefProjExcenter`)
  * present: `Picture.Geo.incircle`, `Picture.Geo.excircle`
  * `examples/geometry-touching`
  * as the incenter row
*
  * Nine-point (Euler) circle
  * Circles (`euler` or `nine`)
  * present: `Picture.Geo.ninePointCircle`
  * `examples/geometry-nine-point`
  * exact: center and squared radius in any field; decidable: the nine points lie on it
*
  * Spieker circle
  * Circles (`spieker`)
  * present: `Picture.Geo.spiekerCircle`
  * `PILean/Euclid/Triangle.lean`
  * as the incenter row
*
  * Apollonius circle of two points and a ratio
  * Circles (`apollonius`)
  * present: `Picture.Geo.apollonius`
  * `PILean/Euclid/Circle.lean`
  * exact: center and squared radius in any field, for a rational ratio
*
  * Circle orthogonal to a circle, through one or two points
  * Circles (`orthogonal from`, `orthogonal through`)
  * present: `Picture.Geo.orthogonalCircle`, `Picture.Geo.Circ.orthogonal`
  * `examples/geometry-half-plane`
  * exact: center and squared radius in any field
*
  * Circle by transformation: translation, homothety, reflection, symmetry, projection, rotation,
    inversion
  * Circles by transformation (`\tkzDefCircleBy` with `translation`, `homothety`, `reflection`,
    `symmetry`, `projection`, `rotation`, `inversion`, `inversion negative`)
  * present: `Picture.Geo.Circ.map`, `Picture.Geo.Circ.invert`
  * `examples/geometry-chain`; `examples/geometry-steiner`
  * exact in any field (rotation: for a turn in the field)
*
  * Semicircle
  * Drawing (`\tkzDrawSemiCircle`, `\tkzDrawSemiCircles`)
  * present: `Picture.semicircle`
  * `examples/geometry-chain`
  * exact: the diameter's ends
*
  * Arc by center and two points, or by angles, or by radius
  * Drawing, Drawing arcs (`\tkzDrawArc` with `towards`, `rotate`, `R`, `R with nodes`, `angles`,
    `delta`, `reverse`)
  * present: `Picture.Path.arcTo`, `Picture.Path.arcBy`
  * `examples/geometry-golden`
  * exact: center and end points; by angles: exact when the field holds the turns, else floating
*
  * Sector, drawn and filled
  * Drawing (`\tkzDrawSector`); Filling (`\tkzFillSector`)
  * present: `Picture.sector`
  * `examples/geometry-marks`
  * exact: center and end points
*
  * Filled disk
  * Filling, Coloring a disc (`\tkzFillCircle`)
  * present: `Picture.disk`
  * `PILean/Picture/Build.lean`
  * exact: center and radius
*
  * Regions of two disks: lens, union, difference
  * Clipping different objects (Intersection of disks; done with clips)
  * present: `Picture.lens`, `Picture.diskUnion`, `Picture.diskDifference`
  * `PILeanTest/PanelPlane.lean`
  * exact: the two disks and the operation; the outline of the result: computed and tested; the
    meeting points: exact with a root, else there is no exact value
*
  * Ellipse by center and axes
  * Drawing (`\tkzDrawEllipse`)
  * present: `Picture.ellipse`
  * `PILean/Picture/Build.lean`
  * exact: center and axes
*
  * Conics by focus, directrix and eccentricity; by five points
  * not in tkz-euclide (the companion package tkz-elements: name not confirmed)
  * present: `Picture.Geo.Conic.ofFocus`, `Picture.Geo.Conic.through`
  * `examples/geometry-eccentricities`; `examples/geometry-parabola`; `examples/geometry-loci`
  * exact: the conic's equation in any field; decidable: a given rational point lies on it
*
  * Locus of a point that depends on a parameter
  * Examples (a locus is made by repeated construction; this chapter was not compared)
  * present: `Picture.locus`, `Picture.locusOn`
  * `examples/geometry-loci`
  * exact: each sampled point; the joined curve between samples: illustration
*
  * Power of a point, radical center
  * Miscellaneous and mathematical tools (`\tkzPowerCircle`; Radical axis; the radical center has no
    macro)
  * present: `Picture.Geo.Circ.power`, `Picture.Geo.radicalCenter`
  * `examples/geometry-radical`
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
  * PILean
  * Where to look
  * What is exact
*
  * Intersection of two lines
  * Intersections (`\tkzInterLL`)
  * present: `Picture.Geo.Line.meet?`
  * `examples/geometry-desargues`
  * exact in any field; decidable: parallel lines are refused
*
  * Intersection of a line and a circle
  * Intersections (`\tkzInterLC` with `N`, `R`, `with nodes`)
  * present: `Picture.Geo.Line.meets?`
  * `PILean/Euclid/Circle.lean`
  * exact with a root; else there is no exact value; tangent and apart are told apart only when
    decided
*
  * Intersection of two circles
  * Intersections (`\tkzInterCC` with `N`, `R`, `with nodes`)
  * present: `Picture.Geo.Circ.meets?`
  * `examples/geometry-compass`
  * exact with a root; else there is no exact value
*
  * Test if two circles meet, if points are collinear, if lines are orthogonal
  * Intersections (`\tkzTestInterCC`, `\tkzTestInterLC`); Miscellaneous and mathematical tools
    (`\tkzIsLinear`, `\tkzIsOrtho`)
  * present: `Picture.Geo.collinear`, `Picture.Geo.isRightAngle`, `Picture.Geo.Circ.touches`
  * `examples/geometry-desargues`; `examples/geometry-steiner`
  * decidable in any field
*
  * Which of the two intersection points (order by side)
  * Intersections (options `common`, `near`; the documented order rule)
  * present: `Picture.Geo.Circ.meets?`, `Picture.Geo.Line.side`
  * `PILean/Euclid/Circle.lean`; `PILean/Euclid/Line.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Angle mark: arc, double and triple arcs, with ticks
  * Marking (`\tkzMarkAngle` with `arc`, `size`, `mark`, `mksize`, `mkcolor`, `mkpos`;
    `\tkzMarkAngles`)
  * present: `Picture.angleMark`, `Picture.equalAngles`, `Picture.tickedAngles`
  * `examples/geometry-inscribed`; `examples/geometry-traces`
  * exact: the three points; decidable: equal marks only for angles with equal exact squared cosine,
    sign of the cosine and orientation
*
  * Right-angle mark: the square kind, and the arc with a dot
  * Marking (`\tkzMarkRightAngle` with `german`, `size`; `\tkzMarkRightAngles`)
  * present: `Picture.rightAngle`, `Picture.rightAngleDot`
  * `examples/geometry-tangents`; `examples/geometry-golden`
  * decidable: only when the dot product is zero
*
  * Filled angle
  * Filling (`\tkzFillAngle`, `\tkzFillAngles`)
  * present: `Picture.fillAngle`
  * `examples/geometry-marks`
  * exact: the three points
*
  * Angle label
  * Labelling angles (`\tkzLabelAngle`, `\tkzLabelAngles`)
  * present: `Picture.angleLabel`
  * `PILean/Euclid/Draw.lean`
  * position only
*
  * Measure of an angle or of a slope, as a number
  * Angles (`\tkzFindAngle`, `\tkzGetAngle`, `\tkzFindSlopeAngle`)
  * partial: `Picture.cosineSq`; the square of the cosine; there is no function that gives the angle
    as a number
  * `PILean/Euclid/Draw.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Compass trace (a short arc through a point)
  * Using the compass (`\tkzCompass`, `\tkzCompasss` with `delta`, `length`)
  * present: `Picture.compass`
  * `examples/geometry-compass`; `examples/geometry-golden`
  * exact: the center and the point; the extent of the trace: choice only
*
  * Construction traces of a line or of a transformation
  * The Show (`\tkzShowLine`, `\tkzShowTransformation`)
  * partial: `Picture.bisectorTrace`, `Picture.perpBisectorTrace`, `Picture.perpendicularTrace`,
    `Picture.parallelTrace`; for lines; not for a transformation
  * `examples/geometry-traces`
  * exact: the traced centers and points
*
  * Draw and style points
  * Drawing (`\tkzDrawPoint`, `\tkzDrawPoints` with `shape`, `size`, `color`)
  * present: `Picture.dot`, `Picture.points`, `Picture.Elem.paint`
  * `PILean/Picture/Build.lean`; `PILean/Axes/Series.lean`
  * choice only for the marker; exact: the point
*
  * Point labels with a side, and automatic sides
  * Labelling points (`\tkzLabelPoint`, `\tkzLabelPoints`, `\tkzAutoLabelPoints`)
  * present: `Picture.Elem.label`, `Picture.Side.auto`
  * `PILean/Picture/Build.lean`; `PILean/Picture/Basic.lean`
  * position only
*
  * Labels of segments, lines, circles and arcs
  * Labelling segments, lines, circles and arcs (`\tkzLabelSegment`, `\tkzLabelLine`,
    `\tkzLabelCircle`, `\tkzLabelArc`)
  * present: `Picture.labelBeside`, `Picture.dimension`, `Picture.angleLabel`, `Picture.Elem.label`
  * `PILean/Panel/Plane.lean`; `PILean/Euclid/Draw.lean`
  * position only
*
  * Clip to the frame, to a polygon, a circle or a sector; clip outside
  * Controlling the bounding box (`\tkzClip`); Clipping different objects (`\tkzClipPolygon`,
    `\tkzClipCircle`, `\tkzClipSector`, with `out`; reverse clip)
  * present: `Picture.Elem.clip`, `Picture.Elem.clipOut`
  * `PILean/Picture/Build.lean`
  * exact: the clip path
*
  * Frame, bounding box, axes and grid of a figure
  * Controlling the bounding box (`\tkzInit`, `\tkzShowBB`, `\tkzClipBB`); the grid and the axes are
    macros of the companion package tkz-base (`\tkzGrid`; `\tkzAxeXY`: name not confirmed)
  * present: `Picture.frame`, `Picture.grid`, `Picture.Axes.plot`
  * `PILean/Picture/Basic.lean`; `PILean/Picture/Build.lean`
  * exact: the box as data
*
  * Length of a segment as a number; copy a length
  * Miscellaneous tools (`\tkzCalcLength`, `\tkzGetLength`, `\tkzDuplicateSegment`)
  * partial: `Picture.Geo.atDistance?`, `Picture.decimalText`; a length can be copied; there is no
    function that gives a length as a number
  * `PILean/Euclid/Line.lean`; `PILean/Axes/Basic.lean`
  * exact: the squared length; the length with a root, else there is no exact value
*
  * Dot product, slope and collinearity as numbers
  * Miscellaneous tools (`\tkzDotProduct`, `\tkzIsLinear`)
  * present: `Picture.Geo.collinear`, `Picture.Geo.Line.dir`
  * `examples/geometry-desargues`
  * exact and decidable in any field
*
  * Styles for points, lines, arcs, compass traces and labels
  * Predefined styles (`\tkzSetUpPoint`, `\tkzSetUpLine`, `\tkzSetUpArc`, `\tkzSetUpCompass`,
    `\tkzSetUpLabel`, `\tkzSetUpStyle`)
  * present: `Picture.styles`, `Picture.Elem.use`, `Picture.Theme.named`
  * `PILean/Picture/Basic.lean`; `PILean/Picture/Build.lean`
  * choice only
*
  * Coordinates of a point as numbers, and swapped names of points
  * Miscellaneous and mathematical tools (`\tkzGetPointCoord`, `\tkzSwapPoints`)
  * present: `Picture.Coord.pt`; the points are Lean values
  * `PILean/Picture/Basic.lean`
  * exact
*
  * Protractor pictogram
  * Protractor (`\tkzProtractor`)
  * absent; outside the scope: pictograms of instruments, not constructions
  * none
  * none
*
  * Layout checks: overlapping labels, points too near a curve, contrast
  * not in tkz-euclide (PILean's own)
  * present: `Plane.Check`, `Picture.crowded`
  * `PILean/Plane/Check.lean`; `PILean/Panel/Crowded.lean`
  * tested only
*
  * Recorded incidences: a point on or inside an element
  * not in tkz-euclide (PILean's own)
  * present: `Picture.Geo.Line.contains`, `Picture.Geo.Circ.contains`
  * `PILean/Euclid/Line.lean`; `PILean/Euclid/Circle.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Dynkin diagrams of finite and affine types
  * dynkin-diagrams
  * present: `Algebra.Cartan.draw`, `Algebra.DynkinType`
  * `examples/picture-algebra-finite-types`; `examples/picture-algebra-affine-types`;
    `examples/picture-algebra-other-diagrams`
  * exact: nodes, bond multiplicities and arrow directions are those of the Cartan matrix, which is
    read back from them; decidable: a Cartan matrix, its type; the places: illustration
*
  * Root systems of rank 2 with chambers
  * rank-2-roots
  * present: `Algebra.Rank2`
  * `examples/picture-algebra-root-systems`; `examples/picture-algebra-more-root-systems`
  * exact: every root, in the rationals with root 3 where needed
*
  * Weight diagrams of rank 2
  * rank-2-roots
  * present: `Algebra.Rank2.weightDiagram`
  * `examples/picture-algebra-weights`
  * exact: the places of the weights; decidable: the multiplicities add up to the dimension and are
    equal on the orbits of the Weyl group
*
  * Knots from a stored table of diagrams
  * knots; spath3
  * present: `Topology.knot`, `Topology.link`, `Topology.LinkDiagram`; the prime knots and links
    with at most seven crossings
  * `examples/picture-topology-knots`; `examples/picture-topology-knot-table`
  * exact: the crossings (which strand is over), their signs, the Jones polynomial; the curve
    shapes: illustration; the type of the knot: tested by invariants
*
  * Torus knots
  * knots (by a parametric curve)
  * present: `Topology.torusKnot`
  * `examples/picture-topology-torus-knots`
  * exact: the parameters and the crossings with their signs; the curve: illustration
*
  * Knot laid out from an arbitrary code
  * no TikZ package does this
  * absent; outside the scope: the diagrams come from a table or from data of the author
  * none
  * none
*
  * Braids
  * braids
  * present: `Topology.BraidWord`, `Topology.BraidWord.diagram`, `Topology.BraidWord.closure`
  * `examples/picture-topology-braid`
  * exact: the braid word, the sign of the crossing of each letter; decidable: the permutation of
    the strands
*
  * String diagrams of monoidal categories
  * no single standard package (drawn with TikZ nodes and curves)
  * present: `Algebra.StringDiagram`
  * `examples/picture-algebra-monoid-laws`; `examples/picture-algebra-duals-braids`
  * exact: the boxes, the wires and which ends each strand joins; wire shapes: illustration; that
    two diagrams are isotopic is not claimed
*
  * Young diagrams and tableaux
  * ytableau; youngtab
  * present: `Diagram.YoungShape`, `Diagram.Tableau`
  * `PILean/Diagram/Young.lean`
  * exact: the cells and entries
*
  * Skew shapes and colored cells in tableaux
  * ytableau
  * partial: `Diagram.Polyomino`; a skew shape as a set of cells; its cells have no colors of their
    own
  * `PILean/Diagram/Path.lean`
  * exact: the cells
*
  * Plane lattices with a fundamental domain
  * no special package
  * present: `Diagram.PlaneLattice`
  * `PILean/Diagram/Lattice.lean`
  * exact: the dots are the lattice points of the window
*
  * Euclidean tilings: regular, lozenge, domino
  * no special package
  * partial: `Diagram.Polyomino`, `Picture.polygon`; no function makes a tiling
  * `PILean/Diagram/Path.lean`; `PILean/Picture/Build.lean`
  * exact: every tile's vertices; decidable: tiles cover the region with no overlap, for polygons on
    a lattice
*
  * Hyperbolic tilings in the disk
  * no special package
  * present: `Hyperbolic.Modular.drawTilingDisk`, `Hyperbolic.Disk.regular?`; the tiling by the
    modular group; a regular polygon can be placed by hand
  * `PILean/Hyperbolic/Modular.lean`; `PILean/Hyperbolic/Disk.lean`
  * illustration
*
  * Modular fundamental domain
  * no special package
  * present: `Hyperbolic.Modular.domain`, `Hyperbolic.Modular.drawTile`,
    `Hyperbolic.Modular.drawTiling`
  * `PILean/Hyperbolic/Modular.lean`
  * exact: the boundary lines and the arc of the unit circle (its corners need root 3); the tiling
    beyond the domain: illustration
*
  * Fractals by iterated function systems and L-systems
  * lindenmayersystems; fractal decorations
  * absent
  * none
  * none
*
  * Fractals by escape time (Mandelbrot and Julia sets)
  * no TikZ package (rendered outside)
  * absent; the author can compute the pixels of a `Picture.raster`
  * none
  * none
*
  * Automata and transition diagrams
  * automata library
  * present: `Logic.Automaton`
  * `examples/picture-logic-machines`; `examples/picture-logic-silent-moves`
  * exact: the transitions; decidable: accepts or rejects a given word
*
  * Simplicial complexes
  * no special package
  * present: `Topology.SimplicialComplex`
  * `examples/picture-topology-star-link`; `examples/picture-topology-subdivision`
  * exact: the faces drawn are the faces of the data, closed under taking faces; decidable: the
    star, the link, the Euler characteristic, no overlaps
*
  * Feynman-style graphs
  * tikz-feynman
  * absent; outside the scope: a convention of physics with its own layout; decorations draw wavy
    and curled lines
  * none
  * none
*
  * Circuits and physics pictures
  * circuitikz; tikz optics and physics packages
  * absent; outside the scope: drawings of apparatus, not of mathematics
  * none
  * none
*
  * Number lines with intervals
  * no special package (tkz-fct, hand drawing)
  * present: `Picture.numberLine`, `Picture.disk`
  * `PILean/Axes/Basic.lean`; `PILean/Picture/Build.lean`
  * exact: every marked point and whether each end is open or closed
*
  * Venn diagrams of up to three sets
  * venndiagram
  * present: `Diagram.SetSystem.venn`, `Logic.venn`
  * `examples/picture-logic-venn-three`; `examples/picture-logic-venn-two`
  * exact: the elements and the sets that hold them; a shaded region: its arcs, over ℚ(√3)
*
  * Permutations: one-line, two-line, matrix, cycles, wiring
  * no special package
  * present: `Diagram.FinPerm`
  * `PILean/Diagram/Perm.lean`
  * exact: the crossings are the inversions
*
  * Quivers with representations
  * tikz-cd; quiver (an editor)
  * present: `Diagram.FinQuiver`
  * `PILean/Diagram/Quiver.lean`
  * exact: vertices and arrows
*
  * Posets and lattices (Hasse diagrams)
  * no special package
  * present: `Diagram.FinPoset`, `Logic.hasse`
  * `examples/picture-logic-divisors`
  * exact: the edges are the covering pairs
*
  * Graph drawings of named graphs
  * tkz-graph; tkz-berge
  * partial: `Diagram.FinGraph`, `Graph.circularLayout`; the edges are written as data
  * `PILean/Diagram/Graph.lean`; `PILean/Graph/Simple.lean`
  * exact: the edges are the graph's
*
  * Trees of derivations and of syntax
  * forest; qtree
  * present: `Logic.Derivation`, `Logic.SyntaxTree`
  * `examples/picture-logic-natural-deduction`; `examples/picture-logic-sequents`;
    `examples/picture-logic-syntax-trees`
  * exact: the parent links; decidable: each rule by a checker of the user, and each branch by a
    grammar; position only for boxes
*
  * Lattice paths and Dyck paths
  * no special package
  * present: `Diagram.LatticePath`
  * `PILean/Diagram/Path.lean`
  * exact: the steps
*
  * Polyominoes
  * no special package
  * present: `Diagram.Polyomino`
  * `PILean/Diagram/Path.lean`
  * exact: the cells
*
  * Grids of numbers (sieve, residues, spirals)
  * no special package
  * present: `Diagram.CellPlot`, `Diagram.ulamWalk`
  * `PILean/Diagram/Sequence.lean`
  * exact: every cell and whether it is marked
*
  * Zeros and poles of a rational function
  * no special package
  * present: `Diagram.RationalPlot`
  * `PILean/Diagram/ZeroPole.lean`
  * exact: the roots that the data give, with their multiplicities
*
  * Phase and domain coloring
  * no TikZ package (rendered outside)
  * present: `Raster.DomainColouring`
  * `PILean/Raster/DomainColouring.lean`
  * illustration: the raster; exact: the overlay
*
  * Commutative diagrams
  * tikz-cd
  * present: `Diagram.CommDiagram`
  * `PILean/Diagram/CommDiagram.lean`
  * see Table 3
*
  * Cayley tables and Cayley graphs
  * no special package
  * present: `Diagram.FinMagma.table`, `Diagram.FinMagma.cayley`
  * `PILean/Diagram/Group.lean`
  * exact: the products and the generators
*
  * Surfaces as polygons with identified edges
  * no special package
  * present: `Topology.EdgeWord`
  * `examples/picture-topology-polygons`
  * exact: the edge word as data; decidable: the classes of the corners, the Euler characteristic,
    the orientation
*
  * Pictures of proofs without words (dissections)
  * no special package
  * present: `Picture.polygon`, `Picture.Geo.squareOn`
  * `examples/geometry-pythagoras`
  * exact: the pieces; decidable: equal areas by exact arithmetic
*
  * Reidemeister moves
  * knots; spath3
  * present: `Topology.reidemeister1`, `Topology.reidemeister2`, `Topology.reidemeister3`
  * `examples/picture-topology-moves`
  * exact: the ends and the crossings of the two sides, the Kauffman bracket; the curve shapes:
    illustration
*
  * Surfaces with handles, and cobordisms, as line drawings
  * no special package
  * present: `Topology.ClosedSurface`, `Topology.Cobordism`
  * `examples/picture-topology-surfaces`; `examples/picture-topology-cobordisms`
  * exact: the numbers of handles, crosscaps, pieces and circles; the lines: illustration
*
  * Covering spaces
  * no special package
  * present: `Topology.RoseCover`, `Topology.drawCircleCover`, `Topology.drawHelix`,
    `Topology.drawEvenlyCovered`
  * `examples/picture-topology-coverings`; `examples/picture-topology-circle-covers`
  * exact: the lifts of a covering of a wedge of circles; decidable: connected, regular; the helix
    and the stack of disks: illustration
*
  * Lattices of subgroups and of fields with their degrees
  * no special package
  * present: `Algebra.IndexLattice`, `Diagram.FinMagma.subgroupLattice`
  * `examples/picture-algebra-galois`; `examples/picture-algebra-subgroups`;
    `examples/picture-algebra-symmetric-group`
  * exact: the covers and the degrees; decidable: the sets are subgroups, the order is a lattice,
    the degrees multiply; the names of fields are not checked
*
  * Pages of a spectral sequence
  * spectralsequences; sseq
  * present: `Algebra.SpectralSequence`
  * `examples/picture-algebra-circle-bundle`; `examples/picture-algebra-path-fibration`;
    `examples/picture-algebra-gradings`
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
(`Scene.at`). Between two key times, a browser shows its own interpolation. Tests examine that
interpolation. A video frame is the picture at the time that you get when you divide the frame
number by the frame rate.

## The Example Gallery
%%%
tag := "range-table-6-6-1-the-example-gallery"
%%%

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * ManimCELogo: shapes and a formula letter composed into a mark (a still)
  * Example Gallery, Basic Concepts
  * partial: `Picture.disk`, `Picture.polygon`, `Picture.node`; the parts are present; the
    repository has no such example
  * `PILean/Picture/Build.lean`
  * exact: the shapes; position only for the letter
*
  * BraceAnnotation: a segment with a brace and two labels
  * Example Gallery, Basic Concepts
  * present: `Picture.brace`, `Picture.Elem.label`
  * `PILean/Picture/Build.lean`
  * exact: the segment and the brace's ends; position only for labels
*
  * VectorArrow: an arrow on a number plane with labels
  * Example Gallery, Basic Concepts
  * partial: `Picture.grid`, `Picture.arrow`, `Picture.Elem.label`; the parts are present; the
    repository has no such example
  * `PILean/Picture/Build.lean`
  * exact: the vector and the grid lines
*
  * GradientImageFromArray: a raster made from an array, in a frame
  * Example Gallery, Basic Concepts
  * partial: `Picture.raster`, `Picture.frame`; the parts are present; the repository has no such
    example
  * `PILean/Picture/Build.lean`; `PILean/Picture/Basic.lean`
  * exact: the pixel array as data (integers) and its frame; the drawn raster: illustration
*
  * BooleanOperations: union, intersection, difference and exclusion of two ellipses
  * Example Gallery, Basic Concepts
  * present: `Picture.Path.op`, `Picture.BoolOp`
  * `PILean/Picture/Basic.lean`
  * exact: the operands and the operation; the outline of the result is computed for two disks only,
    so for the ellipses of this scene it is an illustration
*
  * PointMovingOnShapes: a circle grows, a dot moves along it and turns about a point
  * Example Gallery, Animations
  * present: `Scene.along`, `Scene.turnAbout`
  * `PILeanTest/Scenes.lean`
  * exact: the pose at rational times for turns; along a path by its length: floating
*
  * MovingAround: a square shifts, changes color, scales and rotates in turn
  * Example Gallery, Animations
  * present: `Scene.slide`, `Scene.paint`, `Scene.scale`, `Scene.turn`
  * `PILeanTest/Scenes.lean`
  * exact: the poses; choice only for the colors
*
  * MovingAngle: a line turns, an angle mark and its label follow a tracked value
  * Example Gallery, Animations
  * partial: `Scene.turn`, `Picture.angleMark`; the parts are present; the repository has no such
    example
  * `PILean/Scene/Build.lean`; `PILean/Picture/Build.lean`
  * exact: the pose at rational times when the tracked turn is rational; position only for the label
*
  * MovingDots: two dots move, a line between them follows
  * Example Gallery, Animations
  * present: `Scene.trackers`, `Scene.slide`
  * `PILeanTest/Scenes.lean`
  * exact: the ends of the line are the dots at every rational time
*
  * MovingGroupToDestination: a group shifts so that one member reaches a target
  * Example Gallery, Animations
  * present: `Scene.slide`
  * `PILeanTest/Scenes.lean`
  * exact: the shift vector is the difference of the two points
*
  * MovingFrameBox: a box moves from one part of a formula to another
  * Example Gallery, Animations
  * present: `Scene.part`, `Scene.slide`
  * `PILeanTest/Morphs.lean`
  * position only: the box is the fit of the box of the named part, whatever the measure gives for
    it; the glyphs: not exact
*
  * RotationUpdater: a line turns one way, then the other, by an updater
  * Example Gallery, Animations
  * present: `Scene.turn`
  * `PILeanTest/Scenes.lean`
  * exact: the turn at every rational time
*
  * PointWithTrace: a moving dot leaves its path behind it
  * Example Gallery, Animations
  * present: `Scene.trail`, `Scene.trailOf`
  * `PILeanTest/SceneCamera.lean`
  * exact: the trail is the path of the point up to the time, for piecewise-linear and circular
    moves; illustration: a trail with a part that is sampled, where moves overlap, or a tracked
    value or another element moves the point
*
  * SinAndCosFunctionPlot: axes, two curves, labels, a vertical line (a still)
  * Example Gallery, Plotting with Manim
  * partial: `Picture.Axes.plot`, `Picture.curve`, `Picture.Axis.pi`; the parts are present; the
    repository has no such example
  * `PILean/Axes/Basic.lean`; `PILean/Axes/Series.lean`
  * illustration: the curves
*
  * ArgMinExample: a dot slides on a curve to its minimum
  * Example Gallery, Plotting with Manim
  * present: `Scene.trackers`, `Scene.Rate`
  * `PILeanTest/Scenes.lean`
  * exact: the dot is on the graph at rational times for a rational function
*
  * GraphAreaPlot: two curves, an area between them, Riemann rectangles (a still)
  * Example Gallery, Plotting with Manim
  * partial: `Picture.area`, `Picture.bars`, `Picture.curve`; the parts are present; the repository
    has no such example
  * `PILean/Axes/Series.lean`
  * exact: the rectangles for rational data; the curves: illustration
*
  * PolygonOnAxes: a rectangle under a hyperbola changes with a tracked value
  * Example Gallery, Plotting with Manim
  * present: `Scene.trackers`, `Picture.Axes.plot`
  * `PILeanTest/Scenes.lean`
  * exact: the corner is on the hyperbola and the area is constant, at every rational time
*
  * HeatDiagramPlot: a line graph through data points with axis labels (a still)
  * Example Gallery, Plotting with Manim
  * partial: `Picture.curve`, `Picture.points`, `Picture.Axes.plot`; the parts are present; the
    repository has no such example
  * `PILean/Axes/Series.lean`; `PILean/Axes/Basic.lean`
  * exact: the data points
*
  * FollowingGraphCamera: the camera zooms in and follows a dot along a curve
  * Example Gallery, Special Camera Settings
  * present: `Scene.follow`, `Scene.zoom`
  * `PILeanTest/SceneCamera.lean`
  * exact: the center of the view is that of the object at every rational time when the field holds
    it; else floating (the row of the clip has the reason `follow`)
*
  * MovingZoomedSceneAround: a zoomed inset of a region, moved and scaled
  * Example Gallery, Special Camera Settings
  * partial: `Scene.inset`, `Scene.zoom`; the region moves and is scaled; the box on the page does
    not move
  * `PILeanTest/SceneCamera.lean`
  * exact: the region and the scale as data
*
  * FixedInFrameMObjectTest: text fixed in the frame of a 3D scene
  * Example Gallery, Special Camera Settings
  * absent; outside the scope: no 3D
  * none
  * none
*
  * ThreeDLightSourcePosition: a lit sphere
  * Example Gallery, Special Camera Settings
  * absent; outside the scope: no 3D
  * none
  * none
*
  * ThreeDCameraRotation: the camera turns about 3D axes
  * Example Gallery, Special Camera Settings
  * absent; outside the scope: no 3D
  * none
  * none
*
  * ThreeDCameraIllusionRotation: a small camera wobble
  * Example Gallery, Special Camera Settings
  * absent; outside the scope: no 3D
  * none
  * none
*
  * ThreeDSurfacePlot: a surface over 3D axes
  * Example Gallery, Special Camera Settings
  * absent; outside the scope: no 3D
  * none
  * none
*
  * OpeningManim: a title and a formula are written, changed to a new title, a grid appears and is
    warped
  * Example Gallery, Advanced Projects
  * partial: `Scene.write`, `Scene.morph`; without the warp of the grid
  * `PILeanTest/Morphs.lean`
  * position only: the formula; exact: the lines of the grid
*
  * SineCurveUnitCircle: a dot goes round a circle and its height draws a sine curve
  * Example Gallery, Advanced Projects
  * partial: `Scene.trackers`, `Scene.trail`; the parts are present; the repository has no such
    example
  * `PILean/Scene/Basic.lean`; `PILean/Scene/Build.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Create and Uncreate: a path is drawn progressively
  * `animation.creation`
  * present: `Scene.create`, `Scene.uncreate`
  * `PILeanTest/Scenes.lean`
  * exact: the drawn fraction at rational times; its end point on a curve: illustration
*
  * Write and Unwrite: text or a formula is written stroke by stroke
  * `animation.creation`
  * present: `Scene.write`, `Scene.unwrite`
  * `PILeanTest/Morphs.lean`
  * choice only: the order of the parts; illustration: the strokes
*
  * DrawBorderThenFill
  * `animation.creation`
  * present: `Scene.borderThenFill`, `Scene.create`
  * `PILeanTest/Scenes.lean`; `PILeanTest/SceneCamera.lean`
  * exact: the two phases and their times
*
  * ShowIncreasingSubsets, ShowSubmobjectsOneByOne
  * `animation.creation`
  * present: `Scene.lagged`, `Scene.appear`, `Scene.vanish`
  * `PILeanTest/Scenes.lean`
  * exact: which elements are shown at each rational time
*
  * AddTextLetterByLetter, RemoveTextLetterByLetter, AddTextWordByWord, TypeWithCursor,
    UntypeWithCursor
  * `animation.creation`
  * partial: `Scene.lagged`, `Scene.appear`; over the parts of a text; no cursor
  * `PILeanTest/Morphs.lean`
  * exact: which parts are shown at each time
*
  * SpiralIn
  * `animation.creation`
  * present: `Scene.spiralIn`
  * `PILeanTest/SceneCamera.lean`
  * exact: the moves at every rational time, as data; floating: the turns that the field does not
    hold
*
  * ShowPartial
  * `animation.creation`
  * present: `Scene.trim`
  * `PILeanTest/Scenes.lean`
  * exact: the two fractions
*
  * FadeIn and FadeOut, with shift and scale
  * `animation.fading`
  * present: `Scene.fadeIn`, `Scene.fadeOut`
  * `PILeanTest/Scenes.lean`
  * exact: the opacity at rational times; choice only for how it looks
*
  * GrowFromCenter, GrowFromPoint, GrowFromEdge, GrowArrow, SpinInFromNothing
  * `animation.growing`
  * present: `Scene.growFrom`, `Scene.growArrow`, `Scene.spinIn`
  * `PILeanTest/Scenes.lean`; `PILeanTest/SceneCamera.lean`
  * exact: the scale factor and its center at rational times
*
  * Transform, ReplacementTransform, TransformFromCopy
  * `animation.transform`
  * present: `Scene.morph`, `Scene.replace`, `Scene.copyTo`
  * `PILeanTest/Morphs.lean`
  * exact: the two end pictures; the shapes between them: illustration
*
  * ClockwiseTransform, CounterclockwiseTransform
  * `animation.transform`
  * present: `Scene.Clip.turning`
  * `PILeanTest/Morphs.lean`
  * exact: the ends; illustration between
*
  * MoveToTarget, ApplyMethod, the `.animate` syntax
  * `animation.transform`
  * present: `Scene.slide`, `Scene.scaleAbout`, `Scene.turnAbout`
  * `PILeanTest/Scenes.lean`
  * exact: the target pose
*
  * ApplyMatrix
  * `animation.transform`
  * present: `Scene.applyMatrix`
  * `PILeanTest/Scenes.lean`
  * exact: at time t the map is the combination of the identity and the matrix
*
  * ApplyFunction: the object changes to the result of a function on the whole object
  * `animation.transform`
  * partial: `Scene.become`, `Scene.morph`; the author gives the result of the function
  * `PILeanTest/Morphs.lean`
  * exact: the two ends; the shapes between them: illustration
*
  * ApplyPointwiseFunctionToCenter: the object moves as its center is mapped
  * `animation.transform`
  * present: `Scene.slide`
  * `PILeanTest/Scenes.lean`
  * exact: the shift vector, for a function over the field
*
  * ApplyPointwiseFunction, ApplyComplexFunction: every point of an object is mapped by a function
  * `animation.transform`
  * absent; outside the scope: no warps
  * none
  * none
*
  * TransformAnimations: one animation changes into another
  * `animation.transform`
  * absent; outside the scope: a morph between two running animations is outside the scene model
  * none
  * none
*
  * FadeToColor
  * `animation.transform`
  * present: `Scene.paint`
  * `PILean/Scene/Build.lean`
  * choice only
*
  * ScaleInPlace, ShrinkToCenter, Restore
  * `animation.transform`
  * present: `Scene.scale`, `Scene.shrinkTo`, `Scene.Clip.reverse`
  * `PILeanTest/Scenes.lean`
  * exact
*
  * Swap, CyclicReplace
  * `animation.transform`
  * partial: `Scene.slide`; one slide for each object
  * `PILeanTest/Scenes.lean`
  * exact: the permutation of the places
*
  * FadeTransform, FadeTransformPieces
  * `animation.transform`
  * present: `Scene.Clip.fading`, `Scene.Clip.fadingPieces`
  * `PILeanTest/Morphs.lean`
  * exact: the ends; illustration between
*
  * TransformMatchingTex
  * `animation.transform_matching_parts`
  * present: `Scene.matchTo`, `Scene.formula`
  * `PILeanTest/Morphs.lean`
  * exact: the pairs of part names that the scene states; that the typeset formula has parts of
    those names: tested only; position only for the ends; illustration between
*
  * TransformMatchingShapes
  * `animation.transform_matching_parts`
  * present: `Scene.matchTo`
  * `PILeanTest/Morphs.lean`
  * choice only: the build computes the matching from the glyph outlines; illustration between
*
  * MoveAlongPath
  * `animation.movement`
  * present: `Scene.along`, `Scene.alongPart`
  * `PILeanTest/Scenes.lean`
  * exact on line segments and on circles by exact turns; by the length of a curve: floating
*
  * Homotopy, ComplexHomotopy, SmoothedVectorizedHomotopy, PhaseFlow: an object is deformed point by
    point over time
  * `animation.movement`
  * absent; outside the scope: no warps; `PhaseFlow` moves every point of an object along a vector
    field, which is a warp
  * none
  * none
*
  * Rotate and Rotating
  * `animation.rotation`
  * present: `Scene.turn`, `Scene.turnAbout`
  * `PILeanTest/Scenes.lean`
  * exact: the turn at every rational time, as a fraction of a full turn
*
  * Indicate, Flash, FocusOn, Circumscribe, ShowPassingFlash, ApplyWave, Wiggle, Blink
  * `animation.indication`
  * present: `Scene.indicate`, `Scene.flash`, `Scene.focusOn`, `Scene.circumscribe`,
    `Scene.passingFlash`, `Scene.wave`, `Scene.wiggle`, `Scene.blink`
  * `examples/wave`; `PILeanTest/Scenes.lean`; `PILeanTest/SceneCamera.lean`
  * choice only: which element is indicated and when; illustration: the effect
*
  * ShowPassingFlashWithThinningStrokeWidth
  * `animation.indication`
  * absent; outside the scope: a stroke of varying width is not in the core; ShowPassingFlash covers
    the use
  * none
  * none
*
  * Broadcast
  * `animation.specialized`
  * present: `Scene.broadcast`
  * `PILeanTest/SceneCamera.lean`
  * illustration
*
  * ChangingDecimal, ChangeDecimalToValue, DecimalNumber and Variable displays
  * `animation.numbers`
  * present: `Scene.readout`, `Scene.number`
  * `PILeanTest/SceneCamera.lean`
  * exact: the displayed value at each stated time is the tracked value rounded by a stated rule; in
    video and GIF each frame shows the value of its time; on the web the display changes in steps
*
  * TracedPath
  * `animation.changing`
  * present: `Scene.trail`, `Scene.trailOf`
  * `PILeanTest/SceneCamera.lean`
  * exact, as in the PointWithTrace row
*
  * AnimatedBoundary
  * `animation.changing`
  * absent; outside the scope: a cycle of colors outside the named theme colors
  * none
  * none
*
  * ValueTracker
  * `mobject.value_tracker`
  * present: `Scene.trackers`
  * `PILeanTest/Scenes.lean`
  * exact: the value at rational times (a rational function of time for exact rates)
*
  * Updaters, `always_redraw`, `always_rotate`, `always_shift`
  * `animation.updaters.update` (UpdateFromFunc, UpdateFromAlphaFunc, MaintainPositionRelativeTo);
    `animation.updaters.mobject_update_utils`
  * present: `Scene.trackers`, `Scene.derived`
  * `PILeanTest/Scenes.lean`
  * exact: the values, and the element that the author's function gives at every rational time
*
  * AnimationGroup
  * `animation.composition`
  * present: `Scene.together`
  * `PILeanTest/Scenes.lean`
  * exact: start and end time of every clip
*
  * Succession
  * `animation.composition`
  * present: `Scene.seq`, `Scene.play`
  * `PILeanTest/Scenes.lean`
  * exact: the times of the clips
*
  * LaggedStart and LaggedStartMap
  * `animation.composition`
  * present: `Scene.lagged`
  * `PILeanTest/Scenes.lean`
  * exact: each start time
*
  * Wait and Add
  * `animation.animation`
  * present: `Scene.wait`, `Scene.appear`, `Scene.vanish`
  * `PILeanTest/Scenes.lean`
  * exact: the times
*
  * ChangeSpeed
  * `animation.speedmodifier`
  * present: `Scene.Clip.speed`, `Scene.Clip.during`, `Scene.Clip.rate`
  * `PILeanTest/Scenes.lean`
  * exact for polynomial rates
*
  * Rate functions that are polynomials in Manim: `linear`, `smoothstep`, `smootherstep`,
    `smoothererstep`, `running_start`, `lingering`, and the wrappers `squish_rate_func` and
    `not_quite_there`
  * `utils.rate_functions`
  * present: `Scene.Rate.linear`, `Scene.Rate.smooth`, `Scene.Rate.smoother`,
    `Scene.Rate.smoothest`, `Scene.Rate.runningStart`, `Scene.Rate.lingering`, `Scene.Rate.squish`,
    `Scene.Rate.scaled`
  * `PILeanTest/Scenes.lean`
  * exact: progress at every rational time
*
  * Rate functions that Manim builds on a sigmoid: `smooth`, `rush_into`, `rush_from`,
    `double_smooth`, `there_and_back`, `there_and_back_with_pause`, `wiggle`
  * `utils.rate_functions`
  * present: `Scene.Rate.smooth`, `Scene.Rate.rushInto`, `Scene.Rate.rushFrom`,
    `Scene.Rate.doubleSmooth`, `Scene.Rate.thereAndBack`, `Scene.Rate.thereAndBackWithPause`,
    `Scene.Rate.wiggle`; polynomials of the same shape: the values are not those of Manim
  * `PILeanTest/Scenes.lean`
  * exact: progress of PILean's rate at every rational time
*
  * Standard easing family by polynomials: quad, cubic, quart, quint, back, bounce
  * `utils.rate_functions` (the `ease_in_`, `ease_out_`, `ease_in_out_` functions)
  * present: `Scene.Rate.powIn`, `Scene.Rate.powOut`, `Scene.Rate.backIn`, `Scene.Rate.backOut`,
    `Scene.Rate.bounceOut`
  * `PILeanTest/Scenes.lean`
  * exact
*
  * Easing by sine, exponential, circular and elastic functions (the `ease_` functions of these
    kinds, `exponential_decay`, `slow_into`)
  * `utils.rate_functions`
  * absent; outside the scope: sine, exponential and elastic functions need the platform's math
    library, and layout bytes must agree on every machine; a circular easing needs a square root, so
    its progress is not rational at rational times; a polynomial rate gives the look
  * none
  * none
*
  * MovingCameraScene: camera frame moved, zoomed, saved and restored
  * `scene.moving_camera_scene`
  * partial: `Scene.cameraTo`, `Scene.pan`, `Scene.zoom`; no clip restores a frame by a name: the
    author gives its numbers again
  * `PILeanTest/SceneCamera.lean`
  * exact: the view box at rational times
*
  * ZoomedScene
  * `scene.zoomed_scene`
  * present: `Scene.inset`, `Scene.Clip.inView`
  * `PILeanTest/SceneCamera.lean`
  * exact: region and scale
*
  * ThreeDScene and camera in space
  * `scene.three_d_scene`
  * absent; outside the scope: no 3D
  * none
  * none
*
  * Sections and named parts of a scene
  * `scene.section`
  * present: `Scene.pause`, `Scene.toSlides`
  * `examples/geometry-pythagoras`; `PILeanTest/Scenes.lean`
  * exact: the times of the breaks
*
  * Sound and voice tracks
  * scene (`add_sound`)
  * absent; outside the scope: silent outputs only
  * none
  * none
*
  * Interactive scenes
  * OpenGL renderer
  * partial: `Explorer`, with sliders and steps on a page; outside the scope: as live interaction
  * `PILean/Explorer.lean`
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
  * PILean
  * Where to look
  * What is exact
*
  * Lines, arrows, double arrows, dashed lines, curved arrows
  * `mobject.geometry.line`; `mobject.geometry.arc`
  * present: `Picture.segment`, `Picture.arrow`, `Picture.Elem.dashed`, `Picture.Elem.bend`
  * `PILean/Picture/Build.lean`
  * exact: the points
*
  * Circle, dot, ellipse, arc, annulus, sector
  * `mobject.geometry.arc`
  * present: `Picture.disk`, `Picture.dot`, `Picture.ellipse`, `Picture.Path.arcBy`,
    `Picture.sector`, `Picture.Path.evenOdd`; an annulus is two circles with the even-odd rule
  * `PILean/Picture/Build.lean`; `PILean/Picture/Basic.lean`
  * exact
*
  * Polygon, regular polygon, star, rectangle, rounded rectangle, triangle
  * `mobject.geometry.polygram`
  * partial: `Picture.polygon`, `Picture.Geo.regularPolygon?`, `Picture.rect`,
    `Picture.Elem.rounded`; a star is a polygon with computed vertices
  * `PILean/Picture/Build.lean`; `PILean/Euclid/Triangle.lean`
  * exact in the matching field
*
  * Angle and right-angle marks
  * `mobject.geometry.line` (Angle, RightAngle)
  * present: `Picture.angleMark`, `Picture.rightAngle`
  * `PILean/Picture/Build.lean`
  * exact: the three points
*
  * Brace and brace with label
  * `mobject.svg.brace`
  * present: `Picture.brace`, `Picture.Elem.label`
  * `PILean/Picture/Build.lean`
  * exact: the ends
*
  * SurroundingRectangle, BackgroundRectangle, Underline, Cross
  * `mobject.geometry.shape_matchers`
  * partial: `Picture.fit`, `Picture.frame`; no function draws an underline or a cross of an object
  * `PILean/Picture/Build.lean`; `PILean/Picture/Basic.lean`
  * position only
*
  * MathTex and Tex
  * `mobject.text.tex_mobject`
  * present: `Picture.node`, `Scene.part`, `Scene.write`
  * `PILeanTest/Morphs.lean`
  * position only
*
  * Text and MarkupText in system fonts
  * `mobject.text.text_mobject`
  * partial: `Text.Lettering`, and SVG text in a font family on the canvas; outside the scope: for
    system fonts, because a file has to have the same bytes on every machine
  * `PILean/Text/Lettering.lean`
  * none
*
  * Code with syntax colors
  * `mobject.text.code_mobject`
  * absent; outside the scope: source code on pages is shown by Verso
  * none
  * none
*
  * Title, BulletedList, Paragraph
  * `mobject.text`
  * partial: `Picture.node`, `Picture.Elem.textWidth`; a paragraph; no function for a title or a
    list with bullets
  * `PILean/Picture/Build.lean`
  * position only
*
  * DecimalNumber, Integer, Variable
  * `mobject.text.numbers`
  * present: `Scene.number`, `Scene.readout`
  * `PILeanTest/SceneCamera.lean`
  * exact: the shown value
*
  * Axes, NumberLine, NumberPlane, ComplexPlane, PolarPlane
  * `mobject.graphing.coordinate_systems`; `mobject.graphing.number_line`
  * partial: `Picture.Axes.plot`, `Picture.numberLine`, `Picture.grid`; no polar plane
  * `PILean/Axes/Basic.lean`; `PILean/Picture/Build.lean`
  * exact: lines and ticks
*
  * Function graphs, parametric and implicit curves
  * `mobject.graphing.functions`
  * partial: `Picture.curve`, `Picture.samples`, `Picture.sampledFloat`; no implicit curves
  * `PILean/Axes/Series.lean`; `PILean/Axes/Sample.lean`
  * as Table 2
*
  * BarChart
  * `mobject.graphing.probability`
  * present: `Picture.bars`
  * `PILean/Axes/Series.lean`
  * exact: the values
*
  * Area under a graph, Riemann rectangles, secant and tangent helpers
  * `mobject.graphing.coordinate_systems` (methods of Axes)
  * partial: `Picture.area`, `Picture.bars`; no function for a secant or a tangent
  * `PILean/Axes/Series.lean`
  * exact for rational data
*
  * VectorField, ArrowVectorField, StreamLines
  * `mobject.vector_field`
  * absent; each arrow can be drawn with `Picture.arrow`
  * none
  * none
*
  * Graph and DiGraph with layouts
  * `mobject.graph`
  * present: `Graph`, `Graph.at`, `Diagram.FinGraph`
  * `PILean/Graph/Model.lean`; `PILean/Panel/Graph.lean`
  * exact: nodes and edges
*
  * Table, Matrix and their cell access
  * `mobject.table`; `mobject.matrix`
  * present: `Logic.table`, `Logic.matrix`
  * `examples/picture-logic-matrices`
  * exact: the entries
*
  * ImageMobject
  * `mobject.types.image_mobject`
  * present: `Picture.raster`, `Picture.Pixels`
  * `PILean/Picture/Build.lean`; `PILean/Picture/Basic.lean`
  * exact: the pixel data and the frame, as data; the drawn raster: illustration
*
  * SVGMobject (import of an SVG file)
  * `mobject.svg.svg_mobject`
  * absent; outside the scope: no importer
  * none
  * none
*
  * Union, Intersection, Difference, Exclusion
  * `mobject.geometry.boolean_ops`
  * present: `Picture.Path.op`, `Picture.BoolOp`
  * `PILean/Picture/Basic.lean`
  * as the BooleanOperations row
*
  * VGroup and layout helpers (arrange, next to, align, move to)
  * `mobject.types.vectorized_mobject`; Mobject methods
  * present: `Picture.scope`, `Picture.Elem.rightOf`, `Picture.Panel.row`, `Picture.Panel.column`
  * `PILean/Picture/Build.lean`; `PILean/Panel/Basic.lean`
  * position only for text; exact for shapes
*
  * Colors, gradients on one object, opacity
  * `utils.color`; VMobject styling
  * present: `Picture.Ink`, `Picture.Elem.shade`, `Picture.Elem.opacity`
  * `PILean/Picture/Style.lean`; `PILean/Picture/Build.lean`
  * choice only
*
  * Three-dimensional objects and surfaces
  * `mobject.three_d`
  * absent; outside the scope: no 3D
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
  * PILean
  * Where to look
  * What is exact
*
  * Animated SVG for the web, no script needed
  * not in Manim (PILean's own)
  * present: `Scene.web`
  * `PILeanTest/SceneWeb.lean`
  * tested only: snapshot against the picture drawn directly at every boundary and inside every
    segment
*
  * Play, pause and scrub controls on a page
  * not in Manim
  * present: `PILeanVerso.Film`; the player of `pilean-verso-manual` and of `pilean-verso`
  * `verso/manual/README.md`
  * tested only
*
  * Reduced-motion poster
  * not in Manim
  * present: `Scene.web`, `Scene.poster`
  * `PILean/Scene/Web.lean`; `PILean/Scene/Basic.lean`
  * exact: the poster is the picture at a stated time
*
  * Key-frame motions as a clip of a scene, with the same output bytes
  * not in Manim (PILean's own)
  * present: `Plane.Motion`, `Scene.motion`
  * `PILean/Plane/Motion.lean`; `PILean/Scene/Build.lean`
  * exact: the key poses; the files: tested equal byte for byte
*
  * GIF
  * Output settings (`--format gif`)
  * present: `Scene.toGif`
  * `PILean/Scene/Bake.lean`
  * exact: the picture of frame `i` is the scene at time `i / fps`; pixels and file: tested only
*
  * Animated PNG
  * not in Manim
  * present: `Scene.toApng`
  * `PILean/Scene/Bake.lean`
  * as GIF
*
  * PNG sequence
  * Output settings (`--format png`)
  * present: `Scene.writePngs`, `Scene.toPngs`
  * `PILean/Scene/Bake.lean`
  * as GIF
*
  * Video with exact frames (QuickTime, Animation codec)
  * Output settings (`--format mov`; Manim calls an outside encoder)
  * present: `Scene.toMov`
  * `PILean/Scene/Video.lean`
  * tested only: the stored frame `i` decodes to the baked frame `i` (round trip by an independent
    reader); frame times as in the GIF row
*
  * Compressed video that plays everywhere (H.264 in MP4, or WebM)
  * Output settings (`--format mp4`, `--format webm`)
  * partial: `Scene.toMp4`; H.264 in MP4, which not every player opens; no WebM
  * `PILean/Scene/Video.lean`
  * tested only
*
  * Transparent background video
  * Output settings (`--transparent`)
  * present: `Scene.toMov`
  * `PILean/Scene/Video.lean`
  * tested only
*
  * Slides: one page or numbered still for each named break
  * not in Manim core (the plugin manim-slides)
  * present: `Scene.toSlides`, `Scene.writeSlides`
  * `PILean/Scene/Slides.lean`
  * exact: the picture of page `k` is the scene at the time of break `k`; the file: tested only
*
  * Last frame as a still
  * Output settings (`-s`)
  * present: `Scene.poster`
  * `PILean/Scene/Basic.lean`
  * exact: the time of the still
*
  * Light and dark from one scene file
  * not in Manim
  * present: `Scene.web`, `Picture.Theme.light`, `Picture.Theme.dark`; one animated SVG file follows
    the theme of the page
  * `PILean/Scene/Web.lean`; `PILean/Picture/Theme.lean`
  * choice only: roles as data
*
  * Frame rate and resolution presets
  * Output settings (quality flags)
  * present: `Scene.fps`, `Scene.width`
  * `PILean/Scene/Basic.lean`
  * exact: frame times are `i / fps`
*
  * A scene with a table of its clips
  * not in Manim
  * partial: `Trust.SceneFigure`, `Scene.Why`; the reasons for which a clip is not exact, not a
    table of all clips
  * `PILean/Trust/SceneFigure.lean`; `PILean/Scene/Basic.lean`
  * exact: the times of the clips and the class of each row
:::

# Table 7: Mathlib Figures
%%%
tag := "range-table-7-mathlib-figures"
%%%

The optional package `pilean-mathlib` draws Mathlib objects. The data of a figure are computed from
a Mathlib term. A Mathlib object over the real numbers is noncomputable: for such an object, the
author gives the data. The column "Reference" gives the Mathlib object and the function that reads
it.

:::table +header
*
  * Capability
  * Reference
  * PILean
  * Where to look
  * What is exact
*
  * Finite simple graphs
  * a `SimpleGraph` on a finite type by `FinGraph.ofGraph`; `SimpleGraph (Fin n)` by
    `FinGraph.ofSimpleGraph`
  * present: `Diagram.FinGraph.ofGraph`
  * `with-mathlib/examples/petersen`
  * exact: the edges, from `G.Adj`
*
  * Finite directed graphs
  * `Digraph (Fin n)` by `ofDigraph`
  * present: `Diagram.FinGraph.ofDigraph`
  * `with-mathlib/examples/cycles`
  * exact: the edges
*
  * Finite orders (Hasse diagrams)
  * a finite order by `FinPoset.of`; an order with `Fin n ≃ α` by `FinPoset.ofOrder`
  * present: `Diagram.FinPoset.of`, `Diagram.FinPoset.ofOrder`
  * `with-mathlib/examples/divisors-60`
  * exact: the edges, from `a ⋖ b`
*
  * Finite groups: Cayley tables
  * a `Mul` with `Fin n ≃ G` by `FinMagma.ofMul`
  * present: `Diagram.FinMagma.ofMul`, `Diagram.FinMagma.table`
  * `with-mathlib/examples/dihedral-table`
  * exact: the products `a * b`
*
  * Finite groups: Cayley graphs
  * `FinMagma.ofMul` with generators
  * present: `Diagram.FinMagma.ofMul`, `Diagram.FinMagma.cayley`
  * `with-mathlib/examples/dihedral-cayley`
  * exact: the arrows from `g` to `g * s`
*
  * Subgroup lattices
  * `Subgroup G` by `FinMagma.subgroupLattice`
  * present: `Diagram.FinMagma.subgroupLattice`, `Diagram.FinMagma.of`
  * `with-mathlib/examples/dihedral-subgroups`
  * exact: the subgroups; decidable: which are `Normal`
*
  * Permutations
  * `Equiv.Perm (Fin n)` by `ofPerm`
  * present: `Diagram.FinPerm.ofPerm`
  * `with-mathlib/examples/wiring`
  * exact: the values `σ a`
*
  * Young diagrams and partitions
  * `YoungDiagram` by `ofYoungDiagram`; `Nat.Partition` by `ofPartition`
  * present: `Diagram.YoungShape.ofYoungDiagram`, `Diagram.YoungShape.ofPartition`
  * `with-mathlib/examples/young`
  * exact: the cells
*
  * Semistandard tableaux
  * `SemistandardYoungTableau` by `ofSSYT`
  * present: `Diagram.Tableau.ofSSYT`
  * `with-mathlib/examples/highest-weight`
  * exact: the entries
*
  * Dyck words and lattice paths
  * `DyckWord` by `ofDyckWord`
  * present: `Diagram.LatticePath.ofDyckWord`
  * `with-mathlib/examples/dyck`
  * exact: the steps
*
  * Finite set systems (Venn diagrams)
  * `Finset (Fin n)` by `ofFinsets`
  * present: `Diagram.SetSystem.ofFinsets`
  * `with-mathlib/examples/venn`
  * exact: the elements and the sets that hold them
*
  * Commutative diagrams of usual shapes
  * a square, a triangle and a short exact sequence (`CommDiagram.square`, `triangle`, `shortExact`)
  * present: `Diagram.CommDiagram.square`, `Diagram.CommDiagram.triangle`,
    `Diagram.CommDiagram.shortExact`
  * `with-mathlib/examples/comm-square`
  * exact: the arrows and the paths of the diagram
*
  * Plots of real functions
  * a real function with an approximant, by `ApproximantPlot`
  * present: `PILeanMathlib.ApproximantPlot`
  * `with-mathlib/examples/exp-plot`
  * exact: the vertices; between two vertices the line is a straight line, not the function
*
  * Sequences of natural numbers
  * a function `ℕ → ℚ` equal to a Mathlib function (`Nat.totient`, `Nat.primeCounting`,
    `ArithmeticFunction.sigma`)
  * present: `Diagram.SeqPlot`
  * `with-mathlib/examples/totient`
  * exact: the points are `(n, f n)`
*
  * Grids of numbers with a marked predicate
  * a decidable predicate (`Nat.Prime`, `legendreSym`)
  * present: `Diagram.CellPlot`
  * `with-mathlib/examples/ulam`
  * exact: the marked cells, from the predicate
*
  * Lattices of the plane
  * `Submodule.span ℤ` of two vectors
  * present: `Diagram.PlaneLattice`
  * `with-mathlib/examples/lattice`
  * exact: the lattice points of the window
*
  * Zeros and poles
  * `Polynomial ℚ` by `ofCoeffs`, roots over the complex numbers
  * present: `Diagram.RationalPlot`
  * `with-mathlib/examples/roots-of-unity`
  * exact: the roots that the data give, with `Polynomial.rootMultiplicity`
*
  * Explorers over a grid of parameters
  * a family of terms, one for each grid point
  * present: `Explorer`
  * `PILean/Explorer.lean`
  * exact: the data at every point of the grid
*
  * Trees
  * Mathlib's `BinaryTree` by `BinTree.ofBinaryTree`; a `SimpleGraph` with `IsTree` by
    `Forest.ofTree`
  * present: `Diagram.BinTree.ofBinaryTree`, `Diagram.Forest.ofTree`
  * `with-mathlib/examples/binary-tree`
  * exact: the parent links
*
  * Quivers
  * Mathlib's `Quiver` on a finite type by `FinQuiver.ofQuiver`
  * present: `Diagram.FinQuiver.ofQuiver`
  * `with-mathlib/PILeanMathlib/Quiver.lean`
  * exact: vertices and arrows
*
  * Polyominoes
  * a `Finset (ℤ × ℤ)` (no Mathlib definition of a polyomino was found)
  * partial: `Diagram.Polyomino`; the cells are written as data; no function takes a
    `Finset (ℤ × ℤ)`
  * `PILean/Diagram/Path.lean`
  * exact: the cells
*
  * Exact plane points
  * `Affine.Triangle K (K × K)` for `K = ℚ` or `K = ℚ(√d)`
  * present: `Affine.Triangle.toTri`, `Affine.Triangle.draw`
  * `with-mathlib/examples/triangle-centers`
  * exact: the coordinates in the field
*
  * Probability mass functions
  * `PMF` on a finite type with rational masses
  * absent
  * none
  * none
*
  * 2 by 2 matrices acting on the plane
  * `Matrix (Fin 2) (Fin 2) ℚ`
  * absent
  * none
  * none
*
  * Finite automata
  * `DFA`, `NFA`, `εNFA` by `Automaton.ofDFA`, `Automaton.ofNFA`, `Automaton.ofεNFA`
  * present: `Logic.Automaton.ofDFA`, `Logic.Automaton.ofNFA`, `Logic.Automaton.ofεNFA`
  * `with-mathlib/examples/nfa-third-letter-from-the-end`
  * exact: states and transitions
*
  * Simplicial complexes
  * `PreAbstractSimplicialComplex` with positions for its vertices; `Geometry.SimplicialComplex`
    from the picture to Mathlib only
  * partial: `PreAbstractSimplicialComplex.toComplex`, `PreAbstractSimplicialComplex.draw`; faces of
    at most three vertices; a larger face is a problem of the picture
  * `with-mathlib/examples/octahedron`
  * exact: vertices, edges and triangles
*
  * Dynkin diagrams from Cartan matrices
  * `CartanMatrix` by `Matrix.dynkin`; `CoxeterMatrix` by `CoxeterMatrix.diagram`
  * present: `Matrix.dynkin`, `CoxeterMatrix.diagram`
  * `with-mathlib/examples/cartan-matrix-e8`
  * exact: the entries of the matrix
:::

# Counts
%%%
tag := "range-counts"
%%%

These are the counts of the rows of the tables on this page. Each row is present, partial or absent.
The last column counts the rows with the words "outside the scope". These rows are partial or
absent.

:::table +header
*
  * Table
  * Rows
  * Present
  * Partial
  * Absent
  * Outside the scope
*
  * Table 1: TikZ and PGF core
  * 205
  * 151
  * 22
  * 32
  * 19
*
  * Table 2: pgfplots
  * 73
  * 40
  * 5
  * 28
  * 13
*
  * Table 3: tikz-cd
  * 59
  * 53
  * 3
  * 3
  * 2
*
  * Table 4: tkz-euclide
  * 82
  * 74
  * 6
  * 2
  * 2
*
  * Table 5: specialized mathematical pictures
  * 41
  * 33
  * 3
  * 5
  * 3
*
  * Table 6: Manim Community
  * 115
  * 74
  * 24
  * 17
  * 18
*
  * Table 7: Mathlib figures
  * 27
  * 23
  * 2
  * 2
  * 0
*
  * All capability tables
  * 602
  * 448
  * 65
  * 89
  * 57
:::
