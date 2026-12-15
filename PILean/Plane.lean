/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Plane.Basic
import PILean.Plane.Frame
import PILean.Plane.Draw
import PILean.Plane.Check
import PILean.Plane.Render

/-!
# Plane figures

Figures of plane geometry. These are points, segments, lines and rays clipped to the frame,
arrows, circles, closed disks, arcs, sectors, polygons, angle marks and labels attached to points.
They are in world coordinates with `y` upwards. A figure is fitted into a page with one scale for
both axes, and drawn on the vector canvas (SVG and PNG from one drawing). Strokes, markers,
arrowheads and labels keep their sizes in pixels at every scale. Colors are roles of
`Style.plane`. Thus `Style.dark` gives the dark twin of any figure in the default colors.

* `PILean.Plane.Basic`: the elements (`Geom`), their looks (`Look`, `Tone`), items with metadata
  (`Item`), the builders and the modifiers.
* `PILean.Plane.Frame`: the map from world to page (`Frame`) and its fitting (`Frame.fit`),
  clipping (`clipLine`).
* `PILean.Plane.Draw`: the drawing (`drawGeom`, `drawItem`) and the figure (`Figure`).
* `PILean.Plane.Check`: the layout checks (`Figure.problems`) and automatic label placement
  (`Figure.autoPlaced`).
* `PILean.Plane.Render`: the outputs (`Figure.toSvg`, `Figure.toPng`).

Exact points (rationals, or any type with certified rational enclosures) are in
`PILean.Exact.Plane`.
-/
