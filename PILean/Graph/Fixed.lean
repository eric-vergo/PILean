/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Simple
import PILean.Exact.Plane

/-!
# Graphs at given positions

`Graph.fixedLayout` puts every node of a graph at a position that the caller gives (page
coordinates, `y` down), and draws the edges between them. The result is a `Layout` like every other.
`Layout.toSvg`, `Graph.toPng` through `Layout.draw`, and `Layout.toWebSvg` (ids, classes and titles)
all take it. The node boxes are sized from their labels as in the other layouts. The layout is moved
so that it starts `Style.margin` from the top left corner (`Layout.fit`).

* `FixedEdges.straight`: every edge is a straight segment between the nodes' outlines. Parallel
  edges and the two directions of one pair are bent apart, as in the circular layout.
* `FixedEdges.aroundNodes`: an edge whose straight segment passes within `gap` pixels of another
  node's box is bent. It becomes one quadratic curve to the side that needs the smaller bend, so
  that its middle part keeps `gap` from those boxes. The whole curve is then compared with the boxes
  of the nodes and of the loops, and other bends are tried until it is clear of them
  (`simpleEdges`). When none is, `clearanceProblems` names the edge.

`Graph.fixedLayoutAt` takes world positions (`y` up) and a scale. `Graph.fixedLayoutExact` takes
exact points (`Exact.PlanePoint`), converted at the last step.

## Main definitions

* `FixedEdges`, `Graph.fixedLayout`, `Graph.fixedLayoutAt`, `Graph.fixedLayoutExact`.
-/

namespace PILean.Graph

/-- How the edges of a fixed layout run (see the module docstring). -/
inductive FixedEdges where
  /-- Straight segments. -/
  | straight
  /-- Bent around the nodes that a straight edge passes through. -/
  | aroundNodes
  deriving BEq, Inhabited, Repr

/-- The layout of `g` with node `i` centered at `centres[i]` (page coordinates, and a missing center
is the origin). Its edges are as `edges` says (see the module docstring). It is moved to start
`Style.margin` from the corner. -/
def fixedLayout (g : Graph) (centres : Array Point) (edges : FixedEdges := .straight)
    (gap : Float := 6) (o : LayeredOptions := {}) (st : Style := {}) : Layout :=
  let nodes := boxesAt g o st centres
  let around := if edges == .aroundNodes then some gap else none
  ({ nodes, edges := simpleEdges g st nodes (around := around),
            clusters := clusterBoxes g nodes } : Layout).fit st.margin

/-- The layout of `g` with node `i` at the world point `positions[i]` (`y` up) at `scale` pixels
per unit (see `fixedLayout`). -/
def fixedLayoutAt (g : Graph) (positions : Array Point) (scale : Float := 100)
    (edges : FixedEdges := .straight) (gap : Float := 6) (o : LayeredOptions := {})
    (st : Style := {}) : Layout :=
  fixedLayout g (positions.map fun p => ⟨scale * p.x, -scale * p.y⟩) edges gap o st

/-- The layout of `g` with node `i` at the exact point `positions[i]`, converted
(`Exact.PlanePoint.toPoint`), at `scale` pixels per unit (see `fixedLayoutAt`). -/
def fixedLayoutExact {α : Type} [Exact.PlanePoint α] (g : Graph) (positions : Array α)
    (scale : Float := 100) (edges : FixedEdges := .straight) (gap : Float := 6)
    (o : LayeredOptions := {}) (st : Style := {}) : Layout :=
  fixedLayoutAt g (positions.map Exact.PlanePoint.toPoint) scale edges gap o st

end PILean.Graph
