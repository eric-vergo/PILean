/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Basic
import PILean.Topology.Laurent
import PILean.Topology.Link
import PILean.Topology.KnotTable
import PILean.Topology.Braid
import PILean.Topology.Reidemeister
import PILean.Topology.Surface
import PILean.Topology.Polygon
import PILean.Topology.Cobordism
import PILean.Topology.Covering
import PILean.Topology.Complex

/-!
# Pictures of low-dimensional topology

Knots, links and braids, polygons with identified edges, surfaces, cobordisms, covering spaces and
simplicial complexes. Each is combinatorial data with a `draw` function that gives an element of a
picture, so it goes into a picture with everything else that a picture can hold.
-/
