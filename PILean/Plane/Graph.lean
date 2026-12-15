/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Explorer
import PILean.Graph.Model
import PILean.Exact.Plane

/-!
# Graphs and animations in plane figures

* `Plane.graph g pos`: a graph drawn among the other elements of a plane figure.
  * Its node `i` is a point at the world position `pos[i]`, with the label of the node beside it
    (placed `auto`).
  * Its edges are segments, or arrows when the graph and the edge are directed. The label of an
    edge is at its middle.
  * Each node carries its label as its title, and each edge carries `src → dst`.
  * A function of the index of the node can change its point, for example to record where it is.
  `Plane.Exact.graph` takes exact points.
* `Plane.animation steps`: the steps of a sequence of plane figures as an `Animation`. All steps
  are drawn in one frame, the world box that holds each step. Thus only what changes moves.
* `Plane.stepper`, `Plane.slider`: explorers (`Explorer`) whose frames are plane figures, also in
  one frame.

## Main definitions

* `Plane.graph`, `Plane.Exact.graph`, `Plane.commonView`, `Plane.animation`, `Plane.stepper`,
  `Plane.slider`.
-/

namespace PILean.Plane

/-- The graph `g` as plane items (see the module docstring). Node `i` is a point at `pos[i]` (the
origin when missing), with its label beside it. The edges are segments or arrows between the
points. Self-loops are left out. `node i` changes the point item of node `i`, for example its
color or a recorded incidence. -/
def graph (g : PILean.Graph) (pos : Array Point) (node : Nat → Item → Item := fun _ it => it) :
    Item :=
  let at_ := fun (i : Nat) => pos.getD i ⟨0, 0⟩
  let edges := g.validEdges.filterMap fun (_, e) =>
    if e.src == e.dst then none
    else
      let a := at_ e.src
      let b := at_ e.dst
      let base := if g.directed && e.directed then arrow a b else segment a b
      let title := s!"{(g.nodes.getD e.src default).label} → {(g.nodes.getD e.dst default).label}"
      let item := base.faint.named title
      some (if e.label.isEmpty then #[item]
        else #[item, label e.label (a.mid b) .auto |>.faint])
  let nodes := g.nodes.mapIdx fun i nd =>
    let p := at_ i
    if nd.label.isEmpty then #[node i (point p)]
    else #[node i (point p |>.named nd.label), label nd.label p .auto]
  group (edges.flatten ++ nodes.flatten)

/-- The graph `g` with node `i` at the exact point `pos[i]`, converted (see `Plane.graph`). -/
def Exact.graph {α : Type} [Exact.PlanePoint α] (g : PILean.Graph) (pos : Array α)
    (node : Nat → Item → Item := fun _ it => it) : Item :=
  Plane.graph g (pos.map Exact.PlanePoint.toPoint) node

/-- The figures with one view. The view is the world box that the figure of each item of each
step shows, with the items `extra`. Steps that have a `view` keep it. -/
def commonViewWith (figs : Array Figure) (extra : Array Item) : Array Figure :=
  match figs[0]? with
  | none => figs
  | some f0 =>
    let all : Figure := { f0 with items := figs.flatMap (·.items) ++ extra, view := none }
    let v := all.frame.view
    figs.map fun f => if f.view.isSome then f else
      { f with view := some v, height := some all.frame.height, padding := 0 }

/-- The figures with one view: the world box that the figure of every item of every step shows
(steps that have a `view` keep it). -/
def commonView (figs : Array Figure) : Array Figure := commonViewWith figs #[]

/-- The steps as an animation of `secondsPerStep` each (see the module docstring). -/
def animation (steps : Array Figure) (secondsPerStep : Float := 1) : Animation :=
  (Explorer.stepper ((commonView steps).map fun f => ("", ExplorerFrame.ofPlane f))).toAnimation 0
    secondsPerStep

/-- A step sequence of plane figures with their captions, in one frame. -/
def stepper (steps : Array (String × Figure)) (poster : Nat := 0) : Explorer :=
  let figs := commonView (steps.map (·.2))
  Explorer.stepper ((steps.map (·.1)).zip (figs.map ExplorerFrame.ofPlane)) poster

/-- A parameter axis named `name` of plane figures with their value labels, in one frame. -/
def slider (name : String) (values : Array (String × Figure)) (poster : Nat := 0) : Explorer :=
  let figs := commonView (values.map (·.2))
  Explorer.slider name ((values.map (·.1)).zip (figs.map ExplorerFrame.ofPlane)) poster

end PILean.Plane
