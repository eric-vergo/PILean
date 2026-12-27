/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILeanTest.PanelReaders

/-!
# Graphs as panels, and the stress and planar layouts

* **Panels.** A graph beside another panel, a graph with loops, parallel
  edges and clusters, and a planar drawing have no problem, no floating part and no feature that can
  hide a mark, and their nodes are at the given places. An author can link a theorem to such a
  picture, with the class `linked`.
* **Layered layout.** Each node of `Graph.layered` is where the old layout has it, and each edge
  ends at the border of its nodes.
* **Crossings.** Planted defects: two edges that cross, a node on an edge, two nodes at one place,
  an edge along another. `Graph.straightCrossings` lists each.
* **Stress layout.** Exact results for a path and a triangle, bounds of the stress for known graphs,
  and graphs in parts.
* **Planar layout.** For all graphs with at most five nodes, the number that gets a drawing is the
  number of planar graphs. Thinned triangulated grids with shuffled nodes get one, and graphs that
  are not planar do not.
* **Planted defects of a panel.** A dropped edge, a turned edge and a moved node are seen in what is
  read back.

## Main definitions

* `sample`, `checks`, `writeFiles` (`pilean-test --panel-graph-out DIR`).
-/

namespace PILeanTest.PanelGraphs

open Lean Meta PILean PILean.Exact PILean.Picture PILean.Trust PILeanTest.PanelReaders

/-! ### Fixtures -/

/-- A triangle with a tail. -/
def tail : Graph := .ofPairs [(0, 1), (1, 2), (2, 0), (2, 3)] false

/-- The example of the documentation of `PILean.Panel.Graph`, beside a segment, with an arrow
between the two. -/
def sample : Picture Rat :=
  Panel.row [panel "g" (tail.at (.given #[(0, 0), (0, 2), (1, 1), (2, 1)])),
      panel "s" [segment at(0, 0) at(1, 2) |>.named "l", coord "m" at(1 / 2, 1)]]
    |>.add [arrow "g.v3" "s.m" |>.dashed |>.named "link"]
    |>.picture

/-- The graph with the edges `es` on `n` nodes. -/
def onNodes (n : Nat) (es : List (Nat × Nat)) (directed : Bool := false) : Graph :=
  .ofNames ((Array.range n).map toString) es directed

/-- The complete graph on `n` nodes. -/
def complete (n : Nat) : Graph :=
  onNodes n ((List.range n).flatMap fun j => (List.range j).map fun i => (i, j))

/-- The complete bipartite graph on `3 + 3` nodes. -/
def utility : Graph :=
  onNodes 6 [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- The graph of the cube. -/
def cube : Graph := onNodes 8 [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4),
  (0, 4), (1, 5), (2, 6), (3, 7)]

/-- The Petersen graph. -/
def petersen : Graph := onNodes 10 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6),
  (6, 8), (8, 5), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

/-- The graph of the dodecahedron. -/
def dodecahedron : Graph := onNodes 20 ((List.range 5).flatMap fun i =>
  [(i, (i + 1) % 5), (i, 5 + i), (5 + i, 10 + i), (10 + i, 5 + (i + 1) % 5), (10 + i, 15 + i),
    (15 + i, 15 + (i + 1) % 5)])

/-- A Markov chain: loops, edges in both directions, labels. -/
def chain : Graph where
  nodes := #[{ label := "$a$" }, { label := "$b$" }, { label := "$c$", style.shape := some .box }]
  edges := #[{ src := 0, dst := 1, label := "$p$" }, { src := 1, dst := 0, label := "$q$" },
    { src := 1, dst := 2 }, { src := 1, dst := 2 }, { src := 1, dst := 2, directed := false },
    { src := 0, dst := 0, label := "$r$" }, { src := 2, dst := 2 }, { src := 2, dst := 7 }]
  clusters := #[{ name := "all", members := #[2] },
    { name := "inner", members := #[0, 1, 9], parent := some 0 },
    { name := "none", members := #[] }]

/-- The chain as a panel, with an option of each kind. -/
def chainPanel : Panel Rat :=
  chain.at (.given #[(0, 0), (3, 0), (6, 1)])
    { bends := [(0, 1 / 3)], loopSides := [(6, .right)],
      nodeStyles := [(1, { stroke := some (.accent 1) })],
      edgeStyles := [(2, { dash := some .dashed })] }

/-- The places of a drawing of the cube without a crossing, written as data. -/
def cubePlaces : Array (Rat × Rat) :=
  #[(181 / 128, 181 / 128), (181 / 128, -181 / 128), (-181 / 128, -181 / 128),
    (-181 / 128, 181 / 128), (99 / 256, 99 / 256), (99 / 256, -99 / 256), (-99 / 256, -99 / 256),
    (-99 / 256, 99 / 256)]

/-- The cube at these places. -/
def cubePicture : Picture Rat := panel "g" (cube.at (.given cubePlaces)) |>.picture

/-- The world point of a named element of a picture. -/
def place (pic : Picture Rat) (id : String) : Option (Rat × Rat) :=
  (pic.plan.center? id).bind SLoc.world?

/-! ### Crossings -/

/-- The unit square, in order. -/
def square : Array (Rat × Rat) := #[(0, 0), (1, 0), (1, 1), (0, 1)]

/-! ### Trust -/

/-- The sample as a figure. -/
@[figure] def linkedSample : Picture Rat := sample

/-- A statement for the test of the links: the figure is the sample. -/
theorem linkedSample_spec : linkedSample = sample ∧ figure_pins% linkedSample :=
  ⟨rfl, by figure_pins⟩

figure_links linkedSample linkedSample_spec

/-- info: "linked none none" -/
#guard_msgs in
#eval show MetaM String from do
  let c ← match ← linkClass ``linkedSample ``linkedSample_spec {} with
    | .ok .linked => pure "linked"
    | .ok _ => pure "of another class"
    | .error m => m.toString
  return s!"{c} {← compiledPictureProblem? ``sample} {← compiledPictureProblem? ``cubePicture}"

/-! ### Graphs of a sequence of numbers -/

/-- The next number of a fixed sequence. -/
def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A grid of `a × b` nodes with a diagonal in each cell, its nodes shuffled, and each edge kept
with the chance `keep` in a hundred: a planar graph. -/
def thinned (a b seed keep : Nat) : Graph := Id.run do
  let n := a * b
  let mut s := seed
  let mut order := Array.range n
  for i in [0:n] do
    s := next s
    order := order.swapIfInBounds i (s / 65536 % n)
  let mut es : List (Nat × Nat) := []
  for i in [0:a] do
    for j in [0:b] do
      let v := i * b + j
      s := next s
      let diagonal := if s / 65536 % 2 == 0 then (v, v + b + 1) else (v + 1, v + b)
      let cell := (if i + 1 < a then [(v, v + b)] else []) ++
        (if j + 1 < b then [(v, v + 1)] else []) ++
        (if i + 1 < a && j + 1 < b then [diagonal] else [])
      for (u, w) in cell do
        s := next s
        if s / 65536 % 100 < keep then es := (order.getD u 0, order.getD w 0) :: es
  return onNodes n es

/-- The graph on `n` nodes with the pairs whose bits `mask` has. -/
def ofMask (n mask : Nat) : Graph :=
  let pairs := (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)
  onNodes n ((pairs.zipIdx.filter fun p => mask.testBit p.2).map (·.1))

/-- The number of graphs on the nodes `0, …, n - 1` that get a planar layout. -/
def planarCount (n : Nat) : Nat :=
  (List.range (2 ^ (n * (n - 1) / 2))).countP fun mask => (ofMask n mask).planarPlaces?.isSome

/-- Each edge of the graph with a node put in its middle. -/
def subdivided (g : Graph) : Graph :=
  let n := g.nodes.size
  onNodes (n + g.segments.length)
    (g.segments.zipIdx.flatMap fun ((a, b), i) => [(a, n + i), (n + i, b)])

/-- The square of the least distance between two of the places. -/
def leastDistance2 (P : Array (Rat × Rat)) : Rat :=
  let l := P.toList.zipIdx
  (l.flatMap fun (p, i) => (l.filter (i < ·.2)).map fun (q, _) =>
    (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)).foldl min 1000

/-! ### Checks in compiled code -/

/-- A number of the picture as a floating-point number. -/
def toFloat (q : Rat) : Float := Float.ofInt q.num / q.den.toFloat

/-- True if each node of `g.layered` is where `g.layout` has the center of its box, 40 pixels to the
unit, within a thousandth of a unit, and every drawn edge has its two nodes. -/
def layeredAgrees (g : Graph) (o : Graph.LayeredOptions := {}) : Bool :=
  let st : Style := { text := .lettering }
  let l := g.layout o st
  let pic := (g.layered o st).picture
  let near (x y : Float) := (x - y).abs < 0.001
  pic.problems == [] && l.nodes.size == g.nodes.size && l.nodes.all fun n =>
    match place pic (Graph.nodeName n.index) with
    | some p => near (toFloat p.1) ((n.box.x0 + n.box.x1) / 80) &&
      near (toFloat p.2) (-(n.box.y0 + n.box.y1) / 80)
    | none => false

/-- A layered graph with a long edge, a cycle, a loop, a label and a cluster. -/
def flow : Graph where
  nodes := #["start", "read", "check", "write", "stop"].map fun s => { label := s }
  edges := #[{ src := 0, dst := 1 }, { src := 1, dst := 2, label := "next" },
    { src := 2, dst := 3 }, { src := 3, dst := 1 }, { src := 2, dst := 4 },
    { src := 0, dst := 4 }, { src := 3, dst := 3 }]
  clusters := #[{ name := "loop", members := #[1, 2, 3] }]

/-- Facts that are computed: places, names and lists. -/
def dataChecks : Array (String × Bool) :=
  #[("panel graphs: sample: no problem, no floating part, nothing that can hide a mark",
      decide (sample.problems = [] ∧ sample.inexact = [] ∧ sample.hidden = [])),
    ("panel graphs: sample places",
      decide (["g.v0", "g.v1", "g.v2", "g.v3", "g.box", "s.m"].map (place sample) =
        [some (0, 0), some (0, 2), some (1, 1), some (2, 1), some (1, 1), some (7 / 2, 1)])),
    ("panel graphs: chain: no problem, no floating part, nothing that can hide a mark",
      decide ((panel "m" chainPanel).picture.problems = [] ∧
        (panel "m" chainPanel).picture.inexact = [] ∧ (panel "m" chainPanel).picture.hidden = [])),
    -- The edge to a node outside the graph is not drawn; the others are, with their directions.
    ("panel graphs: chain edges",
      decide (drawnEdges chainPanel.body =
        [("v0", "v1", true), ("v1", "v0", true), ("v1", "v2", true), ("v1", "v2", true),
          ("v1", "v2", false), ("v0", "v0", true), ("v2", "v2", true)])),
    -- The names of the elements of the chain: the inner cluster comes before the outer one, and
    -- the empty one is not drawn.
    ("panel graphs: chain names",
      decide (chainPanel.body.map Elem.name =
        ["v0", "v1", "v2", "cluster1", "cluster1-title", "cluster0", "cluster0-title", "e0-1",
          "e1-0", "e1-2", "e1-2-1", "e1-2-2", "e0-0", "e2-2"])),
    ("panel graphs: cube: no problem, no floating part, nothing that can hide a mark",
      decide (cubePicture.problems = [] ∧ cubePicture.inexact = [] ∧
        cubePicture.hidden = [])),
    -- The planar layout of the cube: the places are those written as data.
    ("panel graphs: cube planar",
      decide (cube.planarPlaces? [0, 1, 2, 3] = some cubePlaces)),
    -- They have no crossing.
    ("panel graphs: cube noCrossing",
      cube.straightCrossings cubePlaces == []),
    -- The unit of the options scales the places.
    ("panel graphs: unit places",
      decide (
        let p := tail.at (.given #[(0, 0), (0, 2), (1, 1), (2, 1)]) { unit := 3 / 2 }
        p.lo = (0, 0) ∧ p.hi = (3, 3) ∧ place p.picture "v3" = some (3, 3 / 2))),
    -- Two edges that cross, a node on an edge, two nodes at one place, and an edge along another.
    ("panel graphs: planted crossings",
      decide ((complete 4).straightCrossings square = [.edges (0, 2) (1, 3)] ∧
        (onNodes 3 [(0, 1)]).straightCrossings #[(0, 0), (2, 2), (1, 1)] = [.node 2 (0, 1)] ∧
        (onNodes 2 []).straightCrossings #[(1, 1), (1, 1)] = [.places 0 1] ∧
        (onNodes 3 [(0, 1), (0, 2)]).straightCrossings #[(0, 0), (2, 0), (1, 0)] =
          [.node 2 (0, 1)] ∧
        (onNodes 4 [(0, 1), (2, 3)]).straightCrossings #[(0, 0), (2, 0), (1, 0), (3, 0)] =
          [.node 2 (0, 1), .node 1 (2, 3)] ∧
        (onNodes 4 [(0, 1), (2, 3)]).straightCrossings #[(0, 0), (1, 0), (2, 0), (3, 0)] = [])),
    -- The complete graph on four nodes has a drawing without a crossing, and the square is not one.
    ("panel graphs: complete graph on four nodes",
      (complete 4).straightCrossings square != [] &&
        (complete 4).straightCrossings #[(0, 0), (3, 0), (0, 3), (1, 1)] == []),
    -- Loops and parallel edges are not segments of their own.
    ("panel graphs: chain segments",
      decide (chain.segments = [(0, 1), (1, 2)])),
    -- A stress layout: a path is straight, and its steps have the length 1.
    ("panel graphs: path stress",
      decide ((onNodes 3 [(0, 1), (1, 2)]).stressPlaces = #[(-1, 0), (0, 0), (1, 0)])),
    -- The nodes inside the square of the cube are at the barycentres of their neighbors.
    ("panel graphs: cube means",
      (cube.barycentres? [0, 1, 2, 3]).any fun P =>
        [4, 5, 6, 7].all (fun v => decide (cube.IsMean P v)) && cube.straightCrossings P == []),
    -- Places that are missing put the nodes on the origin, and two nodes at one place are a
    -- problem, which tells both; the nodes and the edges read back stay those of the graph.
    ("panel graphs: planted places",
      decide (
        let few := (panel "g" (tail.at (.given #[(1, 0), (0, 1)]))).picture
        few.problemTexts.length = 1 ∧
          few.problems = [.misused "g.#17" (Graph.Impl.samePlaceText 2 3)] ∧
          ((panel "g" (tail.at (.given #[]))).picture.problems.length = 3) ∧
          (drawnNodes (tail.at (.given #[])).body).length = 4)),
    -- The nodes near an edge that is not theirs, by the distance.
    ("panel graphs: near edges",
      decide (
        let P : Array (Rat × Rat) := #[(0, 0), (2, 0), (1, 1 / 5), (3, 0)]
        (onNodes 4 [(0, 1)]).nearEdges P = [(2, (0, 1))] ∧
          (onNodes 4 [(0, 1)]).nearEdges P (1 / 5) = [] ∧
          (onNodes 4 [(0, 1)]).nearEdges P (11 / 10) = [(2, (0, 1)), (3, (0, 1))] ∧
          (onNodes 4 [(0, 2)]).nearEdges P 3 = [(1, (0, 2)), (3, (0, 2))]))]

/-- The checks that run in compiled code. -/
def checks : Array (String × Bool) :=
  let at4 := Diagram.Layout.given square
  let read (g : Graph) (L : Diagram.Layout) :=
    let p := g.at L
    (drawnNodes p.body, drawnEdges p.body)
  let fewer := { tail with edges := tail.edges.pop }
  let turned := onNodes 4 [(1, 0), (1, 2), (2, 0), (2, 3)]
  let stressBelow (g : Graph) (s : Float) := decide (g.stressOf g.stressPlaces < s)
  let clear (g : Graph) (P : Option (Array (Rat × Rat))) :=
    P.any fun P => P.size == g.nodes.size && g.straightCrossings P == []
  dataChecks ++ #[
    ("panel graphs: planted, a dropped edge is seen", read fewer at4 != read tail at4),
    ("panel graphs: planted, a turned edge is seen", read turned at4 != read tail at4),
    ("panel graphs: planted, a moved node is seen",
      read tail (.given (square.setIfInBounds 2 (1, 2))) != read tail at4),
    ("panel graphs: every mark of the sample is seen, in both themes", sample.visibility.isEmpty),
    ("panel graphs: every mark of the chain is seen, in both themes",
      (panel "m" chainPanel).picture.visibility.isEmpty),
    ("panel graphs: a graph has the same names in a panel of a relation",
      let g : Diagram.FinGraph := { n := 3, adj := fun i j => i != j }
      (drawnEdges (g.toGraph.at at4).body).map (fun e => (e.1, e.2.1)) ==
        [("v0", "v1"), ("v0", "v2"), ("v1", "v2")]),
    ("panel graphs: layered places are those of the layout", layeredAgrees flow),
    ("panel graphs: layered places, from left to right",
      layeredAgrees flow { direction := .leftToRight, routing := .orthogonal }),
    ("panel graphs: layered places, bundled", layeredAgrees flow { routing := .bundled }),
    ("panel graphs: a layered panel is declared an illustration",
      (flow.layered {} { text := .lettering }).picture.inexact != []),
    ("stress: nothing for no node, the origin for one",
      ({} : Graph).stressPlaces == #[] && (onNodes 1 []).stressPlaces == #[(0, 0)]),
    ("stress: a triangle has sides near 1", stressBelow (complete 3) 0.001),
    ("stress: a path of 12 nodes is straight",
      stressBelow (onNodes 12 ((List.range 11).map fun i => (i, i + 1))) 0.001),
    ("stress: the cube", stressBelow cube 2.5),
    ("stress: the Petersen graph", stressBelow petersen 5.5),
    ("stress: planted, the least stress of the Petersen graph has an edge through a node",
      petersen.nearEdges (petersen.stressPlaces (clearance := 0)) (1 / 10) != []),
    ("stress: with room for the nodes no edge of the graphs is near another node",
      [petersen, cube, utility].all fun g => g.nearEdges g.stressPlaces == []),
    ("stress: the nodes that stay near an edge in a crowded drawing are listed",
      let P := dodecahedron.stressPlaces
      dodecahedron.nearEdges P != [] && dodecahedron.nearEdges P (1 / 5) == []),
    ("stress: room does not make crossings", [petersen, cube, utility, dodecahedron].all fun g =>
      let edges (P : Array (Rat × Rat)) := (g.straightCrossings P).countP fun
        | .edges .. => true
        | _ => false
      edges g.stressPlaces ≤ edges (g.stressPlaces (clearance := 0))),
    ("stress: a grid has no crossing and little stress",
      let grid := onNodes 25 ((List.range 5).flatMap fun i => (List.range 5).flatMap fun j =>
        (if i < 4 then [(5 * i + j, 5 * i + j + 5)] else []) ++
          (if j < 4 then [(5 * i + j, 5 * i + j + 1)] else []))
      stressBelow grid 7 && grid.straightCrossings grid.stressPlaces == []),
    ("stress: the parts of a graph do not meet",
      let g := onNodes 7 [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
      g.straightCrossings g.stressPlaces == []),
    ("stress: a layout by the old renderer has every node and edge",
      let l := petersen.fixedLayoutExact petersen.stressPlaces
      l.nodes.size == 10 && l.edges.size == 15),
    ("planar: the numbers of planar graphs with at most five nodes",
      (List.range 6).map planarCount == [1, 1, 2, 8, 64, 1023]),
    ("planar: thinned grids with shuffled nodes", (List.range 40).all fun k =>
      let g := thinned (2 + k % 4) (3 + k % 3) (k + 1) (40 + k * 7 % 61)
      clear g g.planarPlaces?),
    ("planar: the dodecahedron", clear dodecahedron dodecahedron.planarPlaces? &&
      (dodecahedron.faces?).map (·.map List.length) == some (List.replicate 12 5)),
    ("planar: crowded nodes get room, and the corners of the polygon stay",
      let outer := [0, 1, 2, 3, 4]
      let corners (P : Array (Rat × Rat)) := outer.map (Graph.placeOf P)
      match dodecahedron.planarPlaces? outer 4, dodecahedron.planarPlaces? outer 4 0 with
      | some P, some Q => leastDistance2 P > 1 / 3 && leastDistance2 Q < 3 / 10 &&
        corners P == corners Q
      | _, _ => false),
    ("planar: a given outer polygon", clear cube (cube.planarPlaces? [0, 1, 5, 4]) &&
      clear dodecahedron (dodecahedron.planarPlaces? [0, 1, 2, 3, 4])),
    ("planar: no drawing inside a polygon that is not possible",
      (complete 4).planarPlaces? [0, 1, 2, 3] == none && cube.planarPlaces? [0, 2, 5] == none),
    ("planar: a polygon with a node twice, too few or none of the graph is refused",
      cube.planarPlaces? [0, 1, 0] == none && cube.planarPlaces? [0, 1] == none &&
        cube.planarPlaces? [0, 1, 8] == none),
    ("planar: none for graphs that are not planar",
      [complete 5, utility, petersen, subdivided (complete 5), subdivided utility].all fun g =>
        g.planarPlaces? == none && g.faces? == none),
    ("barycentres: none when a node has no path to the polygon",
      (onNodes 4 [(0, 1), (1, 2), (2, 0)]).barycentres? [0, 1, 2] == none),
    ("barycentres: a graph that comes apart without two nodes can have crossings",
      ((onNodes 5 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (0, 4), (1, 4)]).barycentres?
        [0, 1, 2]).any fun P => (onNodes 5 [(0, 1), (0, 3), (0, 4)]).straightCrossings P != [])]

/-- Writes the pictures of the checks as PNG files into the folder `dir`, to look at. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let layered (o : Graph.LayeredOptions) : Picture Rat :=
    { (flow.layered o).picture with unit := some 40 }
  let given (g : Graph) (P : Array (Rat × Rat)) := (g.at (.given P)).picture
  for (name, pic) in [("sample", sample), ("chain", (panel "m" chainPanel).picture),
      ("cube-planar", cubePicture), ("cube-stress", given cube cube.stressPlaces),
      ("petersen-stress", given petersen petersen.stressPlaces),
      ("dodecahedron-planar", given dodecahedron (dodecahedron.planarPlaces?.getD #[])),
      ("grid-planar", let g := thinned 4 5 3 80; given g (g.planarPlaces?.getD #[])),
      ("grid-stress", let g := thinned 4 5 3 80; given g g.stressPlaces),
      ("layered", layered {}),
      ("layered-right", layered { direction := .leftToRight, routing := .orthogonal }),
      ("layered-bundled", layered { routing := .bundled })] do
    match pic.toPng with
    | .ok bytes => IO.FS.writeBinFile (dir / s!"graphs-{name}.png") bytes
    | .error e => throw (.userError e)

end PILeanTest.PanelGraphs
