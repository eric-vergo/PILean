/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# The gallery of combinatorial diagrams and their checks

One figure for each kind of `PILean.Diagram`.

`checks` compares the edges, the cells, the entries, the strands, the steps and the members of the
figures with lists that are written out (`dataChecks`). The figures pass the layout checks of plane
figures in both themes. The exact layouts have the properties they are made for: Hasse edges go up,
the tidy layout keeps siblings apart, and circle points are on the circle. The loops of graphs have
their marks, their arrowheads and the names beside them on the page (`loopChecks`). Hostile data is
refused within the caps.

`gallery` lists the figures by file name, light and dark, for `pilean-gallery` and the goldens of
`lake test`.
-/

namespace PILeanTest.Diagrams

open PILean PILean.Diagram

/-! ### Graphs: the Petersen graph -/

/-- The 2-subsets of `{0, …, 4}` in lexicographic order: the vertices of the Kneser graph
`K(5, 2)`, which is the Petersen graph. -/
def pairs5 : List (Nat × Nat) :=
  (List.range 5).flatMap fun a => ((List.range 5).filter (a < ·)).map fun b => (a, b)

/-- The Petersen graph as the Kneser graph `K(5, 2)`: two 2-subsets are adjacent when they are
disjoint. -/
def petersenGraph : FinGraph where
  n := 10
  adj i j :=
    let (a, b) := pairs5.getD i.val (0, 0)
    let (c, d) := pairs5.getD j.val (0, 0)
    a != c && a != d && b != c && b != d
  names := (pairs5.map fun (a, b) => s!"{a}{b}").toArray

/-- The drawing's positions: the outer 5-cycle `01, 23, 04, 12, 34` on the unit circle and each
one's neighbour among the others (`24, 14, 13, 03, 02`) at half the radius, at the same angle. -/
def petersenLayout : Layout :=
  let outer := [0, 7, 3, 4, 9]
  let inner := [8, 6, 5, 2, 1]
  let at_ := fun (r : Rat) (k : Nat) =>
    let p := (Layout.circular 5).pos k
    (r * p.1, r * p.2)
  Layout.given ((List.range 10).map fun v =>
    match outer.idxOf? v, inner.idxOf? v with
    | some k, _ => at_ 1 k
    | none, some k => at_ (1 / 2) k
    | none, none => (0, 0)).toArray

/-- The Petersen graph, drawn as a pentagon around a pentagram. -/
@[figure illustration]
def petersen : Diagram :=
  { petersenGraph.draw petersenLayout with
    title := "The Petersen graph, the Kneser graph K(5, 2)", width := 340 }

/-! ### Hasse diagrams: the Boolean lattice of a 3-set -/

/-- The subsets of `{1, 2, 3}` as bit masks `0, …, 7`, ordered by inclusion. -/
def booleanLattice : FinPoset where
  n := 8
  le i j := i.val &&& j.val == i.val
  names := #["∅", "\\{1\\}", "\\{2\\}", "\\{1,2\\}", "\\{3\\}", "\\{1,3\\}", "\\{2,3\\}",
    "\\{1,2,3\\}"]

/-- The Hasse diagram of the subsets of `{1, 2, 3}`: a cube. -/
@[figure illustration]
def cube : Diagram := { booleanLattice.figure with title := "Subsets of {1, 2, 3}", width := 300 }

/-- The name of the subset of `{1, 2, 3}` whose bit mask is `i` (bit `k` for the element
`k + 1`): `∅`, or its elements in increasing order between braces, written `\{` and `\}`, because
LaTeX does not draw plain braces. -/
def maskName (i : Nat) : String :=
  let s := ((List.range 3).filter fun k => i.testBit k).map (· + 1)
  if s.isEmpty then "∅" else "\\{" ++ ",".intercalate (s.map toString) ++ "\\}"

/-! ### Young diagrams and tableaux -/

/-- The Young diagram of `(5, 3, 3, 1)`, English notation. -/
def shape5331 : YoungShape := { rows := [5, 3, 3, 1] }

/-- The Young diagram of the partition `(5, 3, 3, 1)` of 12. -/
@[figure illustration]
def young : Diagram :=
  { shape5331.figure with title := "The Young diagram of (5, 3, 3, 1)", width := 220 }

/-- A semistandard tableau of shape `(4, 3, 1)` in French notation. -/
def ssyt : Tableau := { entries := [[1, 1, 2, 4], [2, 3, 4], [4]], convention := .french }

/-- A semistandard Young tableau, French notation. -/
@[figure illustration]
def tableau : Diagram :=
  { ssyt.figure with
    title := "A semistandard tableau of shape (4, 3, 1), French notation", width := 200 }

/-! ### Permutations -/

/-- The permutation `4 2 5 1 3` in one-line notation (values from 1). -/
def perm : FinPerm := { values := [3, 1, 4, 0, 2] }

/-- The permutation in two-line notation. -/
@[figure illustration]
def permTwoLine : Diagram :=
  { perm.figure FinPerm.twoLine with title := "The permutation 42513 in two-line notation" }

/-- The permutation matrix. -/
@[figure illustration]
def permMatrix : Diagram :=
  { perm.figure FinPerm.matrix with title := "The permutation matrix of 42513", width := 200 }

/-- The cycle diagram. -/
@[figure illustration]
def permCycles : Diagram :=
  { perm.figure FinPerm.cycles with title := "The cycles of 42513: (1 4)(2)(3 5)", width := 260 }

/-- The wiring diagram. -/
@[figure illustration]
def permWiring : Diagram :=
  { perm.figure FinPerm.wiring with title := "The wiring diagram of 42513: six inversions" }

/-! ### Trees -/

/-- A rooted tree on twelve vertices: the parent of each. -/
def treeParents : List (Option Nat) :=
  [none, some 0, some 0, some 0, some 1, some 1, some 2, some 3, some 3, some 3, some 7, some 7]

/-- The tree as a forest. -/
def rooted : Forest := ⟨12, fun c => treeParents.getD c none, #[]⟩

/-- A rooted tree in the tidy layout. -/
@[figure illustration]
def tree : Diagram := { rooted.figure with title := "A rooted tree, tidy layout" }

/-- The binary search tree of the keys `5, 3, 8, 1, 4, 7, 9, 2, 6` inserted in that order:
vertex `k` holds key `k + 1`. -/
def bst : BinTree where
  n := 9
  left := fun v => match v with | 4 => some 2 | 2 => some 0 | 7 => some 6 | 6 => some 5 | _ => none
  right := fun v => match v with | 4 => some 7 | 2 => some 3 | 0 => some 1 | 7 => some 8 | _ => none
  names := #["1", "2", "3", "4", "5", "6", "7", "8", "9"]

/-- The vertices below and at `v`, at most `fuel` levels deep: those of the left subtree, `v`, and
those of the right subtree. -/
def inorder (B : BinTree) : Nat → Option Nat → List Nat
  | fuel + 1, some v => inorder B fuel (B.left v) ++ v :: inorder B fuel (B.right v)
  | _, _ => []

/-- A binary search tree. -/
@[figure illustration]
def binaryTree : Diagram :=
  { bst.figure with title := "A binary search tree of 1, …, 9", width := 320 }

/-! ### Set systems -/

/-- The numbers `1, …, 12` and their multiples of 2, 3 and 5 (element `x` is the number
`x + 1`). -/
def multiples : SetSystem where
  n := 12
  sets := [2, 3, 5].map fun m => (List.range 12).filter fun x => (x + 1) % m == 0
  names := ((List.range 12).map fun x => toString (x + 1)).toArray
  setNames := #["2ℤ", "3ℤ", "5ℤ"]

/-- A Venn diagram of the multiples of 2, 3 and 5 up to 12. -/
@[figure illustration]
def venn : Diagram :=
  { multiples.vennFigure with title := "Multiples of 2, 3 and 5 up to 12" }

/-- The Fano plane: the points `0, …, 6` and its seven lines. -/
def fanoPlane : SetSystem where
  n := 7
  sets := [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]
  names := #["1", "2", "3", "4", "5", "6", "7"]
  setNames := #["L1", "L2", "L3", "L4", "L5", "L6", "L7"]

/-- The incidences of the Fano plane. -/
@[figure illustration]
def fano : Diagram :=
  { fanoPlane.incidenceFigure with title := "Points and lines of the Fano plane" }

/-! ### Paths and boards -/

/-- The Dyck word `UUDUUDDDUD` (`true` for up). -/
def dyckWord : List Bool := [true, true, false, true, true, false, false, false, true, false]

/-- A Dyck path of semilength 5. -/
@[figure illustration]
def dyck : Diagram :=
  { (LatticePath.ofDyck dyckWord).figure with title := "The Dyck path UUDUUDDDUD" }

/-- The Ferrers board of `(4, 3, 1)`. -/
def board : Polyomino := Polyomino.ferrers [4, 3, 1]

/-- A Ferrers board. -/
@[figure illustration]
def ferrers : Diagram := { board.draw with title := "The Ferrers board of (4, 3, 1)", width := 200 }

/-! ### The gallery -/

/-- The figures by file stem. -/
def figures : Array (String × Diagram) :=
  #[("diagram-petersen", petersen), ("diagram-cube", cube), ("diagram-young", young),
    ("diagram-tableau", tableau), ("diagram-perm-two-line", permTwoLine),
    ("diagram-perm-matrix", permMatrix), ("diagram-perm-cycles", permCycles),
    ("diagram-perm-wiring", permWiring), ("diagram-tree", tree),
    ("diagram-binary-tree", binaryTree),
    ("diagram-venn", venn), ("diagram-fano", fano), ("diagram-dyck", dyck),
    ("diagram-ferrers", ferrers)]

/-- The gallery's files: each figure as a plane figure, light and dark. -/
def gallery : Array (String × Plane.Figure) :=
  figures.map (fun (n, d) => (n ++ ".svg", d.toPlane)) ++
    figures.map (fun (n, d) => (n ++ "-dark.svg", d.dark.toPlane))

/-! ### Checks -/

/-- The conditions on the data refuse wrong data. -/
def faultChecks : Array (String × Bool) :=
  #[("tableau: a filling that is not semistandard is refused by IsSemistandard",
      !decide (Tableau.IsSemistandard { entries := [[2, 1], [3]] }) &&
        !decide (Tableau.IsSemistandard { entries := [[1, 2], [1]] }) &&
        !decide (Tableau.IsSemistandard { entries := [[1], [2, 3]] })),
    ("permutation: the crossings are the inversions on 200 random permutations",
      (List.range 200).all fun seed =>
        let vals := (List.range 7).foldl (fun (acc : List Nat × Nat) _ =>
          let (l, s) := acc
          let s' := (s * 1103515245 + 12345) % 2147483648
          let free := (List.range 7).filter (!l.contains ·)
          (l ++ [free.getD (s' / 65536 % free.length) 0], s')) ([], seed + 1) |>.1
        let σ : FinPerm := { values := vals }
        crossingPairs σ.wiring.strands == σ.inversions && decide σ.IsPerm),
    ("permutation: a list that is not a permutation is refused by IsPerm",
      !decide (FinPerm.IsPerm { values := [0, 0, 1] }) &&
        !decide (FinPerm.IsPerm { values := [1, 2, 3] })),
    ("tree: a cycle in the parent links is refused by IsForest",
      !decide (Forest.IsForest ⟨3, fun c => some ((c + 1) % 3), #[]⟩)),
    ("venn: a set with an overfull region does not fit",
      !(SetSystem.mk 5 [[0, 1, 2, 3]] #[] #[]).fits),
    ("path: a word that dips below the axis is not a Dyck word",
      !LatticePath.isDyck [true, false, false, true] && !LatticePath.isDyck [true, true])]

/-- The different numbers of a list, ordered by divisibility. -/
def divisibility (numbers : List Nat) : FinPoset :=
  let ns := numbers.eraseDups
  { n := ns.length, le := fun i j => ns[j] % ns[i] == 0, names := (ns.map toString).toArray }

/-- The covers `(i, j)` with a third element `k` on their line at the layout, as `(i, j, k)`. -/
def passedOn (P : FinPoset) (L : Layout) : List (Nat × Nat × Nat) :=
  P.coverPairs.flatMap fun (i, j) => (List.range P.n).filterMap fun k =>
    let (p, q, r) := (L.pos i, L.pos j, L.pos k)
    if k ≠ i && k ≠ j && p.2 ≤ r.2 && r.2 ≤ q.2 &&
        (q.1 - p.1) * (r.2 - p.2) == (q.2 - p.2) * (r.1 - p.1) then some (i, j, k) else none

/-- The places of the elements when each layer is centered, without a move of a layer. -/
def centeredPlaces (P : FinPoset) : Array (Rat × Rat) :=
  ((List.range P.n).map fun i =>
    let layer := (P.layers.toList.find? (·.contains i)).getD []
    (FinPoset.centered layer.length (layer.idxOf i), (P.heights.getD i 0 : Rat))).toArray

/-- The layouts have the properties they are drawn for. -/
def layoutChecks : Array (String × Bool) :=
  let bl := booleanLattice
  let up := fun (P : FinPoset) =>
    P.coverPairs.all fun (i, j) => (P.layout.pos i).2 < (P.layout.pos j).2
  let tidyApart := fun (F : Forest) =>
    let L := F.layout
    (List.range F.n).all fun v =>
      let cs := F.children v
      (cs.zip cs.tail).all (fun (a, b) => (L.pos a).1 + 1 ≤ (L.pos b).1) &&
        (cs.isEmpty || (L.pos v).1 * 2 == (L.pos (cs.headD 0)).1 + (L.pos (cs.getLastD 0)).1)
  let samePos := fun (L : Layout) (n : Nat) =>
    (List.range n).any fun i => (List.range n).any fun j => i < j && L.pos i == L.pos j
  #[("hasse: every cover goes up the page (cube, divisors of 60, a chain, an antichain)",
      up bl && up (FinPoset.mk 12 (fun i j =>
        let ds := [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
        ds.getD j.val 1 % ds.getD i.val 1 == 0) #[] #[]) &&
      up { n := 6, le := fun i j => decide (i ≤ j) } && up { n := 4, le := fun i j => i == j }),
    ("hasse: no two elements share a position", !samePos bl.layout 8),
    ("hasse: the line of 3 | 60 does not go through the dot of 4, and only the top layer is moved",
      let P := divisibility [1, 2, 3, 4, 5, 60]
      (List.range 6).map P.layout.pos ==
        [(0, 0), (-1, 1), (0, 1), (0, 2), (1, 1), (1 / 2, 3)] &&
      passedOn P (Layout.given #[(0, 0), (-1, 1), (0, 1), (0, 2), (1, 1), (0, 3)]) == [(2, 5, 3)]),
    ("hasse: no line goes through a third element, for divisibility on many sets of numbers",
      let clear := fun (P : FinPoset) => (passedOn P P.layout).isEmpty && up P
      ((List.range 60).all fun a => clear (divisibility
        ((List.range 14).map fun k => 1 + k * (a % 7 + 1) + (a * k * k) % 11))) &&
      -- sets where a line goes through an element when each layer is centered
      [[1, 2, 3, 4, 5, 60], [1, 2, 3, 4, 5, 6, 60], [1, 2, 3, 5, 4, 8, 16, 240]].all fun ns =>
        let P := divisibility ns
        clear P && !(passedOn P (Layout.given (centeredPlaces P))).isEmpty),
    ("hasse: an order whose lines are clear has centered layers",
      let P := divisibility [1, 2, 3, 4, 6, 12]
      (List.range 6).map P.layout.pos ==
        [(0, 0), (-1 / 2, 1), (1 / 2, 1), (-1 / 2, 2), (1 / 2, 2), (0, 3)] &&
      (List.range 5).map (FinPoset.layout ⟨5, fun i j => i == j || i.val == 0 || j.val == 4 ||
          (i.val == 1 && j.val == 2), #[], #[]⟩).pos ==
        [(0, 0), (-1 / 2, 1), (0, 2), (1 / 2, 1), (0, 3)]),
    ("tree: siblings at least 1 apart, each parent centred over its first and last child",
      tidyApart rooted && tidyApart ⟨30, fun c => if c = 0 then none else some ((c - 1) / 3), #[]⟩),
    ("tree: no two vertices share a position", !samePos rooted.layout 12 &&
      !samePos bst.layout 9),
    ("tree: a vertex in a cycle is drawn below the forest",
      let F : Forest := ⟨4, fun c => if c = 0 then none else if c = 1 then some 0
        else some (5 - c), #[]⟩
      (F.layout.pos 2).2 < -1 && (F.layout.pos 3).2 < -1),
    ("circle: the circular layout's points are exactly on the circle, for n up to 40",
      (List.range 41).all fun n => (List.range n).all fun i =>
        let p := (Layout.circular n).pos i
        p.1 * p.1 + p.2 * p.2 == 1),
    ("circle: the points are within 1e-5 of the equally spaced angles",
      (List.range 13).all fun n => (List.range n).all fun i =>
        let p := (Layout.circular n).pos i
        let θ := 3.141592653589793 / 2 - 2 * 3.141592653589793 * i.toFloat / n.toFloat
        (Exact.toFloat p.1 - θ.cos).abs < 1e-5 && (Exact.toFloat p.2 - θ.sin).abs < 1e-5),
    ("venn: each region's places are inside exactly its circles", slotsOk)]

/-- Six vertices with loops, and an arrow in each direction between neighbors. -/
def twoWayRing : FinGraph where
  n := 6
  adj a b := a == b || b.val == (a.val + 1) % 6 || a.val == (b.val + 1) % 6
  directed := true

/-- Graphs with loops, by name, with their layouts: at each vertex of a circle with two-way edges,
at one vertex without another edge, at each pair of a complete graph, at two vertices, at one, on a
grid with an inner vertex, with long names, and among many vertices. -/
def loopGraphs : List (String × FinGraph × Layout) :=
  let on := fun (name : String) (g : FinGraph) => (name, g, g.layout)
  let ring := fun (n : Nat) (adj : Nat → Nat → Bool) =>
    ({ n, adj := fun a b => adj a b, directed := true } : FinGraph)
  [on "two-way ring" twoWayRing,
    on "doubling" (ring 7 fun a b => b == 2 * a % 7), on "complete" (ring 5 fun _ _ => true),
    on "pair" (ring 2 fun _ _ => true), on "one vertex" (ring 1 fun _ _ => true),
    on "many" (ring 20 fun a b => a == b || b == a * 3 % 20),
    on "long names" { ring 3 (fun a b => a ≤ b) with names := #["start", "middle", "$x^2$"] },
    ("grid", ring 9 fun a b => a == b || b == a + 1 && a % 3 != 2 || b == a + 3, .grid 3),
    ("loop toward the first side of a name", ring 1 fun _ _ => true,
      { pos := fun _ => (0, 0), loopDir := fun _ => some (20 / 29, 21 / 29) })]

/-- The point of the page where an arrowhead ends, for each arrowhead among the shapes. -/
partial def headTips : Canvas.Shape → List Point
  | .group ss .. => ss.toList.flatMap headTips
  | .tagged _ s => headTips s
  | .path p (some _) none .. => match p.cmds.toList with
    | .move q :: _ => [q]
    | _ => []
  | _ => []

/-- True if on the page the name of each vertex with a loop is outside the loop, more than 30
degrees from the direction of the loop, where the control points of the loop are. -/
def namesBesideLoops (g : FinGraph) (L : Layout) (d : Diagram) : Bool :=
  let placed := d.toPlane.autoPlaced
  (List.range g.n).all fun i =>
    let u := Exact.PlanePoint.toPoint (g.loopDir g.edgePairs L i)
    !g.hasLoop i || placed.leaves.any fun lf => match lf.geom with
      | .label s p side _ => s == g.label i && p == Exact.PlanePoint.toPoint (L.pos i) &&
        side.screenDir.x * u.x - side.screenDir.y * u.y < 0.86
      | _ => false

/-- The loops of graphs: their marks, and how they are drawn. -/
def loopChecks : Array (String × Bool) :=
  let marks := fun (g : FinGraph) (L : Layout) (ok : Nat → Shape → Bool) =>
    g.edgePairs.all fun (i, j) => i != j ||
      ((g.draw L).marks.filter (·.part == .edge i i)).map (fun m => ok i m.shape) == [true]
  let closed := fun (L : Layout) (i : Nat) (ps : List QPoint) =>
    ps.length > 20 && ps.head? == some (L.pos i) && ps.getLast? == some (L.pos i)
  let arrowAt := fun (L : Layout) (i : Nat) (s : Shape) => match s with
    | .curvedArrow ps => closed L i ps
    | _ => false
  let lineAt := fun (L : Layout) (i : Nat) (s : Shape) => match s with
    | .polyline ps => closed L i ps
    | _ => false
  let each := loopGraphs.toArray.flatMap fun (name, g, L) =>
    let d := g.draw L
    let env := d.toPlane.env
    let ps := env.ps
    #[(s!"loops, {name}: a loop of a directed graph is one arrow into its vertex",
        marks g L (arrowAt L)),
      (s!"loops, {name}: without arrowheads or directions, a loop is a line",
        marks { g with arrowheads := false } L (lineAt L) &&
          marks { g with directed := false } L (lineAt L)),
      (s!"loops, {name}: each edge has one arrowhead, at the edge of the halo of its dot",
        g.edgePairs.all fun e =>
          let mark := (d.marks.find? (·.part == .edge e.1 e.2)).getD default
          let it := Mark.toItemIn d.headGap d.marks mark
          let q := env.frame.toScreen (Exact.PlanePoint.toPoint (L.pos e.2))
          match (Plane.drawItem env it).toList.flatMap headTips with
          | [tip] => ((tip - q).norm - (ps.markerRadius + ps.markerRing)).abs < 0.25
          | _ => false),
      (s!"loops, {name}: the names are beside the loops", namesBesideLoops g L d),
      (s!"loops, {name}: no layout problem ({d.toPlane.checkMessages})",
        d.toPlane.checkMessages.isEmpty && d.dark.toPlane.checkMessages.isEmpty)]
  let g := twoWayRing
  let L := g.layout
  each ++ #[("loops: on a circle, a loop is outside the circle", loopGraphs.all fun (name, g, L) =>
      name == "grid" || g.n < 3 || (List.range g.n).all fun i =>
        let loop := ((g.draw L).marks.find? (·.part == .edge i i)).getD default
        !g.hasLoop i || match loop.shape with
          | .curvedArrow ps => ps.all fun p => p.1 * p.1 + p.2 * p.2 ≥ 1
          | _ => false),
    ("loops: in a picture, the name of a vertex is not on the side of its loop",
      (List.range 6).all fun i => (g.nameSide g.edgePairs L i).drawn !=
        sideToward (g.loopDir g.edgePairs L i))]

/-- Hostile data is refused within the caps, quickly (each builder checks its cap before any
work that grows with the data). -/
def boundChecks : Array (String × Bool) :=
  let note := fun (d : Diagram) => d.marks.length == 1 && d.edges.isEmpty && d.cells.isEmpty
  #[("bounds: a graph of a billion vertices is a note",
      note (FinGraph.figure { n := 1000000000, adj := fun _ _ => true })),
    ("bounds: an order on a billion elements is a note",
      note (FinPoset.figure { n := 1000000000, le := fun _ _ => true })),
    ("bounds: a Young diagram with a billion cells is a note",
      note (YoungShape.figure { rows := [1000000000] }) &&
        note (YoungShape.figure { rows := List.replicate 100000 1000 })),
    ("bounds: a tableau with too many cells is a note",
      note (Tableau.figure { entries := List.replicate 5000 [1] })),
    ("bounds: a permutation of 100000 values is a note in every drawing",
      let σ : FinPerm := { values := List.range 100000 }
      [FinPerm.matrix, FinPerm.wiring, FinPerm.cycles, FinPerm.twoLine, FinPerm.oneLine].all
        fun f => note (σ.figure f)),
    ("bounds: a forest of a billion vertices is a note",
      note (Forest.figure ⟨1000000000, fun _ => none, #[]⟩)),
    ("bounds: a path of 100000 steps, or with a long step, is a note",
      note (LatticePath.ofDyck (List.replicate 100000 true)).figure &&
        note (LatticePath.figure ⟨[(1000000000, 0)]⟩)),
    ("bounds: a Venn diagram of four sets, or of a million elements, is a note",
      note (SetSystem.vennFigure ⟨3, [[0], [1], [2], [0]], #[], #[]⟩) &&
        note (SetSystem.vennFigure ⟨1000000, [[0]], #[], #[]⟩) &&
        note (SetSystem.incidenceFigure ⟨1000000, [[0]], #[], #[]⟩))]

/-- The figures pass the layout checks of plane figures in both themes. -/
def planeChecks : Array (String × Bool) :=
  gallery.map fun (n, f) => (s!"layout checks: {n} has no problems ({f.checkMessages})",
    f.checkMessages.isEmpty)

/-- The data of the figures, computed. -/
def dataChecks : Array (String × Bool) :=
  #[("the data of `petersen`",
      decide (
        pairs5 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] ∧
        (List.range 10).map petersenGraph.label =
          (List.range 10).map (fun i => s!"{(pairs5.getD i (0, 0)).1}{(pairs5.getD i (0, 0)).2}") ∧
        petersen.edges = (List.range 10).flatMap (fun i => ((List.range 10).filter fun j =>
          i < j && [(pairs5.getD i (0, 0)).1, (pairs5.getD i (0, 0)).2].all fun x =>
            ![(pairs5.getD j (0, 0)).1, (pairs5.getD j (0, 0)).2].contains x).map (i, ·)) ∧
        petersen.edges = [(0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8),
          (3, 4), (3, 5), (3, 7), (4, 9), (5, 8), (6, 7)])),
    ("the data of `cube`",
      decide ((List.range 8).map booleanLattice.toFinGraph.label = (List.range 8).map maskName ∧
        cube.edges = [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4,
          6),
          (5, 7), (6, 7)] ∧
        booleanLattice.IsPartialOrder)),
    ("the data of `young`",
      decide (shape5331.rows = [5, 3, 3, 1] ∧
        young.cells = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (2,
          1),
          (2, 2), (3, 0)])),
    ("the data of `tableau`",
      decide (ssyt.IsSemistandard ∧
        ssyt.shape = [4, 3, 1] ∧
        ssyt.convention = .french ∧
        tableau.entries = [((0, 0), "1"), ((0, 1), "1"), ((0, 2), "2"), ((0, 3), "4"), ((1, 0),
          "2"),
          ((1, 1), "3"), ((1, 2), "4"), ((2, 0), "4")])),
    ("the data of `permTwoLine`",
      decide (perm.IsPerm ∧
        perm.values.map (perm.text ·) = ["4", "2", "5", "1", "3"] ∧
        permTwoLine.entries = [((0, 0), "1"), ((0, 1), "2"), ((0, 2), "3"), ((0, 3), "4"),
          ((0, 4), "5"), ((1, 0), "4"), ((1, 1), "2"), ((1, 2), "5"), ((1, 3), "1"),
          ((1, 4), "3")])),
    ("the data of `permMatrix`",
      decide (permMatrix.cells = [(0, 3), (1, 1), (2, 4), (3, 0), (4, 2)])),
    ("the data of `permCycles`",
      decide ((List.range 5).map perm.toFinGraph.label = ["1", "2", "3", "4", "5"] ∧
        perm.apply 0 = 3 ∧
        perm.apply 3 = 0 ∧
        perm.apply 1 = 1 ∧
        perm.apply 2 = 4 ∧
        perm.apply 4 = 2 ∧
        permCycles.edges = [(0, 3), (1, 1), (2, 4), (3, 0), (4, 2)])),
    ("the data of `permWiring`",
      decide (crossingPairs permWiring.strands = [(0, 1), (0, 3), (0, 4), (1, 3), (2, 3), (2, 4)])),
    ("the data of `tree`",
      decide (rooted.IsForest ∧
        (List.range 12).map rooted.toFinGraph.label = (List.range 12).map toString ∧
        tree.edges = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (3, 8), (3, 9), (7,
          10),
          (7, 11)])),
    ("the data of `binaryTree`",
      decide (
        (List.range 9).map bst.toForest.toFinGraph.label = (List.range 9).map (toString <| · + 1) ∧
        binaryTree.edges = [(0, 1), (2, 0), (2, 3), (4, 2), (4, 7), (6, 5), (7, 6), (7, 8)] ∧
        bst.OneParent ∧
        bst.SidesHold bst.layout ∧
        inorder bst 9 (some 4) = List.range 9)),
    ("the data of `venn`",
      decide ((List.range 12).map multiples.name = (List.range 12).map (toString <| · + 1) ∧
        multiples.sets.length = 3 ∧
        (∀ s < 3, let m := [2, 3, 5].getD s 0
          multiples.setNames.getD s "" = s!"{m}ℤ" ∧
          ∀ x < 12, multiples.mem x s = true ↔ m ∣ x + 1) ∧
        venn.members.map (fun (x, k, _) => (x, k)) = [(0, 0), (1, 1), (2, 2), (3, 1), (4, 4), (5,
          3),
          (6, 0), (7, 1), (8, 2), (9, 5), (10, 0), (11, 3)])),
    ("the data of `fano`",
      decide (fanoPlane.sets = [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6],
          [2, 4, 5]] ∧
        (List.range 14).map fanoPlane.toFinGraph.label =
          (List.range 7).map (toString <| · + 1) ++ (List.range 7).map (s!"L{· + 1}") ∧
        fano.edges = [(0, 7), (0, 8), (0, 9), (1, 7), (1, 10), (1, 11), (2, 7), (2, 12), (2, 13),
          (3, 8), (3, 10), (3, 12), (4, 8), (4, 11), (4, 13), (5, 9), (5, 10), (5, 13), (6, 9),
          (6, 11), (6, 12)])),
    ("the data of `dyck`",
      decide (LatticePath.isDyck dyckWord = true ∧
        dyck.steps.map (fun (_, _, q) => q) = [(1, 1), (2, 2), (3, 1), (4, 2), (5, 3), (6, 2), (7,
          1),
          (8, 0), (9, 1), (10, 0)])),
    ("the data of `ferrers`",
      decide (ferrers.cells = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (0, 2)]))]

/-- Every check of this module. -/
def checks : Array (String × Bool) :=
  dataChecks ++ faultChecks ++ layoutChecks ++ loopChecks ++ boundChecks ++ planeChecks

end PILeanTest.Diagrams
