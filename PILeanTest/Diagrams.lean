/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# The gallery of combinatorial diagrams, their specifications and their checks

One figure for each kind of `PILean.Diagram`, each with the attribute `figure` and a
specification linked by `figure_links`. Each specification states, of the figure itself: the
kind's `Faithful` predicate for its data (every mark is the builder's, with nothing added, so an
extra mark breaks it), what it draws read back from its marks (`Diagram.edges`, `cells`,
`entries`, `strands`, `steps`, `members`) written out in full, its title, and its labels against
the object they name (the Petersen graph's vertex `i` is named by the 2-subset `pairs5[i]`, a
subset of `{1, 2, 3}` by its elements, a number by its value, a line of the Fano plane by its
number). Names are pinned exactly: a relabelling, even one that gives an isomorphic picture,
breaks the specification. The kernel checks each. Changing the data, a label, the title or adding
a mark breaks the specification (`PILeanTest.SpecMutations` compiles such changes).

`checks` holds what the theorems do not: each kind's `Faithful` predicate refuses diagrams with a
planted fault (a mark dropped, added, moved or changed), the figures pass the plane figures'
layout checks in both themes, the exact layouts have the properties they are drawn for (Hasse
edges go up, the tidy layout keeps siblings apart, circle points are on the circle), the loops of
graphs have their marks, their arrowheads and the names beside them on the page (`loopChecks`), and
hostile data is refused within the caps.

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
@[figure]
def petersen : Diagram :=
  { petersenGraph.draw petersenLayout with
    title := "The Petersen graph, the Kneser graph K(5, 2)", width := 340 }

/-- The figure draws the Petersen graph: its vertices are the ten 2-subsets of `{0, …, 4}`
(written out), vertex `i` named by its subset `pairs5[i] = (a, b)` written `ab`; its edges are
exactly the pairs `i < j` of disjoint subsets, fifteen (written out); each vertex's dot and name are at the
layout's position and nothing else is drawn (`FinGraph.Faithful`); and its title says what it
is.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem petersen_spec :
    petersen = (
      { petersenGraph.draw petersenLayout with
        title := "The Petersen graph, the Kneser graph K(5, 2)", width := 340 } : Diagram) ∧
    petersenGraph = ({
      n := 10
      adj i j :=
        let (a, b) := pairs5.getD i.val (0, 0)
        let (c, d) := pairs5.getD j.val (0, 0)
        a != c && a != d && b != c && b != d
      names := (pairs5.map fun (a, b) => s!"{a}{b}").toArray } : FinGraph) ∧
    petersenLayout = (
      let outer := [0, 7, 3, 4, 9]
      let inner := [8, 6, 5, 2, 1]
      let at_ := fun (r : Rat) (k : Nat) =>
        let p := (Layout.circular 5).pos k
        (r * p.1, r * p.2)
      Layout.given ((List.range 10).map fun v =>
        match outer.idxOf? v, inner.idxOf? v with
        | some k, _ => at_ 1 k
        | none, some k => at_ (1 / 2) k
        | none, none => (0, 0)).toArray : Layout) ∧
    (petersenGraph.Faithful petersenLayout petersen ∧
    petersen.title = "The Petersen graph, the Kneser graph K(5, 2)" ∧
    pairs5 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] ∧
    (List.range 10).map petersenGraph.label =
      (List.range 10).map (fun i => s!"{(pairs5.getD i (0, 0)).1}{(pairs5.getD i (0, 0)).2}") ∧
    petersen.edges = (List.range 10).flatMap (fun i => ((List.range 10).filter fun j =>
      i < j && [(pairs5.getD i (0, 0)).1, (pairs5.getD i (0, 0)).2].all fun x =>
        ![(pairs5.getD j (0, 0)).1, (pairs5.getD j (0, 0)).2].contains x).map (i, ·)) ∧
    petersen.edges = [(0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8),
      (3, 4), (3, 5), (3, 7), (4, 9), (5, 8), (6, 7)]) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact ⟨petersenGraph.draw_faithful _, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

figure_links petersen petersen_spec

/-! ### Hasse diagrams: the Boolean lattice of a 3-set -/

/-- The subsets of `{1, 2, 3}` as bit masks `0, …, 7`, ordered by inclusion. -/
def booleanLattice : FinPoset where
  n := 8
  le i j := i.val &&& j.val == i.val
  names := #["∅", "\\{1\\}", "\\{2\\}", "\\{1,2\\}", "\\{3\\}", "\\{1,3\\}", "\\{2,3\\}",
    "\\{1,2,3\\}"]

/-- The Hasse diagram of the subsets of `{1, 2, 3}`: a cube. -/
@[figure]
def cube : Diagram := { booleanLattice.figure with title := "Subsets of {1, 2, 3}", width := 300 }

/-- The name of the subset of `{1, 2, 3}` whose bit mask is `i` (bit `k` for the element
`k + 1`): `∅`, or its elements in increasing order between braces, written `\{` and `\}`, because
LaTeX does not draw plain braces. -/
def maskName (i : Nat) : String :=
  let s := ((List.range 3).filter fun k => i.testBit k).map (· + 1)
  if s.isEmpty then "∅" else "\\{" ++ ",".intercalate (s.map toString) ++ "\\}"

/-- The figure draws exactly the twelve covers of the Boolean lattice (adding one element),
written out, each element `i` named by the subset its bit mask is (`maskName`) and nothing else
drawn; inclusion is a partial order, so its strict order is the transitive closure of those
edges (`FinPoset.transGen_covers_iff`); and its title says what it is.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem cube_spec :
    cube = ({ booleanLattice.figure with
      title := "Subsets of {1, 2, 3}", width := 300 } : Diagram) ∧
    booleanLattice = ({
      n := 8
      le i j := i.val &&& j.val == i.val
      names := #["∅", "\\{1\\}", "\\{2\\}", "\\{1,2\\}", "\\{3\\}", "\\{1,3\\}", "\\{2,3\\}",
        "\\{1,2,3\\}"] } : FinPoset) ∧
    (booleanLattice.Faithful booleanLattice.layout cube ∧ cube.title = "Subsets of {1, 2, 3}" ∧
    (List.range 8).map booleanLattice.toFinGraph.label = (List.range 8).map maskName ∧
    cube.edges = [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6),
      (5, 7), (6, 7)] ∧ booleanLattice.IsPartialOrder) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨booleanLattice.builder_faithful (by decide), rfl, by decide +kernel, by decide +kernel,
    ⟨by decide, by decide, by decide⟩⟩

figure_links cube cube_spec

/-! ### Young diagrams and tableaux -/

/-- The Young diagram of `(5, 3, 3, 1)`, English notation. -/
def shape5331 : YoungShape := { rows := [5, 3, 3, 1] }

/-- The Young diagram of the partition `(5, 3, 3, 1)` of 12. -/
@[figure]
def young : Diagram :=
  { shape5331.figure with title := "The Young diagram of (5, 3, 3, 1)", width := 220 }

/-- The figure draws exactly the twelve cells `(i, j)` with `j < λᵢ` for `λ = (5, 3, 3, 1)`, row
by row, each the unit square of English notation, and nothing else; its title names the
partition.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem young_spec :
    young = ({ shape5331.figure with
      title := "The Young diagram of (5, 3, 3, 1)", width := 220 } : Diagram) ∧
    shape5331 = ({ rows := [5, 3, 3, 1] } : YoungShape) ∧
    (shape5331.Faithful young ∧ young.title = "The Young diagram of (5, 3, 3, 1)" ∧
    shape5331.rows = [5, 3, 3, 1] ∧
    young.cells = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1),
      (2, 2), (3, 0)]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨shape5331.builder_faithful (by decide), rfl, rfl, by decide +kernel⟩

figure_links young young_spec

/-- A semistandard tableau of shape `(4, 3, 1)` in French notation. -/
def ssyt : Tableau := { entries := [[1, 1, 2, 4], [2, 3, 4], [4]], convention := .french }

/-- A semistandard Young tableau, French notation. -/
@[figure]
def tableau : Diagram :=
  { ssyt.figure with
    title := "A semistandard tableau of shape (4, 3, 1), French notation", width := 200 }

/-- The figure draws the cells of `(4, 3, 1)` and writes the filling, written out, in French
notation, and nothing else; the filling is semistandard; its title names the shape and the
notation.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem tableau_spec :
    tableau = (
      { ssyt.figure with
        title := "A semistandard tableau of shape (4, 3, 1), French notation",
        width := 200 } : Diagram) ∧
    ssyt = ({ entries := [[1, 1, 2, 4], [2, 3, 4], [4]], convention := .french } : Tableau) ∧
    (ssyt.Faithful tableau ∧ ssyt.IsSemistandard ∧
    tableau.title = "A semistandard tableau of shape (4, 3, 1), French notation" ∧
    ssyt.shape = [4, 3, 1] ∧ ssyt.convention = .french ∧
    tableau.entries = [((0, 0), "1"), ((0, 1), "1"), ((0, 2), "2"), ((0, 3), "4"), ((1, 0), "2"),
      ((1, 1), "3"), ((1, 2), "4"), ((2, 0), "4")]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨ssyt.builder_faithful (by decide), by decide, rfl, rfl, rfl, by decide +kernel⟩

figure_links tableau tableau_spec

/-! ### Permutations -/

/-- The permutation `4 2 5 1 3` in one-line notation (values from 1). -/
def perm : FinPerm := { values := [3, 1, 4, 0, 2] }

/-- The permutation in two-line notation. -/
@[figure]
def permTwoLine : Diagram :=
  { perm.figure FinPerm.twoLine with title := "The permutation 42513 in two-line notation" }

/-- The figure writes the arguments `1, …, 5` above their values `4 2 5 1 3`, and nothing else
but the bar; its title names the permutation.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem permTwoLine_spec :
    permTwoLine = ({ perm.figure FinPerm.twoLine with
      title := "The permutation 42513 in two-line notation" } : Diagram) ∧
    perm = ({ values := [3, 1, 4, 0, 2] } : FinPerm) ∧
    (perm.FaithfulTwoLine permTwoLine ∧ perm.IsPerm ∧
    permTwoLine.title = "The permutation 42513 in two-line notation" ∧
    perm.values.map (perm.text ·) = ["4", "2", "5", "1", "3"] ∧
    permTwoLine.entries = [((0, 0), "1"), ((0, 1), "2"), ((0, 2), "3"), ((0, 3), "4"),
      ((0, 4), "5"), ((1, 0), "4"), ((1, 1), "2"), ((1, 2), "5"), ((1, 3), "1"),
      ((1, 4), "3")]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨perm.twoLine_faithful, by decide, rfl, by decide +kernel, by decide +kernel⟩

figure_links permTwoLine permTwoLine_spec

/-- The permutation matrix. -/
@[figure]
def permMatrix : Diagram :=
  { perm.figure FinPerm.matrix with title := "The permutation matrix of 42513", width := 200 }

/-- The figure marks exactly the cells `(i, σ i)`: `(0, 3), (1, 1), (2, 4), (3, 0), (4, 2)`, on
the grid and with nothing else drawn; its title names the permutation.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem permMatrix_spec :
    permMatrix = ({ perm.figure FinPerm.matrix with
      title := "The permutation matrix of 42513", width := 200 } : Diagram) ∧
    perm = ({ values := [3, 1, 4, 0, 2] } : FinPerm) ∧
    (perm.FaithfulMatrix permMatrix ∧ permMatrix.title = "The permutation matrix of 42513" ∧
    permMatrix.cells = [(0, 3), (1, 1), (2, 4), (3, 0), (4, 2)]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨perm.matrix_faithful, rfl, by decide +kernel⟩

figure_links permMatrix permMatrix_spec

/-- The cycle diagram. -/
@[figure]
def permCycles : Diagram :=
  { perm.figure FinPerm.cycles with title := "The cycles of 42513: (1 4)(2)(3 5)", width := 260 }

/-- The figure draws exactly the arrows `i → σ i`, written out (the fixed point `1 ↦ 1` as a
loop), each vertex named by its number from 1 and nothing else drawn; the title's cycles
`(1 4)(2)(3 5)` are the cycles of the permutation.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem permCycles_spec :
    permCycles = ({ perm.figure FinPerm.cycles with
      title := "The cycles of 42513: (1 4)(2)(3 5)", width := 260 } : Diagram) ∧
    perm = ({ values := [3, 1, 4, 0, 2] } : FinPerm) ∧
    (perm.FaithfulCycles permCycles ∧
    permCycles.title = "The cycles of 42513: (1 4)(2)(3 5)" ∧
    (List.range 5).map perm.toFinGraph.label = ["1", "2", "3", "4", "5"] ∧
    perm.apply 0 = 3 ∧ perm.apply 3 = 0 ∧ perm.apply 1 = 1 ∧ perm.apply 2 = 4 ∧
    perm.apply 4 = 2 ∧
    permCycles.edges = [(0, 3), (1, 1), (2, 4), (3, 0), (4, 2)]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨perm.cycles_faithful, rfl, by decide +kernel, rfl, rfl, rfl, rfl, rfl,
    by decide +kernel⟩

figure_links permCycles permCycles_spec

/-- The wiring diagram. -/
@[figure]
def permWiring : Diagram :=
  { perm.figure FinPerm.wiring with title := "The wiring diagram of 42513: six inversions" }

/-- The figure draws the five strands, and the pairs of strands that cross are exactly the six
inversions of `42513`, written out, with nothing else drawn but the positions and the two lines;
its title says that there are six.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem permWiring_spec :
    permWiring = ({ perm.figure FinPerm.wiring with
      title := "The wiring diagram of 42513: six inversions" } : Diagram) ∧
    perm = ({ values := [3, 1, 4, 0, 2] } : FinPerm) ∧
    (perm.FaithfulWiring permWiring ∧
    permWiring.title = "The wiring diagram of 42513: six inversions" ∧
    crossingPairs permWiring.strands = [(0, 1), (0, 3), (0, 4), (1, 3), (2, 3), (2, 4)]) := by
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨perm.wiring_faithful, rfl, ?_⟩
  rw [show permWiring.strands = perm.wiring.strands from rfl, perm.wiring_crossings]
  decide

figure_links permWiring permWiring_spec

/-! ### Trees -/

/-- A rooted tree on twelve vertices: the parent of each. -/
def treeParents : List (Option Nat) :=
  [none, some 0, some 0, some 0, some 1, some 1, some 2, some 3, some 3, some 3, some 7, some 7]

/-- The tree as a forest. -/
def rooted : Forest := ⟨12, fun c => treeParents.getD c none, #[]⟩

/-- A rooted tree in the tidy layout. -/
@[figure]
def tree : Diagram := { rooted.figure with title := "A rooted tree, tidy layout" }

/-- The figure draws exactly the eleven parent links `(parent c, c)`, written out, each vertex
named by its number and nothing else drawn; its title says what it is.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem tree_spec :
    tree = ({ rooted.figure with title := "A rooted tree, tidy layout" } : Diagram) ∧
    rooted = (⟨12, fun c => treeParents.getD c none, #[]⟩ : Forest) ∧
    treeParents =
      ([none, some 0, some 0, some 0, some 1, some 1, some 2, some 3, some 3, some 3, some 7,
      some 7] : List (Option Nat)) ∧
    (rooted.Faithful rooted.layout tree ∧ rooted.IsForest ∧
    tree.title = "A rooted tree, tidy layout" ∧
    (List.range 12).map rooted.toFinGraph.label = (List.range 12).map toString ∧
    tree.edges = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (3, 8), (3, 9), (7, 10),
      (7, 11)]) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact ⟨rooted.builder_faithful (by decide), by decide, rfl, by decide +kernel,
    by decide +kernel⟩

figure_links tree tree_spec

/-- The binary search tree of the keys `5, 3, 8, 1, 4, 7, 9, 2, 6` inserted in that order:
vertex `k` holds key `k + 1`. -/
def bst : BinTree where
  n := 9
  left := fun v => match v with | 4 => some 2 | 2 => some 0 | 7 => some 6 | 6 => some 5 | _ => none
  right := fun v => match v with | 4 => some 7 | 2 => some 3 | 0 => some 1 | 7 => some 8 | _ => none
  names := #["1", "2", "3", "4", "5", "6", "7", "8", "9"]

/-- A binary search tree. -/
@[figure]
def binaryTree : Diagram :=
  { bst.figure with title := "A binary search tree of 1, …, 9", width := 320 }

/-- The figure draws exactly the eight parent links of the binary search tree, written out,
vertex `k` named by its key `k + 1` and nothing else drawn; its title says what it is.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). The matchers of the literal
patterns of `bst` are pinned by `figure_pins%`. -/
theorem binaryTree_spec :
    binaryTree = ({ bst.figure with
      title := "A binary search tree of 1, …, 9", width := 320 } : Diagram) ∧
    bst = ({
      n := 9
      left := fun v => match v with
        | 4 => some 2 | 2 => some 0 | 7 => some 6 | 6 => some 5 | _ => none
      right := fun v => match v with
        | 4 => some 7 | 2 => some 3 | 0 => some 1 | 7 => some 8 | _ => none
      names := #["1", "2", "3", "4", "5", "6", "7", "8", "9"] } : BinTree) ∧
    figure_pins% binaryTree ∧
    (bst.toForest.Faithful bst.layout binaryTree ∧
    binaryTree.title = "A binary search tree of 1, …, 9" ∧
    (List.range 9).map bst.toForest.toFinGraph.label = (List.range 9).map (toString <| · + 1) ∧
    binaryTree.edges = [(0, 1), (2, 0), (2, 3), (4, 2), (4, 7), (6, 5), (7, 6), (7, 8)]) := by
  refine ⟨rfl, rfl, by figure_pins, ?_⟩
  exact ⟨bst.builder_faithful (by decide), rfl, by decide +kernel, by decide +kernel⟩

figure_links binaryTree binaryTree_spec

/-! ### Set systems -/

/-- The numbers `1, …, 12` and their multiples of 2, 3 and 5 (element `x` is the number
`x + 1`). -/
def multiples : SetSystem where
  n := 12
  sets := [2, 3, 5].map fun m => (List.range 12).filter fun x => (x + 1) % m == 0
  names := ((List.range 12).map fun x => toString (x + 1)).toArray
  setNames := #["2ℤ", "3ℤ", "5ℤ"]

/-- A Venn diagram of the multiples of 2, 3 and 5 up to 12. -/
@[figure]
def venn : Diagram :=
  { multiples.vennFigure with title := "Multiples of 2, 3 and 5 up to 12" }

/-- The figure writes each number in the region of the sets that contain it (written out as
`(element, region)`), and nothing else but the circles and the sets' names; element `x` is
named by the number `x + 1` it is; set `s` is the multiples of `m = 2, 3, 5` among them and is
named `mℤ`; every number is written inside the circle of each set exactly when it belongs to it
(`SetSystem.venn_inside`); and its title says what it is.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem venn_spec :
    venn = ({ multiples.vennFigure with title := "Multiples of 2, 3 and 5 up to 12" } : Diagram) ∧
    multiples = ({
      n := 12
      sets := [2, 3, 5].map fun m => (List.range 12).filter fun x => (x + 1) % m == 0
      names := ((List.range 12).map fun x => toString (x + 1)).toArray
      setNames := #["2ℤ", "3ℤ", "5ℤ"] } : SetSystem) ∧
    (multiples.FaithfulVenn venn ∧ venn.title = "Multiples of 2, 3 and 5 up to 12" ∧
    (List.range 12).map multiples.name = (List.range 12).map (toString <| · + 1) ∧
    multiples.sets.length = 3 ∧
    (∀ s < 3, let m := [2, 3, 5].getD s 0
      multiples.setNames.getD s "" = s!"{m}ℤ" ∧
      ∀ x < 12, multiples.mem x s = true ↔ m ∣ x + 1) ∧
    venn.members.map (fun (x, k, _) => (x, k)) = [(0, 0), (1, 1), (2, 2), (3, 1), (4, 4), (5, 3),
      (6, 0), (7, 1), (8, 2), (9, 5), (10, 0), (11, 3)] ∧
    ∀ x k p, (x, k, p) ∈ venn.members → ∀ s < 3,
      inside ((vennCentres 3).getD s (0, 0)) p = multiples.mem x s) := by
  refine ⟨rfl, rfl, ?_⟩
  have hl : multiples.sets.length = 3 := by decide
  refine ⟨multiples.venn_faithful, rfl, by decide +kernel, hl, by decide +kernel,
    by decide +kernel, fun x k p hx s hs => ?_⟩
  have := multiples.venn_inside (by decide) (by decide) hx (s := s) (by omega)
  rwa [hl] at this

figure_links venn venn_spec

/-- The Fano plane: the points `0, …, 6` and its seven lines. -/
def fanoPlane : SetSystem where
  n := 7
  sets := [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]
  names := #["1", "2", "3", "4", "5", "6", "7"]
  setNames := #["L1", "L2", "L3", "L4", "L5", "L6", "L7"]

/-- The incidences of the Fano plane. -/
@[figure]
def fano : Diagram :=
  { fanoPlane.incidenceFigure with title := "Points and lines of the Fano plane" }

/-- The figure draws exactly the 21 incidences of the Fano plane, an edge from point `x` to line
`7 + s` for each `x ∈ s`, the seven lines written out, and nothing else
(`FinGraph.Faithful` of the incidence graph); point `x` is named by its number `x + 1` and line
`s` by `L(s + 1)`, exactly; its title says what it is.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem fano_spec :
    fano = ({ fanoPlane.incidenceFigure with
      title := "Points and lines of the Fano plane" } : Diagram) ∧
    fanoPlane = ({
      n := 7
      sets := [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]
      names := #["1", "2", "3", "4", "5", "6", "7"]
      setNames := #["L1", "L2", "L3", "L4", "L5", "L6", "L7"] } : SetSystem) ∧
    (fanoPlane.toFinGraph.Faithful fanoPlane.incidenceLayout fano ∧
    fano.title = "Points and lines of the Fano plane" ∧
    fanoPlane.sets = [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6],
      [2, 4, 5]] ∧
    (List.range 14).map fanoPlane.toFinGraph.label =
      (List.range 7).map (toString <| · + 1) ++ (List.range 7).map (s!"L{· + 1}") ∧
    fano.edges = [(0, 7), (0, 8), (0, 9), (1, 7), (1, 10), (1, 11), (2, 7), (2, 12), (2, 13),
      (3, 8), (3, 10), (3, 12), (4, 8), (4, 11), (4, 13), (5, 9), (5, 10), (5, 13), (6, 9),
      (6, 11), (6, 12)]) := by
  refine ⟨rfl, rfl, ?_⟩
  have h : fano = { fanoPlane.incidence with title := "Points and lines of the Fano plane" } := by
    unfold fano SetSystem.incidenceFigure
    rw [Diagram.capped_of (by decide)]
  refine ⟨?_, rfl, rfl, by decide +kernel, by decide +kernel⟩
  rw [h]
  exact fanoPlane.toFinGraph.draw_faithful _

figure_links fano fano_spec

/-! ### Paths and boards -/

/-- The Dyck word `UUDUUDDDUD` (`true` for up). -/
def dyckWord : List Bool := [true, true, false, true, true, false, false, false, true, false]

/-- A Dyck path of semilength 5. -/
@[figure]
def dyck : Diagram :=
  { (LatticePath.ofDyck dyckWord).figure with title := "The Dyck path UUDUUDDDUD" }

/-- The figure draws the ten steps of the path of `UUDUUDDDUD`, each from point `k` to point
`k + 1` (written out), on its grid and with nothing else; the word is a Dyck word; the title
spells the word (`U` for an up step, `D` for a down step).
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem dyck_spec :
    dyck = ({ (LatticePath.ofDyck dyckWord).figure with
      title := "The Dyck path UUDUUDDDUD" } : Diagram) ∧
    dyckWord = ([true, true, false, true, true, false, false, false, true, false] : List Bool) ∧
    ((LatticePath.ofDyck dyckWord).Faithful dyck ∧ LatticePath.isDyck dyckWord = true ∧
    dyck.title = "The Dyck path " ++ String.ofList (dyckWord.map fun b => if b then 'U' else 'D') ∧
    dyck.steps.map (fun (_, _, q) => q) = [(1, 1), (2, 2), (3, 1), (4, 2), (5, 3), (6, 2), (7, 1),
      (8, 0), (9, 1), (10, 0)]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨(LatticePath.ofDyck dyckWord).builder_faithful (by decide), by decide, by decide +kernel,
    by decide +kernel⟩

figure_links dyck dyck_spec

/-- The Ferrers board of `(4, 3, 1)`. -/
def board : Polyomino := Polyomino.ferrers [4, 3, 1]

/-- A Ferrers board. -/
@[figure]
def ferrers : Diagram := { board.draw with title := "The Ferrers board of (4, 3, 1)", width := 200 }

/-- The figure draws exactly the eight cells of the board, written out, and nothing else; its
title names the partition.
The statement begins with the figure written out, with the definitions it is built from, so that it
determines the whole figure (`PILean.Trust.figurePinProblem?`). -/
theorem ferrers_spec :
    ferrers = ({ board.draw with
      title := "The Ferrers board of (4, 3, 1)", width := 200 } : Diagram) ∧
    board = (Polyomino.ferrers [4, 3, 1] : Polyomino) ∧
    (board.Faithful ferrers ∧ ferrers.title = "The Ferrers board of (4, 3, 1)" ∧
    ferrers.cells = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (0, 2)]) := by
  refine ⟨rfl, rfl, ?_⟩
  exact ⟨board.draw_faithful, rfl, by decide +kernel⟩

figure_links ferrers ferrers_spec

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

/-- A diagram with one mark changed by `f` at position `k`. -/
def changeMark (d : Diagram) (k : Nat) (f : Mark → Mark) : Diagram :=
  { d with marks := d.marks.modify k f }

/-- The diagram without its mark at `k`. -/
def dropMark (d : Diagram) (k : Nat) : Diagram := { d with marks := d.marks.eraseIdx k }

/-- The diagram with a mark added at the end. -/
def addMark (d : Diagram) (m : Mark) : Diagram := { d with marks := d.marks ++ [m] }

/-- The diagram with its first two marks swapped. -/
def swapFirst (d : Diagram) : Diagram :=
  match d.marks with
  | a :: b :: rest => { d with marks := b :: a :: rest }
  | _ => d

/-- The position of the first mark of a part. -/
def posOf (d : Diagram) (p : Part) : Nat := (d.marks.findIdx? (·.part == p)).getD 0

/-- Each kind's predicate holds of its figure and refuses planted faults. -/
def faultChecks : Array (String × Bool) :=
  let pg := petersenGraph
  let pl := petersenLayout
  let e0 := posOf petersen (.edge 0 7)
  let v3 := posOf petersen (.vertex 3)
  let bl := booleanLattice
  let c0 := posOf young (.cell 0 0)
  let t0 := posOf tableau (.entry 0 0)
  let w0 := posOf permWiring (.strand 0)
  let m0 := posOf permMatrix (.cell 0 3)
  let x0 := posOf venn (.member 0 0)
  let s0 := posOf dyck (.step 0)
  #[("graph: the Petersen figure is faithful", decide (pg.Faithful pl petersen)),
    ("graph: a dropped edge is refused", !decide (pg.Faithful pl (dropMark petersen e0))),
    ("graph: an added edge is refused", !decide (pg.Faithful pl
      (addMark petersen { part := .edge 0 1, shape := .segment (pl.pos 0) (pl.pos 1) }))),
    ("graph: an edge drawn to the wrong point is refused", !decide (pg.Faithful pl
      (changeMark petersen e0 fun m => { m with shape := .segment (pl.pos 0) (pl.pos 1) }))),
    ("graph: a moved vertex is refused", !decide (pg.Faithful pl
      (changeMark petersen v3 fun m => { m with shape := .dot (5, 5) }))),
    ("graph: a renamed vertex is refused", !decide (pg.Faithful pl
      (changeMark petersen (posOf petersen (.vertex 3) + 10) fun m =>
        { m with shape := .text "xx" (pl.pos 3) .auto }))),
    ("graph: an edge relabelled as another is refused", !decide (pg.Faithful pl
      (changeMark petersen e0 fun m => { m with part := .edge 7 0 }))),
    ("graph: an edge drawn in an accent colour is refused", !decide (pg.Faithful pl
      (changeMark petersen e0 fun m => { m with ink := .accent 0 }))),
    ("graph: a vertex's name drawn in an accent colour is refused", !decide (pg.Faithful pl
      (changeMark petersen (posOf petersen (.vertex 3) + 10) fun m =>
        { m with ink := .accent 2 }))),
    ("hasse: the cube is faithful", decide (bl.Faithful bl.layout cube)),
    ("hasse: a non-cover drawn as an edge is refused", !decide (bl.Faithful bl.layout
      (addMark cube
        { part := .edge 0 7, shape := .segment (bl.layout.pos 0) (bl.layout.pos 7) }))),
    ("hasse: a dropped cover is refused",
      !decide (bl.Faithful bl.layout (dropMark cube (posOf cube (.edge 3 7))))),
    ("hasse: a cover drawn downwards is refused", !decide (bl.Faithful bl.layout
      (changeMark cube (posOf cube (.edge 0 1)) fun m => { m with part := .edge 1 0 }))),
    ("hasse: an element moved is refused", !decide (bl.Faithful bl.layout
      (changeMark cube (posOf cube (.vertex 7)) fun m => { m with shape := .dot (0, 0) }))),
    ("hasse: an element dropped is refused",
      !decide (bl.Faithful bl.layout (dropMark cube (posOf cube (.vertex 5))))),
    ("young: the diagram is faithful", decide (shape5331.Faithful young)),
    ("young: a dropped cell is refused", !decide (shape5331.Faithful (dropMark young c0))),
    ("young: an extra cell is refused", !decide (shape5331.Faithful (addMark young
      { part := .cell 3 1, shape := .rect (cellBox .english 3 1).1 (cellBox .english 3 1).2 }))),
    ("young: a cell in French position is refused", !decide (shape5331.Faithful
      (changeMark young c0 fun m =>
        { m with shape := .rect (cellBox .french 0 0).1 (cellBox .french 0 0).2 }))),
    ("young: a cell renamed is refused", !decide (shape5331.Faithful
      (changeMark young c0 fun m => { m with part := .cell 0 5 }))),
    ("young: two cells swapped is refused", !decide (shape5331.Faithful (swapFirst young))),
    ("tableau: faithful", decide (ssyt.Faithful tableau)),
    ("tableau: a changed entry is refused", !decide (ssyt.Faithful
      (changeMark tableau t0 fun m =>
        { m with shape := .text "2" (cellCentre .french 0 0) .center }))),
    ("tableau: an entry in another cell's place is refused", !decide (ssyt.Faithful
      (changeMark tableau t0 fun m =>
        { m with shape := .text "1" (cellCentre .french 1 0) .center }))),
    ("tableau: a dropped entry is refused", !decide (ssyt.Faithful (dropMark tableau t0))),
    ("tableau: an English cell in a French tableau is refused", !decide (ssyt.Faithful
      (changeMark tableau 0 fun m =>
        { m with shape := .rect (cellBox .english 0 0).1 (cellBox .english 0 0).2 }))),
    ("tableau: a filling that is not semistandard is refused by IsSemistandard",
      !decide (Tableau.IsSemistandard { entries := [[2, 1], [3]] }) &&
        !decide (Tableau.IsSemistandard { entries := [[1, 2], [1]] }) &&
        !decide (Tableau.IsSemistandard { entries := [[1], [2, 3]] })),
    ("permutation: the wiring diagram is faithful", decide (perm.FaithfulWiring permWiring)),
    ("permutation: a strand ending elsewhere is refused", !decide (perm.FaithfulWiring
      (changeMark permWiring w0 fun m => { m with shape := .segment (0, 1) (0, 0) }))),
    ("permutation: a dropped strand is refused",
      !decide (perm.FaithfulWiring (dropMark permWiring w0))),
    ("permutation: a dot of the matrix moved is refused", !decide (perm.FaithfulMatrix
      (changeMark permMatrix m0 fun m => { m with part := .cell 0 2 }))),
    ("permutation: a two-line entry changed is refused", !decide (perm.FaithfulTwoLine
      (changeMark permTwoLine 6 fun m => { m with shape := .text "9" (1, 0) .center }))),
    ("permutation: an arrow of the cycle diagram reversed is refused", !decide
      (perm.FaithfulCycles (changeMark permCycles (posOf permCycles (.edge 0 3)) fun m =>
        { m with part := .edge 3 0 }))),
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
    ("tree: faithful", decide (rooted.Faithful rooted.layout tree)),
    ("tree: a parent link to another parent is refused", !decide (rooted.Faithful rooted.layout
      (changeMark tree (posOf tree (.edge 3 7)) fun m => { m with part := .edge 2 7 }))),
    ("tree: a cycle in the parent links is refused by IsForest",
      !decide (Forest.IsForest ⟨3, fun c => some ((c + 1) % 3), #[]⟩)),
    ("venn: faithful", decide (multiples.FaithfulVenn venn)),
    ("venn: a member in another region is refused", !decide (multiples.FaithfulVenn
      (changeMark venn x0 fun m => { m with part := .member 0 1 }))),
    ("venn: a member moved is refused", !decide (multiples.FaithfulVenn
      (changeMark venn x0 fun m => { m with shape := .text "1" (0, 0) .center }))),
    ("venn: a circle moved is refused", !decide (multiples.FaithfulVenn
      (changeMark venn 0 fun m => { m with shape := .circle (0, 0) vennRadius }))),
    ("venn: a set with an overfull region does not fit",
      !(SetSystem.mk 5 [[0, 1, 2, 3]] #[] #[]).fits),
    ("path: faithful", decide ((LatticePath.ofDyck dyckWord).Faithful dyck)),
    ("path: a step drawn down instead of up is refused", !decide
      ((LatticePath.ofDyck dyckWord).Faithful
        (changeMark dyck s0 fun m => { m with shape := .segment (0, 0) (1, -1) }))),
    ("path: a dropped step is refused",
      !decide ((LatticePath.ofDyck dyckWord).Faithful (dropMark dyck s0))),
    ("path: a word that dips below the axis is not a Dyck word",
      !LatticePath.isDyck [true, false, false, true] && !LatticePath.isDyck [true, true]),
    ("graph: an edge drawn under a guide's part is refused", !decide (pg.Faithful pl
      (addMark petersen { part := .guide, shape := .segment (pl.pos 0) (pl.pos 1) }))),
    ("graph: an edge drawn under a note's part is refused", !decide (pg.Faithful pl
      (addMark petersen { part := .note 0, shape := .polyline [pl.pos 0, pl.pos 1] }))),
    ("graph: a vertex's name removed is refused", !decide (pg.Faithful pl
      (dropMark petersen (posOf petersen (.vertex 2) + 10)))),
    ("graph: a vertex's name written twice is refused", !decide (pg.Faithful pl
      (addMark petersen { part := .vertex 0, shape := .text "01" (pl.pos 0) .auto }))),
    ("young: a rectangle under a guide's part is refused", !decide (shape5331.Faithful
      (addMark young { part := .guide, shape := .rect (1, -3) (2, -2) }))),
    ("tableau: a text under a guide's part is refused", !decide (ssyt.Faithful
      (addMark tableau { part := .guide, shape := .text "8" (cellCentre .french 2 1) .center }))),
    ("permutation: two one-line values swapped in place are refused",
      let d := perm.oneLine
      !decide (perm.FaithfulOneLine (changeMark (changeMark d 0 fun m =>
        { m with shape := .text (perm.text (perm.apply 0)) (1, 0) .center }) 1 fun m =>
          { m with shape := .text (perm.text (perm.apply 1)) (0, 0) .center }))),
    ("permutation: a text added to the one-line notation is refused", !decide
      (perm.FaithfulOneLine (addMark perm.oneLine
        { part := .guide, shape := .text "6" (5, 0) .center }))),
    ("permutation: the rows of the two-line notation exchanged are refused", !decide
      (perm.FaithfulTwoLine { permTwoLine with marks := permTwoLine.marks.map fun m =>
        match m.shape with
        | .text s p side => { m with shape := .text s (p.1, 1 - p.2) side }
        | _ => m })),
    ("permutation: a dot under a guide's part in the matrix is refused", !decide
      (perm.FaithfulMatrix (addMark permMatrix { part := .guide, shape := .dot (3 / 2, -3 / 2) }))),
    ("permutation: a crossing line under a guide's part in the wiring is refused", !decide
      (perm.FaithfulWiring (addMark permWiring
        { part := .guide, shape := .segment (0, 2) (4, 0) }))),
    ("permutation: the wiring's labels removed are refused", !decide (perm.FaithfulWiring
      { permWiring with marks := permWiring.marks.filter fun m => !(m.shape matches .text ..) })),
    ("venn: a member's name changed is refused", !decide (multiples.FaithfulVenn
      (changeMark venn x0 fun m => match m.shape with
        | .text _ p side => { m with shape := .text "x" p side }
        | _ => m))),
    ("venn: an extra text under a note's part is refused", !decide (multiples.FaithfulVenn
      (addMark venn { part := .note 7, shape := .text "13" (0, 0) .center }))),
    ("venn: the sets' names replaced by false claims at other places are refused",
      !decide (multiples.FaithfulVenn { venn with marks := venn.marks.map fun m => match m.part with
        | .note s => { m with shape := .text s!"primes {s}" (5, 5) .center, ink := .ink }
        | _ => m })),
    ("venn: a member drawn in an accent is refused", !decide (multiples.FaithfulVenn
      (changeMark venn x0 fun m => { m with ink := .accent 0 }))),
    ("young: an entry written in a cell of a Young diagram is refused", !decide (shape5331.Faithful
      (addMark young { part := .entry 0 0, shape := .text "7" (cellCentre .english 0 0) .center }))),
    ("young: a cell tinted with another accent is refused", !decide (shape5331.Faithful
      (changeMark young c0 fun m => { m with ink := .tint 1 }))),
    ("tableau: a cell drawn tinted is refused", !decide (ssyt.Faithful
      (changeMark tableau 0 fun m => { m with ink := .tint 0 }))),
    ("permutation: a value of the one-line notation in an accent is refused", !decide
      (perm.FaithfulOneLine (changeMark perm.oneLine 0 fun m => { m with ink := .accent 1 }))),
    ("permutation: the two-line bar moved is refused", !decide (perm.FaithfulTwoLine
      (changeMark permTwoLine 10 fun m => { m with shape := .segment (0, 0) (1, 0) }))),
    ("permutation: a strand in another accent is refused", !decide (perm.FaithfulWiring
      (changeMark permWiring w0 fun m => { m with ink := .accent 2 }))),
    ("permutation: a grid square of the matrix moved is refused", !decide (perm.FaithfulMatrix
      (changeMark permMatrix 0 fun m => { m with shape := .rect (7, 7) (8, 8) }))),
    ("path: a grid line drawn in the ink is refused", !decide
      ((LatticePath.ofDyck dyckWord).Faithful (changeMark dyck 0 fun m => { m with ink := .ink }))),
    ("board: a cell tinted with another accent is refused", !decide (board.Faithful
      (changeMark ferrers 0 fun m => { m with ink := .tint 0 }))),
    ("venn: an extra circle under a guide's part is refused", !decide (multiples.FaithfulVenn
      (addMark venn { part := .guide, shape := .circle (0, 0) vennRadius }))),
    ("path: an extra segment under a guide's part is refused", !decide
      ((LatticePath.ofDyck dyckWord).Faithful
        (addMark dyck { part := .guide, shape := .segment (0, 0) (1, 1) }))),
    ("board: a rectangle under a guide's part is refused", !decide (board.Faithful
      (addMark ferrers { part := .guide, shape := .rect (3, 1) (4, 2) }))),
    ("board: faithful", decide (board.Faithful ferrers)),
    ("board: a dropped cell is refused", !decide (board.Faithful (dropMark ferrers 0))),
    ("board: a moved cell is refused", !decide (board.Faithful
      (changeMark ferrers 0 fun m => { m with shape := .rect (1, 1) (2, 2) })))]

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
    #[(s!"loops, {name}: the diagram is faithful", decide (g.Faithful L d)),
      (s!"loops, {name}: a loop of a directed graph is one arrow into its vertex",
        marks g L (arrowAt L)),
      (s!"loops, {name}: without arrowheads or directions, a loop is a line",
        marks { g with arrowheads := false } L (lineAt L) &&
          marks { g with directed := false } L (lineAt L)),
      (s!"loops, {name}: each edge has one arrowhead, at the edge of the halo of its dot",
        g.edgePairs.all fun e =>
          let it := Mark.toItemIn d.headGap d.marks (g.edgeMark L e)
          let q := env.frame.toScreen (Exact.PlanePoint.toPoint (L.pos e.2))
          match (Plane.drawItem env it).toList.flatMap headTips with
          | [tip] => ((tip - q).norm - (ps.markerRadius + ps.markerRing)).abs < 0.25
          | _ => false),
      (s!"loops, {name}: the names are beside the loops", namesBesideLoops g L d),
      (s!"loops, {name}: no layout problem ({d.toPlane.checkMessages})",
        d.toPlane.checkMessages.isEmpty && d.dark.toPlane.checkMessages.isEmpty)]
  let g := twoWayRing
  let L := g.layout
  let d := g.draw L
  let k := posOf d (.edge 0 0)
  let refused := fun (s : Shape → Shape) =>
    !decide (g.Faithful L (changeMark d k fun m => { m with shape := s m.shape }))
  each ++ #[("loops: a loop without its arrowhead is refused", refused fun s => match s with
      | .curvedArrow ps => .polyline ps
      | s => s),
    ("loops: a loop in the other direction is refused", refused fun s => match s with
      | .curvedArrow ps => .curvedArrow ps.reverse
      | s => s),
    ("loops: a loop at another vertex is refused", refused fun _ =>
      (g.edgeMark L (1, 1)).shape),
    ("loops: on a circle, a loop is outside the circle", loopGraphs.all fun (name, g, L) =>
      name == "grid" || g.n < 3 || (List.range g.n).all fun i =>
        !g.hasLoop i || match (g.edgeMark L (i, i)).shape with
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

/-- Every check of this module. -/
def checks : Array (String × Bool) :=
  faultChecks ++ layoutChecks ++ loopChecks ++ boundChecks ++ planeChecks

end PILeanTest.Diagrams
