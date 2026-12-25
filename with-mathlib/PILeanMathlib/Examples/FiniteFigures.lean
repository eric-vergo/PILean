/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.GroupTheory.Perm.Sign
import PILean.Trust.Attr
import PILeanMathlib.Graph
import PILeanMathlib.Quiver
import PILeanMathlib.Trees

/-!
# Graphs, a quiver and trees of Mathlib: the figures

Each figure has the object of Mathlib first and its picture after it. The objects are graphs
(`SimpleGraph`), a quiver (`Quiver`) and trees (`BinaryTree`, `SimpleGraph.IsTree`).
`PILeanMathlib.Examples.Finite` proves that each picture draws its object.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Diagram SimpleGraph

/-! ### Graphs -/

/-- The graph of the cube of dimension 4. -/
abbrev tesseract : SimpleGraph (Fin 4 → Fin 2) := hypercube 4

/-- The directions of the four axes of the page: each is 45 degrees from the next one. -/
def axes : Fin 4 → QPoint :=
  ![(1, 0), (71 / 100, 71 / 100), (0, 1), (-71 / 100, 71 / 100)]

/-- The point with the coordinates `c` along the vectors `v`. -/
def project (v : Fin 4 → QPoint) (c : Fin 4 → ℕ) : QPoint :=
  (∑ i, c i * (v i).1, ∑ i, c i * (v i).2)

/-- The four digits of a word. -/
def digits (w : Fin 4 → Fin 2) : String := String.join ((List.finRange 4).map (picName <| w ·))

/-- The tesseract, each vertex at the sum of the axes of its digits 1. -/
@[figure]
def tesseractFigure : Diagram :=
  { (FinGraph.ofGraph tesseract (name := digits)).draw
      (.place fun w : Fin 4 → Fin 2 => project axes (w ·)) with
    title := "The graph of the cube of dimension 4", width := 460 }

/-- The Cayley graph of the permutations of four numbers for the swaps of
neighbors. -/
abbrev swapGraph : SimpleGraph (Equiv.Perm (Fin 4)) :=
  mulCayley ↑({.swap 0 1, .swap 1 2, .swap 2 3} :
    Finset (Equiv.Perm (Fin 4)))

/-- The directions on the page of the four coordinates of the space of the
permutohedron. -/
def corners : Fin 4 → QPoint :=
  ![(71 / 100, 46 / 100), (-71 / 100, 46 / 100), (0, -74 / 100),
    (0, -18 / 100)]

/-- The Cayley graph with the permutation `σ` at the point `σ⁻¹` of the
space of dimension 4: the edges of the permutohedron. The even permutations
are in color. -/
@[figure]
def permutohedronFigure : Diagram :=
  { (FinGraph.ofGraph swapGraph
      (marked := fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).draw
      (.place fun σ : Equiv.Perm (Fin 4) =>
        project corners fun i => (σ⁻¹ i : ℕ)) with
    title := "The permutations of four numbers, joined by the swaps of \
      neighbors"
    width := 480 }

/-- The graph on the integers modulo 13 with an edge where the difference is a square. -/
abbrev paley : SimpleGraph (ZMod 13) :=
  circulantGraph ↑((Finset.univ.erase 0).image (· ^ 2) : Finset (ZMod 13))

/-- The Paley graph on a circle. -/
@[figure]
def paleyFigure : Diagram :=
  { (FinGraph.ofGraph paley).figure with title := "The Paley graph of 13", width := 400 }

/-- The Turán graph: nine vertices in three classes, with all edges between different classes. -/
abbrev turan : SimpleGraph (Fin 9) := turanGraph 9 3

/-- The Turán graph with its classes side by side on a circle. One class is in color. -/
@[figure]
def turanFigure : Diagram :=
  { (FinGraph.ofGraph turan (marked := fun v : Fin 9 => v.val % 3 = 0)).draw
      (.place fun v : Fin 9 => (Layout.circular 9).pos (3 * (v.val % 3) + v.val / 3)) with
    title := "The Turán graph on nine vertices without a complete graph on four", width := 380 }

/-- The graph of the prism over a pentagon: the product of a cycle and an edge. -/
abbrev prism : SimpleGraph (Fin 5 × Fin 2) := cycleGraph 5 □ pathGraph 2

/-- The prism as two pentagons, one inside the other. The inner one is in color. -/
@[figure]
def prismFigure : Diagram :=
  { (FinGraph.ofGraph prism (marked := (·.2 = 1)) (name := fun v => s!"{v.1}{v.2}")).draw
      (.place fun v : Fin 5 × Fin 2 =>
        let p := (Layout.circular 5).pos v.1
        if v.2 = 0 then p else (p.1 * (1 / 2), p.2 * (1 / 2))) with
    title := "The product of a cycle on five vertices and an edge", width := 340 }

/-! ### A quiver -/

/-- The vertices of the McKay quiver of the cyclic group of order 5 for the weights 1 and 2: the
characters of the group, which acts on the two coordinates `x` and `y` of the plane by a root of
unity and by its square. That the quiver below is the McKay quiver of this representation is not
proved. -/
abbrev McKay : Type := ZMod 5

/-- From each vertex there is one arrow `x` to the next one and one arrow `y` to the one after
it. -/
instance : Quiver McKay where
  Hom a b := {e : Bool // b = a + if e then 1 else 2}

instance (a b : McKay) : FinEnum (a ⟶ b) :=
  inferInstanceAs (FinEnum {e : Bool // b = a + if e then 1 else 2})

instance (a b : McKay) : PicName (a ⟶ b) := ⟨fun e => if e.1 then "x" else "y"⟩

/-- The quiver on a circle. -/
@[figure]
def mckayFigure : Diagram :=
  { (FinQuiver.ofQuiver McKay).figure with
    title := "The McKay quiver of the cyclic group of order 5 for the weights 1 and 2" }

/-! ### Trees -/

/-- A binary tree of numbers. -/
def numberTree : BinaryTree ℕ :=
  .node 8
    (.node 3 (.node 1 .nil .nil) (.node 6 (.node 4 .nil .nil) (.node 7 .nil .nil)))
    (.node 10 .nil (.node 14 (.node 13 .nil .nil) .nil))

/-- The tree, with the left child of a node to the left. -/
@[figure]
def binaryTreeFigure : Diagram :=
  { (BinTree.ofBinaryTree numberTree).figure with
    title := "A binary tree of numbers", width := 420 }

/-- One step of Collatz: half of an even number, and three times an odd number and one. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The numbers that come to 1 in at most eight steps. -/
def early : Finset ℕ := (Finset.Icc 1 256).filter fun n => 1 ∈ (List.range 9).map (collatz^[·] n)

/-- Two of them are adjacent when a step takes one to the other, but for the step from 1 to 4. -/
abbrev collatzGraph : SimpleGraph early := .fromRel fun a b => a.1 ≠ 1 ∧ collatz a = b

/-- The tree of the steps with its root 1. -/
def collatzTree : Forest := .ofTree collatzGraph ⟨1, by decide +kernel⟩

/-- The tree from the left to the right. -/
@[figure]
def collatzFigure : Diagram :=
  { collatzTree.draw { pos i := (-(collatzTree.layout.pos i).2, (collatzTree.layout.pos i).1) } with
    title := "The numbers that come to 1 in at most eight steps of Collatz", width := 560 }

/-- The diagrams by file stem. -/
def finiteDiagrams : Array (String × Diagram) :=
  #[("tesseract", tesseractFigure), ("permutohedron", permutohedronFigure),
    ("paley-13", paleyFigure), ("turan-9-3", turanFigure), ("prism-5", prismFigure),
    ("mckay-5", mckayFigure), ("binary-tree", binaryTreeFigure), ("collatz", collatzFigure)]

end PILeanMathlib.Examples
