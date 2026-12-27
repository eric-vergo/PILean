/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Tree.Basic
import PILean.Diagram.Tree
import PILeanMathlib.Enumeration

/-!
# Trees

Mathlib has trees of two kinds, and both are drawn by one call.

* `BinTree.ofBinaryTree t` draws `t : BinaryTree α`: each node by its value, with the left child to
  the left and the right child to the right.
* `Forest.ofTree G r` draws a graph `G : SimpleGraph V` that is a tree (`SimpleGraph.IsTree`), hung
  from the vertex `r`.

```
/-- A search tree. -/
def search : BinaryTree ℕ := .node 5 (.node 3 .nil (.node 4 .nil .nil)) (.node 8 .nil .nil)

/-- Its picture. -/
def searchFigure : Diagram := (BinTree.ofBinaryTree search).figure
```

## Main definitions

* `BinTree.ofBinaryTree`, `Forest.ofTree`: the picture data.
-/

namespace PILean.Diagram

/-! ### Binary trees -/

namespace BinTree

variable {α : Type*}

/-- The nodes of a tree in the order node, left part, right part: each with its value and the
numbers of its children, when the first node has the number `k`. -/
def records : BinaryTree α → ℕ → List (α × Option ℕ × Option ℕ)
  | .nil, _ => []
  | .node a l r, k =>
    (a, if l.numNodes = 0 then none else some (k + 1),
      if r.numNodes = 0 then none else some (k + 1 + l.numNodes)) ::
      (records l (k + 1) ++ records r (k + 1 + l.numNodes))

/-- The picture data of a binary tree: its nodes, each with its name (`picName` of its value) and
its left and right child. -/
def ofBinaryTree [PicName α] (t : BinaryTree α) (name : α → String := picName) : BinTree :=
  let rs := (records t 0).toArray
  ⟨rs.size, fun v => rs[v]?.bind (·.2.1), fun v => rs[v]?.bind (·.2.2), rs.map (name ·.1)⟩

variable [PicName α] (t : BinaryTree α) (name : α → String)

end BinTree

/-! ### Graphs that are trees -/

namespace Forest

variable {V : Type*} [FinEnum V] [PicName V]

/-- The vertices at a distance of at most `k` from `r`, by their numbers. The result is a table, so
that each round is computed once. -/
def ball (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ℕ → Vector Bool (FinEnum.card V)
  | 0 => .ofFn fun v => decide (nth V v = r)
  | k + 1 =>
    let b := ball G r k
    .ofFn fun v => b[v] ||
      (List.finRange (FinEnum.card V)).any fun u => b[u] && decide (G.Adj (nth V u) (nth V v))

/-- The number of steps from `r` to vertex `v`. -/
def depth (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Vector ℕ (FinEnum.card V) :=
  let balls : Vector (Vector Bool (FinEnum.card V)) (FinEnum.card V) := .ofFn fun k => ball G r k
  .ofFn fun v => (List.finRange (FinEnum.card V)).findIdx fun k => balls[k][v]

/-- The picture data of a graph that is a tree, hung from the vertex `r`: the parent of a vertex is
its neighbor that is one step nearer to `r`. -/
def ofTree (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (name : V → String := picName) :
    Forest :=
  let d := depth G r
  let v := Vector.ofFn (nth V)
  let parents := Vector.ofFn fun i => (List.finRange (FinEnum.card V)).find? fun u =>
    d[u] + 1 = d[i] && decide (G.Adj v[u] v[i])
  { n := FinEnum.card V
    parent := fun i => if h : i < FinEnum.card V then parents[i].map Fin.val else none
    names := Array.ofFn fun i : Fin (FinEnum.card V) => name v[i] }

variable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (name : V → String)

variable {G}

variable (G)

end Forest

end PILean.Diagram
