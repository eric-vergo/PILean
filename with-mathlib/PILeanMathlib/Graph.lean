/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.InformationTheory.Hamming
import PILean.Diagram.Lattice
import PILeanMathlib.Combinatorics
import PILeanMathlib.Enumeration

/-!
# Simple graphs with their own vertices

`FinGraph.ofGraph G` is the picture data of any `G : SimpleGraph V` of Mathlib whose vertices are
numbered (`FinEnum`) and named (`PicName`):

```
/-- The complete graph on five vertices. -/
abbrev complete : SimpleGraph (Fin 5) := ⊤

/-- Its picture. -/
def completeFigure : Diagram := (FinGraph.ofGraph complete).figure
```

The graphs that Mathlib has a name for are drawn in the same way: `⊤`, `cycleGraph n`,
`pathGraph n`, `turanGraph n r`, `starGraph v`, `completeBipartiteGraph V W`, `circulantGraph s`,
`mulCayley s`, `hasse α`, the product `G □ H`, the complement `Gᶜ` and so on. This module adds the
graph of a cube, `hypercube n`.

The vertices are on a circle in the picture `figure`. In a graph that is not made for a circle, such
as a product or a cube, a name can then lie on a line. To choose the places, give a function on the
vertices to `Layout.place`:

```
(FinGraph.ofGraph G).draw (.place fun v : V => …)
```

The adjacency must be decidable (`DecidableRel G.Adj`). A graph of your own that is an `abbrev` of a
graph of Mathlib has this from Mathlib. For `hasse α` the order must be decidable
(`DecidableLE α`).

A set of vertices is drawn in color with `ofGraph G (marked := s)`, and `ofGraph G (name := f)`
writes other names.

## Main definitions

* `FinGraph.ofGraph G`: the picture data of a simple graph.
* `Layout.place p`: vertex `v` at the point `p v`.
* `SimpleGraph.hypercube n`: the words of `n` binary digits, two of them adjacent when they differ
  in one digit.
-/

namespace SimpleGraph

/-- The graph of the cube of dimension `n`: the words of `n` binary digits, two of them adjacent
when they differ in exactly one digit. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Fin 2) where
  Adj a b := hammingDist a b = 1
  symm := ⟨fun a b h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun a h => by simp at h⟩

instance (n : ℕ) : DecidableRel (hypercube n).Adj := fun a b =>
  inferInstanceAs (Decidable (hammingDist a b = 1))

instance {V W : Type*} : DecidableRel (completeBipartiteGraph V W).Adj := fun v w =>
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

instance {V W : Type*} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G □ H).Adj := fun _ _ =>
  decidable_of_iff _ boxProd_adj.symm

instance (priority := low) {α : Type*} [Preorder α] [Fintype α] [DecidableLE α] :
    DecidableRel (hasse α).Adj :=
  letI : DecidableLT α := decidableLTOfDecidableLE
  inferInstance

end SimpleGraph

namespace PILean.Diagram

variable {V : Type*} [FinEnum V]

/-- The layout with vertex `v` at the point `p v`. -/
def Layout.place (p : V → QPoint) : Layout := .given (Array.ofFn fun i => p (nth V i))

namespace FinGraph

variable [PicName V] (G : SimpleGraph V) [DecidableRel G.Adj] (marked : V → Prop)
  [DecidablePred marked] (name : V → String)

/-- The picture data of a simple graph: vertex `i` is `nth V i`, with its name (`picName`, or the
function `name`), and the vertices with the property `marked` have a dot in color. Each vertex is
computed once. -/
def ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] (marked : V → Prop := fun _ => False)
    [DecidablePred marked] (name : V → String := picName) : FinGraph :=
  let v := Vector.ofFn (nth V)
  { n := FinEnum.card V
    adj := fun i j => decide (G.Adj v[i] v[j])
    names := Array.ofFn fun i : Fin (FinEnum.card V) => name v[i]
    marked := enumMarks V marked }

end FinGraph

end PILean.Diagram
