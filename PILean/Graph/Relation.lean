/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Graph.Model

/-!
# The graph of a relation

`Graph.ofRelation nodes r label` is the graph of a relation `r` on a finite list of nodes. It has
one node per list entry, numbered by position and labeled by `label`. It has one edge `(i, j)` for
each pair of positions whose entries are related, in the order of `i`, then `j`. The edge list is
`relationPairs nodes r`.
-/

namespace PILean

namespace Graph

/-- True if the entries at positions `i` and `j` of `nodes` exist and are related by `r`. -/
def relHolds {α : Type} (nodes : List α) (r : α → α → Bool) (i j : Nat) : Bool :=
  match nodes[i]?, nodes[j]? with
  | some a, some b => r a b
  | _, _ => false

/-- The pairs of positions of related nodes, in the order of the first position, then the
second. -/
def relationPairs {α : Type} (nodes : List α) (r : α → α → Bool) : List (Nat × Nat) :=
  (List.range nodes.length).flatMap fun i =>
    ((List.range nodes.length).filter fun j => relHolds nodes r i j).map fun j => (i, j)

/-- The graph of the relation `r` on the list `nodes`. Node `i` is labeled `label nodes[i]`, and
there is one edge `i → j` for every pair of positions with `r nodes[i] nodes[j]`. -/
def ofRelation {α : Type} (nodes : List α) (r : α → α → Bool) (label : α → String)
    (directed : Bool := true) : Graph :=
  { nodes := (nodes.map fun a => ({ label := label a } : Graph.Node)).toArray,
    edges := ((relationPairs nodes r).map fun (i, j) =>
      ({ src := i, dst := j, directed } : Graph.Edge)).toArray,
    directed }

end Graph

end PILean
