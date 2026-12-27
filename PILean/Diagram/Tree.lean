/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Graph

/-!
# Rooted trees and forests

A `Forest` gives each vertex `0, …, n - 1` its parent (`none` for a root). It orders the children
of each vertex by number. It is drawn with the tidy layout of Reingold and Tilford:

* Each subtree is laid out by itself.
* The subtrees of the children of a vertex are put side by side. Each subtree is as far left as
  its left contour permits. Its distance from the right contour of the subtrees before it is at
  least 1.
* The vertex is centered above its first and last child.
* The trees of a forest are put side by side in the same way.

Depth `d` is drawn at height `-d`, with the roots at the top. All positions are exact rationals.

A binary tree (`BinTree`) gives each vertex an optional left and right child. A lone child is
drawn to its side, as if its missing sibling took a place.

The drawn edges are the parent links `(p, c)`, from parent to child, as a `FinGraph` (directed,
with no arrowheads).

A vertex that no root reaches is drawn in a row below the forest. This occurs when the parent
links of the data have a cycle. `Forest.IsForest` tells if this occurs.

## Main definitions

* `Forest`, `Forest.children`, `Forest.IsForest`, `Forest.toFinGraph`, `Forest.figure`
* `tidy`: the Reingold–Tilford layout
* `BinTree`, `BinTree.toForest`
* `BinTree.OneParent`, `BinTree.SidesHold`: no vertex is the child of two vertices, and each left
  child is left of its parent and each right child is right of it.

## References

* E. M. Reingold, J. S. Tilford, *Tidier drawings of trees*, IEEE Transactions on Software
  Engineering 7 (1981), 223–228.
-/

namespace PILean.Diagram

/-- A laid-out subtree. Each vertex has its abscissa relative to the root of the subtree and its
depth below that root. The subtree also has the leftmost and rightmost abscissae at each depth
(the contours). -/
structure SubLayout where
  /-- The vertices with their relative abscissae and depths. -/
  pos : List (Nat × Rat × Nat)
  /-- The left contour, from the root's depth down. -/
  left : List Rat
  /-- The right contour. -/
  right : List Rat

/-- A single vertex. -/
def SubLayout.leaf (v : Nat) : SubLayout := ⟨[(v, 0, 0)], [0], [0]⟩

/-- A place without a vertex (the missing child of a binary tree). -/
def SubLayout.gap : SubLayout := ⟨[], [0], [0]⟩

/-- The shift that puts the subtree `s` at a distance of at least 1 right of the contour `r` at
every depth both have. -/
def placeShift (r : List Rat) (s : SubLayout) : Rat :=
  (r.zip s.left).foldl (fun m (a, b) => max m (a - b + 1)) (r.headD 0 - s.left.headD 0 + 1)

/-- Two contours joined: `a` where it is defined, `b` below. -/
def joinContour (a b : List Rat) : List Rat := a ++ b.drop a.length

/-- The subtrees side by side, each as far left as `placeShift` permits. The result is their
offsets, and the left and the right contour of the whole. -/
def sideBySide (subs : List SubLayout) : List Rat × List Rat × List Rat :=
  match subs with
  | [] => ([], [], [])
  | s :: rest =>
    rest.foldl (fun (offs, l, r) t =>
      let o := placeShift r t
      (offs ++ [o], joinContour l (t.left.map (· + o)), joinContour (t.right.map (· + o)) r))
      ([0], s.left, s.right)

/-- The subtrees as the children of `v`. They are placed side by side, and `v` is centered above
the first and the last. -/
def underRoot (v : Nat) (subs : List SubLayout) : SubLayout :=
  if subs.isEmpty then .leaf v else
  let (offs, l, r) := sideBySide subs
  let mid := (offs.headD 0 + offs.getLastD 0) / 2
  ⟨(v, 0, 0) :: (offs.zip subs).flatMap (fun (o, s) => s.pos.map fun (w, x, d) => (w, x + o - mid,
      d + 1)), 0 :: l.map (· - mid), 0 :: r.map (· - mid)⟩

/-- The tidy layout of the subtree of `v`, at most `fuel` levels deep. `kids` gives the children
of each vertex, with `none` for the place of a missing child. -/
def tidySub (kids : Nat → List (Option Nat)) : Nat → Nat → SubLayout
  | 0, v => .leaf v
  | fuel + 1, v =>
    let ks := kids v
    if ks.isEmpty then .leaf v
    else underRoot v (ks.map fun | some c => tidySub kids fuel c | none => .gap)

/-- The tidy layout of a forest of `n` vertices with the roots `roots`. The trees are side by
side, and depth `d` is at height `-d`. Each vertex that no root reaches is in a row below. -/
def tidy (n : Nat) (kids : Nat → List (Option Nat)) (roots : List Nat) : Array QPoint := Id.run do
  let subs := roots.map (tidySub kids n)
  let (offs, _, _) := sideBySide subs
  let mut pos : Array (Option QPoint) := Array.replicate n none
  let mut deepest := 0
  for (o, s) in offs.zip subs do
    for (w, x, d) in s.pos do
      if w < n && (pos.getD w none).isNone then
        pos := pos.set! w (some (x + o, -(d : Rat)))
        deepest := max deepest d
  let mut k : Nat := 0
  let mut out : Array QPoint := #[]
  for i in [0:n] do
    match pos.getD i none with
    | some p => out := out.push p
    | none =>
      out := out.push ((k : Rat), -((deepest : Rat) + 2))
      k := k + 1
  return out

/-- A rooted forest on the vertices `0, …, n - 1`. It has the parent of each vertex and the
names of the vertices. The parent is `none` for a root, and a parent `≥ n` is read as none. -/
structure Forest where
  /-- The number of vertices. -/
  n : Nat
  /-- The parent of each vertex. -/
  parent : Nat → Option Nat
  /-- The vertices' names. -/
  names : Array String := #[]

namespace Forest

/-- The most vertices `figure` draws. -/
def maxVertices : Nat := 512

/-- The parent of `c`, when it is a vertex. -/
def parentOf (F : Forest) (c : Nat) : Option Nat := (F.parent c).filter (· < F.n)

/-- The children of `v`, in order. -/
def children (F : Forest) (v : Nat) : List Nat :=
  (List.range F.n).filter fun c => F.parentOf c == some v

/-- The roots, in order. -/
def roots (F : Forest) : List Nat := (List.range F.n).filter fun c => (F.parentOf c).isNone

/-- The property that every vertex reaches a root by at most `n` parent links: the parent links have
no cycle. -/
def IsForest (F : Forest) : Prop :=
  (List.range F.n).all (fun v =>
    ((List.range F.n).foldl (fun c _ => c.bind F.parentOf) (some v)).isNone) = true

instance (F : Forest) : Decidable F.IsForest := inferInstanceAs (Decidable (_ = _))

/-- The graph of the parent links: an edge `(p, c)` for each vertex `c` with parent `p`, directed,
drawn without arrowheads. -/
def toFinGraph (F : Forest) : FinGraph where
  n := F.n
  adj p c := F.parentOf c.val == some p.val
  directed := true
  arrowheads := false
  names := F.names

/-- The tidy layout of the forest. -/
def layout (F : Forest) : Layout :=
  Layout.given (tidy F.n (fun v => (F.children v).map some) F.roots)

/-- The diagram at a layout. -/
def draw (F : Forest) (L : Layout) : Diagram := F.toFinGraph.draw L

/-- The figure: the diagram at the tidy layout, or a note for more than `maxVertices`
vertices. -/
def figure (F : Forest) : Diagram :=
  if F.n ≤ maxVertices then { F.draw F.layout with width := min 560 (48 * F.n.toFloat + 24) }
  else { marks := [{ part := .note 0, shape := .text "too many vertices to draw" (0, 0) .center }] }

end Forest

/-- A binary tree on the vertices `0, …, n - 1`: each vertex's left and right child (a child
`≥ n` is read as none), and the vertices' names. -/
structure BinTree where
  /-- The number of vertices. -/
  n : Nat
  /-- The left child of each vertex. -/
  left : Nat → Option Nat
  /-- The right child of each vertex. -/
  right : Nat → Option Nat
  /-- The vertices' names. -/
  names : Array String := #[]

namespace BinTree

/-- The children's places of `v`: none without children, otherwise the left and the right place
(`none` for a missing child). -/
def places (B : BinTree) (v : Nat) : List (Option Nat) :=
  let l := (B.left v).filter (· < B.n)
  let r := (B.right v).filter (· < B.n)
  if l.isNone && r.isNone then [] else [l, r]

/-- The parent of `c`: the first vertex that has it as a child. -/
def parent (B : BinTree) (c : Nat) : Option Nat :=
  (List.range B.n).find? fun v => (B.places v).contains (some c)

/-- The forest of the binary tree: its parent links. -/
def toForest (B : BinTree) : Forest := ⟨B.n, B.parent, B.names⟩

/-- The layout: the tidy layout with the children's places, so a lone child stands to its
side. -/
def layout (B : BinTree) : Layout :=
  Layout.given (tidy B.n B.places B.toForest.roots)

/-- The figure: the forest's diagram at the binary layout, or
a note for more than `Forest.maxVertices` vertices. -/
def figure (B : BinTree) : Diagram :=
  if B.n ≤ Forest.maxVertices then
    { B.toForest.draw B.layout with width := min 560 (48 * B.n.toFloat + 24) }
  else { marks := [{ part := .note 0, shape := .text "too many vertices to draw" (0, 0) .center }] }

/-- The property that no vertex is the child of two different vertices. In other data the figure
draws one of the links only. -/
def OneParent (B : BinTree) : Prop :=
  ∀ p < B.n, ∀ q < B.n, ∀ c < B.n, some c ∈ B.places p → some c ∈ B.places q → p = q

instance (B : BinTree) : Decidable B.OneParent :=
  have (p q : Nat) : Decidable (∀ c < B.n, some c ∈ B.places p → some c ∈ B.places q → p = q) :=
    have (c : Nat) : Decidable (some c ∈ B.places p → some c ∈ B.places q → p = q) := inferInstance
    inferInstance
  inferInstanceAs (Decidable (∀ p < B.n, ∀ q < B.n, _))

/-- The property that the layout puts each left child to the left of its parent and each right child
to the right of it, both below it. -/
def SidesHold (B : BinTree) (L : Layout) : Prop :=
  ∀ p < B.n, ∀ c < B.n,
    (B.left p = some c → (L.pos c).1 < (L.pos p).1 ∧ (L.pos c).2 < (L.pos p).2) ∧
      (B.right p = some c → (L.pos p).1 < (L.pos c).1 ∧ (L.pos c).2 < (L.pos p).2)

instance (B : BinTree) (L : Layout) : Decidable (B.SidesHold L) :=
  inferInstanceAs (Decidable (∀ _ < _, _))

end BinTree

end PILean.Diagram
