/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Graph

/-!
# Hasse diagrams

A `FinPoset` is a relation `le` on `Fin n`, read as an order. Its Hasse diagram draws an edge
from `i` up to `j` exactly when `j` covers `i`. That is, `i < j` and no element is strictly
between them (`covers`). The layout of the elements is this:

* The elements are in layers by height, that is, the length of the longest chain of covers below
  them.
* The lowest layer is at the bottom.
* Each layer is ordered by the mean position of the elements that it covers. This is one sweep
  up from the bottom, with ties broken by number.
* Each layer is centered. When the line of a cover is too near an element of a layer that it passes
  (`FinPoset.clearance`), the layer of its upper element is moved sideways, as little as is
  necessary. The test uses exact numbers. An order whose lines all keep `clearance` has
  all its layers centered.

The diagram is a `FinGraph` (directed, with no arrowheads) of the covering relation at the
layered positions.

An element beside the end of a long flat line can be near this line. The checks of plane figures
report an element that is too near a line on the page. The place of a name beside its dot is the
choice of the label placement.

## Main definitions

* `FinPoset`, `FinPoset.lt`, `FinPoset.covers`, `FinPoset.coverPairs`, `FinPoset.IsPartialOrder`
* `FinPoset.heights`, `FinPoset.layout`, `FinPoset.toFinGraph`, `FinPoset.figure`
* `FinPoset.OffLine`, `FinPoset.clearance`, `FinPoset.layerMoves`: the distance of an element from a
  line, and the moves of the layers that keep it
-/

namespace PILean.Diagram

/-- A finite order on the elements `0, …, n - 1`, given by its relation `le` (whether it is a
partial order is `IsPartialOrder`), with the elements' names. -/
structure FinPoset where
  /-- The number of elements. -/
  n : Nat
  /-- The order relation. -/
  le : Fin n → Fin n → Bool
  /-- The elements' names. -/
  names : Array String := #[]
  /-- The marked elements (`marked[i]`, none when empty), drawn in accent 1. -/
  marked : Array Bool := #[]

namespace FinPoset

/-- The most elements `figure` draws: the covering relation takes `n³` steps to compute. -/
def maxElements : Nat := 128

/-- The strict relation: `le i j` and `i ≠ j`. -/
def lt (P : FinPoset) (i j : Fin P.n) : Bool := P.le i j && i != j

/-- True if `j` covers `i`: `i < j` and no `k` has `i < k < j`. -/
def covers (P : FinPoset) (i j : Fin P.n) : Bool :=
  P.lt i j && !(List.finRange P.n).any fun k => P.lt i k && P.lt k j

/-- The covering pairs `(i, j)`, in the order of `i` and then `j`. -/
def coverPairs (P : FinPoset) : List (Nat × Nat) :=
  Graph.relationPairs (List.finRange P.n) P.covers

/-- The property that the relation is a partial order: reflexive, antisymmetric and transitive. -/
structure IsPartialOrder (P : FinPoset) : Prop where
  /-- Every element is below itself. -/
  refl : ∀ i, P.le i i = true
  /-- Two elements below each other are equal. -/
  antisymm : ∀ i j, P.le i j = true → P.le j i = true → i = j
  /-- Below is transitive. -/
  trans : ∀ i j k, P.le i j = true → P.le j k = true → P.le i k = true

/-- The heights after the cover `c`: the upper element is above the lower one. -/
def raise (h : Array Nat) (c : Nat × Nat) : Array Nat :=
  let above := h.getD c.1 0 + 1
  if h.getD c.2 0 < above then h.set! c.2 above else h

/-- The heights. Element `j` is at `0` when it covers no element. If not, it is one more than
the highest element that it covers. The heights are computed by `n` rounds of relaxation over
the covering pairs. This is enough for a partial order, whose chains have at most `n` elements. -/
def heights (P : FinPoset) : Array Nat :=
  let pairs := P.coverPairs
  (List.range P.n).foldl (fun h _ => pairs.foldl raise h) (Array.replicate P.n 0)

/-- The elements of height `l`, by number. -/
def ofHeight (P : FinPoset) (h : Array Nat) (l : Nat) : List Nat :=
  (List.range P.n).filter fun i => h.getD i 0 == l

/-- The horizontal position of place `k` in a centered layer of `s` elements. -/
def centered (s k : Nat) : Rat := (k : Rat) - ((s : Rat) - 1) / 2

/-- The list with `a` before the first entry that is not less than it. Pairs are ordered by the
first entry, and then by the second. A layout is sorted by insertion, because the kernel can compute
with it, and a layer is short. -/
def insertByKey (a : Rat × Nat) : List (Rat × Nat) → List (Rat × Nat)
  | [] => [a]
  | b :: l => if a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2 then a :: b :: l else b :: insertByKey a l

/-- The elements in the order of the mean horizontal position of the elements that they cover, where
`x` has the positions of those. Ties, and elements that cover nothing, are ordered by number. -/
def sortLayer (pairs : List (Nat × Nat)) (x : Array Rat) (layer : List Nat) : List Nat :=
  let key := fun (j : Nat) =>
    let below := pairs.filterMap fun (i, j') => if j' == j then some (x.getD i 0) else none
    if below.isEmpty then (0 : Rat) else below.foldl (· + ·) 0 / below.length
  ((layer.map fun j => (key j, j)).foldr insertByKey []).map (·.2)

/-- The layers up to the height before `l`, with the horizontal positions of their elements, and
then the layer of height `l`. -/
def addLayer (P : FinPoset) (h : Array Nat) (pairs : List (Nat × Nat))
    (s : Array (List Nat) × Array Rat) (l : Nat) : Array (List Nat) × Array Rat :=
  let layer := sortLayer pairs s.2 (P.ofHeight h l)
  (s.1.push layer,
    layer.zipIdx.foldl (fun x (j, k) => x.set! j (centered layer.length k)) s.2)

/-- The layers: the elements of each height, from height 0 up. Each layer is ordered by the mean
horizontal position of the elements that it covers in the layers below (`sortLayer`), where place
`k` of a layer of `s` elements is at `centered s k`. -/
def layers (P : FinPoset) : Array (List Nat) :=
  let h := P.heights
  let pairs := P.coverPairs
  ((List.range (h.foldl max 0 + 1)).foldl (P.addLayer h pairs)
    (#[], Array.replicate P.n 0)).1

/-- True if the distance of the point `r` from the line through `p` and `q` is `d` or more (for
`0 ≤ d`). It is computed from squares, without a root. -/
def OffLine (d : Rat) (p q r : QPoint) : Prop :=
  let u := q.1 - p.1
  let v := q.2 - p.2
  let c := u * (r.2 - p.2) - v * (r.1 - p.1)
  d * d * (u * u + v * v) ≤ c * c

instance (d : Rat) (p q r : QPoint) : Decidable (OffLine d p q r) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The distance that a line keeps from the elements in the layers that it passes, when the widest
layer has `w` elements: the sixtieth part of `w`, which is about 6 pixels on the page, a little more
than the radius of a dot with its halo. It is at most `1/4`. -/
def clearance (w : Nat) : Rat := min (1 / 4) ((max w 1 : Nat) / 60)

/-- The triples `(i, j, k)` where `j` is at the height `b` and covers `i`, and the element `k` is in
a layer between them. The line from `i` to `j` passes the layer of `k`. -/
def passes (n : Nat) (y : Nat → Nat) (pairs : List (Nat × Nat)) (b : Nat) :
    List (Nat × Nat × Nat) :=
  pairs.flatMap fun (i, j) =>
    if y j = b ∧ y i + 1 < b then
      (List.range n).filterMap fun k => if y i < y k ∧ y k < b then some (i, j, k) else none
    else []

/-- The moves of a layer that are tried, the shortest first: `0`, `1/(2 m)`, `-1/(2 m)`, `2/(2 m)`,
`-2/(2 m)`, …, up to `(w + 2) / 2`. -/
def moves (w m : Nat) : List Rat :=
  (List.range (m * (2 * w + 4) + 1)).map fun k =>
    if k % 2 = 0 then -((k / 2 : Nat) : Rat) / (2 * m) else (((k + 1) / 2 : Nat) : Rat) / (2 * m)

/-- The parts of the `clearance` that are tried, one after the other: the whole, and then smaller
parts for an order with so many lines that none of the `moves` is good for a larger one. The checks
of plane figures report an element that is so near a line that a reader cannot see on which side it
is (`Plane.ProblemKind.undecidedIncidence`). -/
def clearanceParts : List Nat := [1, 2, 4, 8, 64]

/-- A move of the layer at the height `b` that takes the lines into this layer away from all the
elements of the layers below, whose positions are at most `r` from the middle. -/
def farMove (b : Nat) (r : Rat) : Rat := b * (4 * r + 1) + 2 * r

/-- True if no line into the layer at the height `b` is nearer than `d` to an element that it
passes, when this layer is moved by `s` and the layers below are at their positions `x`. The element
`j` of the layer is at `base j` before the move. -/
def goodMove (y : Nat → Nat) (passed : List (Nat × Nat × Nat)) (base x : Nat → Rat) (d s : Rat) :
    Bool :=
  passed.all fun (i, j, k) =>
    OffLine d (x i, (y i : Rat)) (base j + s, (y j : Rat)) (x k, (y k : Rat))

/-- The move of the layer at the height `b`: the first of `moves` that is good (`goodMove`) for the
first of `clearanceParts` for which there is one, or else `farMove`. -/
def moveOf (n : Nat) (y : Nat → Nat) (pairs : List (Nat × Nat)) (w : Nat) (base x : Nat → Rat)
    (b : Nat) : Rat :=
  let passed := passes n y pairs b
  (clearanceParts.findSome? fun m =>
      (moves w m).find? (goodMove y passed base x (clearance w / m))).getD
    (farMove b (((List.range n).map fun i => max (base i).abs (x i).abs).foldl max 0))

/-- The moves of the layers, from the height 0 up (`moveOf`). Each is `0` when no line of the
diagram is too near an element that it passes. -/
def layerMoves (n : Nat) (y : Nat → Nat) (pairs : List (Nat × Nat)) (w : Nat) (base : Nat → Rat)
    (count : Nat) : Array Rat :=
  (List.range count).foldl (fun s b =>
    s.push (moveOf n y pairs w base (fun i => base i + s.getD (y i) 0) b)) #[]

/-- The exact position of each element. Its place `k` in its layer of size `s` gives
`x = k - (s - 1) / 2`, to which the move of the layer is added (`layerMoves`), and `y` is its
height. Both are taken times `gap`. -/
def layerPositions (P : FinPoset) (gap : Rat := 1) : Array QPoint :=
  let h := P.heights
  let layers := P.layers
  let y := fun (i : Nat) => h.getD i 0
  let base := ((List.range P.n).map fun i =>
    let layer := layers.getD (y i) []
    centered layer.length (layer.idxOf i)).toArray
  let w := layers.foldl (fun w layer => max w layer.length) 0
  let moved := layerMoves P.n y P.coverPairs w (fun i => base.getD i 0) layers.size
  ((List.range P.n).map fun i =>
    (gap * (base.getD i 0 + moved.getD (y i) 0), gap * (y i : Rat))).toArray

/-- The layout of the Hasse diagram: `layerPositions`, loops (which a partial order's covers never
are) of radius `1/8`. -/
def layout (P : FinPoset) : Layout := Layout.given P.layerPositions

/-- The graph of the covering relation: directed, drawn without arrowheads. -/
def toFinGraph (P : FinPoset) : FinGraph where
  n := P.n
  adj := P.covers
  directed := true
  arrowheads := false
  names := P.names
  marked := P.marked

/-- The diagram at the layout `L`. -/
def draw (P : FinPoset) (L : Layout) : Diagram := P.toFinGraph.draw L

/-- The Hasse diagram of the order, or a note for more than `maxElements` elements. -/
def figure (P : FinPoset) : Diagram :=
  if P.n ≤ maxElements then P.draw P.layout
  else
    let note := s!"{P.n} elements: too many to draw"
    { marks := [{ part := .note 0, shape := .text note (0, 0) .center }] }

end FinPoset

end PILean.Diagram
