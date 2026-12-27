/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Graph

/-!
# Permutations

A `FinPerm` is a permutation of `0, …, n - 1` in one-line notation, that is, the list
`[σ 0, σ 1, …, σ (n - 1)]`. `IsPerm` tells if the list is a permutation. There are five drawings:

* `oneLine`: the values `σ 0, …, σ (n - 1)` in a row, written from `base` (1 by default).
* `twoLine`: the arguments above and the values below.
* `matrix`: the permutation matrix. It has a dot in row `i` and column `σ i` of an `n × n` grid,
  with row 0 at the top.
* `cycles`: the functional graph `i → σ i` on a circle. The vertices are in the order of the
  cycles, each cycle from its least element, so that a cycle goes round the circle. A fixed point
  is a loop.
* `wiring`: strand `i` is a segment from `(i, 2)` at the top to `(σ i, 0)` at the bottom. Two
  strands between the two lines cross when their order changes. Thus a pair of strands crosses for
  each inversion, that is, for each pair `i < j` with `σ i > σ j`.

## Main definitions

* `FinPerm`, `FinPerm.IsPerm`, `FinPerm.apply`, `FinPerm.inversions`, `FinPerm.cycleOrder`
* `FinPerm.oneLine`, `twoLine`, `matrix`, `cycles`, `wiring`
* `Diagram.strands`, `crossingPairs`: the strands that a diagram draws and the strands that cross
-/

namespace PILean.Diagram

/-- The strands a diagram draws: `(i, p, q)` for each mark of the part `strand i` that is the
segment from `p` to `q`, in order. -/
def Diagram.strands (d : Diagram) : List (Nat × QPoint × QPoint) :=
  d.marks.filterMap fun m => match m.part, m.shape with
    | .strand i, .segment p q => some (i, p, q)
    | _, _ => none

/-- The pairs of strands that cross, read from their ends. Take strands `(a, p, q)` and
`(b, p', q')` that go from a top line to a bottom line. They cross exactly when two conditions are
true. The top end of `a` is to the left of the top end of `b`. The bottom end of `a` is to the right
of the bottom end of `b`.
Each crossing pair `(a, b)` is listed one time, in the order of the strands. In it, `a` is the
strand whose top end is on the left. -/
def crossingPairs (ss : List (Nat × QPoint × QPoint)) : List (Nat × Nat) :=
  ss.flatMap fun (a, p, q) => ss.filterMap fun (b, p', q') =>
    if p.1 < p'.1 ∧ q'.1 < q.1 then some (a, b) else none

/-- A permutation of `0, …, n - 1` in one-line notation, its values written from `base`. -/
structure FinPerm where
  /-- The values `σ 0, σ 1, …`. -/
  values : List Nat
  /-- The number the first argument is written as (1 for the usual notation). -/
  base : Nat := 1

namespace FinPerm

/-- The size `n`. -/
def n (σ : FinPerm) : Nat := σ.values.length

/-- The value at `i` (0 outside). -/
def apply (σ : FinPerm) (i : Nat) : Nat := σ.values.getD i 0

/-- The property that the values are a permutation of `0, …, n - 1`: each value occurs exactly one
time. -/
def IsPerm (σ : FinPerm) : Prop :=
  (List.range σ.n).all (fun k => σ.values.count k == 1) = true

instance (σ : FinPerm) : Decidable σ.IsPerm := inferInstanceAs (Decidable (_ = _))

/-- The most values the figures draw. -/
def maxSize : Nat := 128

/-- The inversions: the pairs `i < j` with `σ i > σ j`, in the order of `i` and then `j`. -/
def inversions (σ : FinPerm) : List (Nat × Nat) :=
  (List.range σ.n).flatMap fun i => (List.range σ.n).filterMap fun j =>
    if i < j ∧ σ.apply j < σ.apply i then some (i, j) else none

/-- The text of a number from the base. -/
def text (σ : FinPerm) (k : Nat) : String := toString (k + σ.base)

/-- The marks of the one-line notation: value `σ i` written at `(i, 0)`, as entry `(0, i)`. -/
def oneLineMarks (σ : FinPerm) : List Mark :=
  (List.range σ.n).map fun i =>
    { part := .entry 0 i, shape := .text (σ.text (σ.apply i)) ((i : Rat), 0) .center }

/-- The one-line notation (`oneLineMarks`). -/
def oneLine (σ : FinPerm) : Diagram where
  marks := σ.oneLineMarks
  width := 32 * σ.n.toFloat + 24

/-- The entries of the two-line notation as marks: argument `i` at `(i, 1)` (entry `(0, i)`), then
its value `σ i` below it at `(i, 0)` (entry `(1, i)`). -/
def twoLineEntryMarks (σ : FinPerm) : List Mark :=
  (List.range σ.n).map (fun i =>
      { part := .entry 0 i, shape := .text (σ.text i) ((i : Rat), 1) .center }) ++
    (List.range σ.n).map (fun i =>
      { part := .entry 1 i, shape := .text (σ.text (σ.apply i)) ((i : Rat), 0) .center })

/-- The bar between the rows of the two-line notation (a guide). -/
def twoLineBar (σ : FinPerm) : List Mark :=
  [{ part := .guide, shape := .segment (-1 / 2, 1 / 2) ((σ.n : Rat) - 1 / 2, 1 / 2),
     ink := .faint }]

/-- The two-line notation: the entries (`twoLineEntryMarks`) and the bar between the rows. -/
def twoLine (σ : FinPerm) : Diagram where
  marks := σ.twoLineEntryMarks ++ σ.twoLineBar
  width := 32 * σ.n.toFloat + 24

/-- The center of cell `(i, j)` of the matrix, with row 0 at the top. -/
def matrixCentre (i j : Nat) : QPoint := ((j : Rat) + 1 / 2, -((i : Rat) + 1 / 2))

/-- The grid of the permutation matrix: the `n × n` unit squares, row by row (guides). -/
def matrixGrid (σ : FinPerm) : List Mark :=
  (List.range σ.n).flatMap fun (i : Nat) => (List.range σ.n).map fun (j : Nat) =>
    ({ part := .guide, shape := .rect ((j : Rat), -((i : Rat) + 1)) ((j : Rat) + 1, -(i : Rat)),
       ink := .faint } : Mark)

/-- The dots of the permutation matrix: one at the center of cell `(i, σ i)` for each `i` (part
`cell i (σ i)`), in the ink. -/
def matrixDots (σ : FinPerm) : List Mark :=
  (List.range σ.n).map fun i =>
    { part := .cell i (σ.apply i), shape := .dot (matrixCentre i (σ.apply i)) }

/-- The permutation matrix: the grid (`matrixGrid`), then the dots (`matrixDots`). -/
def matrix (σ : FinPerm) : Diagram where
  marks := σ.matrixGrid ++ σ.matrixDots
  width := 28 * σ.n.toFloat + 24

/-- The order of the vertices round the circle. Each cycle comes in turn, from its least element
and then its images. The cycles are in the order of their least elements. Each cycle takes at
most `n` steps, so the work has a bound for all lists. -/
def cycleOrder (σ : FinPerm) : List Nat := Id.run do
  let mut seen : Array Bool := Array.replicate σ.n false
  let mut out : Array Nat := #[]
  for s in [0:σ.n] do
    if !seen.getD s true then
      let mut k := s
      for _ in [0:σ.n] do
        if seen.getD k true then break
        seen := seen.set! k true
        out := out.push k
        k := σ.apply k
  return out.toList

/-- The functional graph `i → σ i`, directed. -/
def toFinGraph (σ : FinPerm) : FinGraph where
  n := σ.n
  adj i j := σ.apply i == j.val
  directed := true
  names := ((List.range σ.n).map σ.text).toArray

/-- The cycle layout: the `k`-th vertex of `cycleOrder` at the `k`-th place of the circle. Loops
point out of the circle. Two fixed points are side by side. -/
def cycleLayout (σ : FinPerm) : Layout :=
  if σ.n = 2 && σ.apply 0 = 0 then Layout.pair else
  let order := σ.cycleOrder
  let circle := Layout.circular σ.n
  { Layout.given (((List.range σ.n).map fun i => circle.pos (order.idxOf i)).toArray) with
    loopDir := fun i => circle.loopDir (order.idxOf i) }

/-- The cycle diagram: the functional graph at the cycle layout. -/
def cycles (σ : FinPerm) : Diagram := σ.toFinGraph.draw σ.cycleLayout

/-- The strand of `i`: from `(i, 2)` to `(σ i, 0)`. -/
def strand (σ : FinPerm) (i : Nat) : Nat × QPoint × QPoint :=
  (i, ((i : Rat), 2), ((σ.apply i : Rat), 0))

/-- The top and bottom lines of the wiring diagram (guides). -/
def wiringLines (σ : FinPerm) : List Mark :=
  [{ part := .guide, shape := .segment (-1 / 2, 2) ((σ.n : Rat) - 1 / 2, 2), ink := .faint },
    { part := .guide, shape := .segment (-1 / 2, 0) ((σ.n : Rat) - 1 / 2, 0), ink := .faint }]

/-- The strands of the wiring diagram: strand `i` as the segment `strand i`, in accent `i % 3`. -/
def strandMarks (σ : FinPerm) : List Mark :=
  (List.range σ.n).map fun i =>
    let (_, p, q) := σ.strand i
    { part := .strand i, shape := .segment p q, ink := .accent (i % 3) }

/-- The labels of the wiring diagram: the positions above the top line (entries `(0, i)`), then
below the bottom one (entries `(1, i)`). -/
def wiringLabels (σ : FinPerm) : List Mark :=
  (List.range σ.n).map (fun i =>
      { part := .entry 0 i, shape := .text (σ.text i) ((i : Rat), 2) .above }) ++
    (List.range σ.n).map (fun i =>
      { part := .entry 1 i, shape := .text (σ.text i) ((i : Rat), 0) .below })

/-- The wiring diagram: the top and bottom lines (`wiringLines`), then the strands
(`strandMarks`), then the positions above and below (`wiringLabels`). -/
def wiring (σ : FinPerm) : Diagram where
  marks := σ.wiringLines ++ σ.strandMarks ++ σ.wiringLabels
  width := 40 * σ.n.toFloat + 24

/-- True if the permutation is in the cap of the figures (`maxSize`). -/
def small (σ : FinPerm) : Bool := σ.values.length ≤ maxSize

/-- The figure of one of the drawings `draw` (`oneLine`, `twoLine`, `matrix`, `cycles`,
`wiring`). For more than `maxSize` values, it is a note, because the matrix and the crossings
take `n²` steps. -/
def figure (σ : FinPerm) (draw : FinPerm → Diagram) : Diagram :=
  Diagram.capped σ.small s!"{σ.n} values: too many to draw" fun _ => draw σ

end FinPerm

end PILean.Diagram
