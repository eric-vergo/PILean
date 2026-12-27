/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Link

/-!
# Braids, their closures, and torus knots

A `BraidWord n` is a word in the generators `σ₁, …, σₙ₋₁` of the braid group on `n` strands and
their inverses. It is written as a product, `(σ 1 * (σ 2)⁻¹) ^ 2`, or as the list of its letters,
`braid 3 [1, -2, 1, -2]`. A letter that is not a generator of the group does not elaborate.

The strands go down the page. In `σ i` the strands in the places `i` and `i + 1` change places, and
the strand that goes to the left is over. With both strands directed down, this crossing has the
sign 1; the crossing of `(σ i)⁻¹` has the sign -1.

Words are not reduced: `σ 1 * (σ 1)⁻¹` has two crossings. Two words can be the same braid, and
nothing here decides it.

## Main definitions

* `Letter`, `BraidWord`, `braid`, `σ`: braid words with their product, inverse and powers.
* `BraidWord.place`, `BraidWord.perm`, `BraidWord.cycles`, `BraidWord.writhe`.
* `BraidWord.diagram`: the braid as strands that go down the page.
* `BraidWord.closure`, `BraidWord.ring`: the closure, with arcs on the right or round a center.
* `torusWord`, `torusKnot`: the torus knot or link of type `(p, q)`, as a braid and as the view of a
  curve on a torus from above.
* `BraidWord.HasCrossings`: a diagram has a crossing for each letter, at its place and with its
  sign.
* `BraidWord.draw`: the braid as an element of a picture.
-/

namespace PILean.Topology

open PILean.Picture

/-- A generator of the braid group on `n` strands, or its inverse. -/
structure Letter (n : Nat) where
  /-- The place of the left one of the two strands, from 0: `σ (i + 1)` has the place `i`. -/
  i : Nat
  /-- True for the generator, false for its inverse. -/
  positive : Bool
  /-- There is a strand to the right. -/
  lt : i + 1 < n
  deriving DecidableEq, Repr

namespace Letter

variable {n : Nat}

/-- The inverse of a letter. -/
def inv (a : Letter n) : Letter n := { a with positive := !a.positive }

/-- The exponent of a letter: `1` or `-1`. -/
def exponent (a : Letter n) : Int := if a.positive then 1 else -1

/-- The place at the bottom of the letter of the strand in the place `k` at its top. -/
def place (a : Letter n) (k : Nat) : Nat :=
  if k = a.i then a.i + 1 else if k = a.i + 1 then a.i else k

/-- The place on the page of the crossing of the letter number `k` of a braid, from 0 at the top. -/
def point (a : Letter n) (k : Nat) : QPoint := ((a.i : Rat) + 1 / 2, -(k : Rat) - 1 / 2)

/-- The strand that goes to the right at the letter number `k` of a braid, at the crossing: it is
under for a generator. There it goes `s` units to the right for one unit down. -/
def toRight (a : Letter n) (k : Nat) (s : Rat) : Stop :=
  ⟨((a.i : Rat) + 1 / 2, -(k : Rat) - 1 / 2), if a.positive then .under else .over, some (s, -1)⟩

/-- The strand that goes to the left at the letter number `k` of a braid, at the crossing: it is
over for a generator. There it goes `s` units to the left for one unit down. -/
def toLeft (a : Letter n) (k : Nat) (s : Rat) : Stop :=
  ⟨((a.i : Rat) + 1 / 2, -(k : Rat) - 1 / 2), if a.positive then .over else .under, some (-s, -1)⟩

/-- The way that a strand in the place `k` at the top goes at the letter: `1` to the right, `-1` to
the left, `0` straight on. -/
def move (a : Letter n) (k : Nat) : Int :=
  if k = a.i then 1 else if k = a.i + 1 then -1 else 0

end Letter

/-- A word in the generators of the braid group on `n` strands and their inverses. The first letter
is at the top. -/
structure BraidWord (n : Nat) where
  /-- The letters, from the top. -/
  letters : List (Letter n)
  deriving DecidableEq, Repr

/-- The braid word with the letters `w`: `i` for `σ i` and `-i` for its inverse, `1 ≤ i < n`. -/
def braid (n : Nat) (w : List Int) (h : ∀ i ∈ w, 1 ≤ i.natAbs ∧ i.natAbs < n := by decide) :
    BraidWord n :=
  ⟨w.attach.map fun ⟨i, hi⟩ => ⟨i.natAbs - 1, 0 < i, by have := h i hi; omega⟩⟩

/-- The generator `σ i` of the braid group on `n` strands, for `1 ≤ i < n`: the strands in the
places `i` and `i + 1` cross, the one that goes to the left over the other one. -/
def σ {n : Nat} (i : Nat) (h : 1 ≤ i ∧ i < n := by decide) : BraidWord n :=
  ⟨[⟨i - 1, true, by omega⟩]⟩

namespace BraidWord

variable {n : Nat}

/-- The word `w` repeated `k` times. -/
def pow (w : BraidWord n) (k : Nat) : BraidWord n := ⟨(List.replicate k w.letters).flatten⟩

instance : One (BraidWord n) := ⟨⟨[]⟩⟩
instance : Mul (BraidWord n) := ⟨fun u v => ⟨u.letters ++ v.letters⟩⟩
instance : Inv (BraidWord n) := ⟨fun w => ⟨(w.letters.map Letter.inv).reverse⟩⟩
instance : Pow (BraidWord n) Nat := ⟨pow⟩
instance : Inhabited (BraidWord n) := ⟨1⟩

/-! ### The permutation and the writhe -/

/-- The place at the bottom of the strand in the place `k` at the top, both from 0. -/
def place (w : BraidWord n) (k : Nat) : Nat := w.letters.foldl (fun k a => a.place k) k

/-- The places at the bottom of the strands, in the order of the top. -/
def perm (w : BraidWord n) : List Nat := (List.range n).map w.place

/-- The writhe of the braid with all strands directed down: the sum of the exponents. -/
def writhe (w : BraidWord n) : Int := (w.letters.map Letter.exponent).sum

/-- The cycle of the permutation that starts in the place `k`, with at most `fuel` places. -/
def cycleFrom (w : BraidWord n) (start : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, k =>
    k :: if w.place k = start then [] else cycleFrom w start fuel (w.place k)

/-- The cycles of the permutation, each from its least place: the strands of the braid that each
component of the closure goes through, in order. -/
def cycles (w : BraidWord n) : List (List Nat) :=
  ((List.range n).map fun k => w.cycleFrom k n k).filter fun c =>
    c.all (c.headD 0 ≤ ·)

/-! ### Diagrams -/

/-- The stops of the strand that is in the place `pos` above the letter number `k`, through the
letters `as` below it. `last` is the way that it went at the letter before (`Letter.move`), if any.
Where it goes on in the same way there is no stop between two letters, so a strand that goes past
many others is a straight line. -/
def stopsFrom : List (Letter n) → (k pos : Nat) → (last : Option Int) → List Stop
  | [], k, pos, _ => [thru pos (-(k : Rat)) (some (0, -1))]
  | a :: as, k, pos, last =>
    let way := a.move pos
    let next := (as.head?.map (·.move (a.place pos))).getD 0
    let slope : Rat := if last = some way then (if next = way then 1 else 5 / 4)
      else if next = way then 5 / 4 else 3 / 2
    let rest := stopsFrom as (k + 1) (a.place pos) (some way)
    let rest := if way = 1 then a.toRight k slope :: rest
      else if way = -1 then a.toLeft k slope :: rest else rest
    if last = some way then rest else thru pos (-(k : Rat)) (some (0, -1)) :: rest

/-- The length of the braid on the page: a letter has the length 1, and the braid without a letter
has the length 1 too. -/
def length (w : BraidWord n) : Nat := max w.letters.length 1

/-- The stops of the strand in the place `pos` at the top. -/
def strandStops (w : BraidWord n) (pos : Nat) : List Stop :=
  if w.letters.isEmpty then
    [thru pos 0 (some (0, -1)), thru pos (-1) (some (0, -1))]
  else stopsFrom w.letters 0 pos none

/-- The diagram of the braid: `n` open strands that go down the page, the strand `k` from
`(k, 0)`, one unit of height for each letter. -/
def diagram (w : BraidWord n) : LinkDiagram :=
  ⟨(List.range n).map fun k => .arc (w.strandStops k)⟩

/-- The way from the bottom of the place `pos` round the right side to its top: a half circle, a
line up and a half circle. The ways of the places are nested. -/
def returnStops (w : BraidWord n) (pos : Nat) : List Stop :=
  let c : Rat := (n : Rat) - 1 / 2
  let r : Rat := c - pos
  let low : Rat := -(w.length : Rat)
  [thru c (low - r) (some (1, 0)), thru (c + r) low (some (0, 1)), thru (c + r) 0 (some (0, 1)),
    thru c r (some (-1, 0))]

/-- The closure of the braid: each strand goes back from its bottom place to the same place at the
top, round the right side. The components are the cycles of the permutation. -/
def closure (w : BraidWord n) : LinkDiagram :=
  ⟨w.cycles.map fun c => .loop (c.flatMap fun k => w.strandStops k ++ w.returnStops (w.place k))⟩

/-- The point at the fraction `t` of the way round a center, clockwise from the top, at the distance
`r`. -/
def ringPoint (r t : Rat) : QPoint := Vec.vsmul r (circlePoint (1 / 4 - t))

/-- The stops round a center of the strand in the place `pos` before the letter number `k`, for `m`
letters round the center, the first one at the fraction `t` of the way, and the inner radius `r`.
An entry `none` of the list is a part without a crossing. `last` is the way that the strand went at
the letter before. -/
def ringFrom (r t : Rat) (m : Nat) :
    List (Option (Letter n)) → (k pos : Nat) → (last : Int) → List Stop
  | [], _, _, _ => []
  | a :: as, k, pos, last =>
    let along := fun (s : Rat) =>
      let p := ringPoint (r + pos) (t + ((k : Rat) + s) / m)
      (⟨p, .plain, some (p.2, -p.1)⟩ : Stop)
    let way := (a.map (·.move pos)).getD 0
    let place := (a.map (·.place pos)).getD pos
    let middle := match a with
      | some a =>
        let p := ringPoint (r + a.i + 1 / 2) (t + ((k : Rat) + 1 / 2) / m)
        if way = 0 then along (1 / 2)
        else ⟨p, if (way = 1) = a.positive then .under else .over, none⟩
      | none => along (1 / 2)
    let rest := middle :: ringFrom r t m as (k + 1) place way
    if way ≠ 0 ∧ last = way then rest else along 0 :: rest

/-- The closure round a center of the braid with the letters `as`, where `none` stands for a part
without a crossing: the strands go clockwise from the fraction `t` of the way round, the place 1 on
the inner circle, which has the radius `r`. -/
def ringOf (w : BraidWord n) (as : List (Option (Letter n))) (r t : Rat) : LinkDiagram :=
  let before := fun (pos : Nat) =>
    -- the way at the last letter of the strand that is in the place `pos` at the top
    match as.getLast? with
    | some (some a) => a.move (a.place pos)
    | _ => 0
  ⟨w.cycles.map fun c => .loop (c.flatMap fun k => ringFrom r t as.length as 0 k (before k))⟩

/-- The closure of the braid round a center: the strands go clockwise, the place 1 on the inner
circle. It is the same link as `closure`, by a motion of the plane; tests compare the two. The inner
circle has the radius `r`, which grows with the number of letters. -/
def ring (w : BraidWord n) (r : Rat := max 1 ((w.letters.length : Rat) / 6)) : LinkDiagram :=
  -- a short word goes on without a crossing, so that no curve is longer than a third of the way
  w.ringOf (w.letters.map some ++ List.replicate (3 - w.letters.length) none) r 0

/-- The point in `w.ring r` of the crossing of the letter `a`, letter number `k` of the word. -/
def ringAt (w : BraidWord n) (a : Letter n) (k : Nat)
    (r : Rat := max 1 ((w.letters.length : Rat) / 6)) : QPoint :=
  ringPoint (r + a.i + 1 / 2) (((k : Rat) + 1 / 2) / max w.letters.length 3)

/-- The diagram `d` has a crossing for each letter of the word and no other crossing: the one of the
letter `a`, the letter number `k` from the top, is at the point `at_ a k`, and its sign is the
exponent of `a`. The data of `d` has no problem. The kernel decides it for a given word. -/
def HasCrossingsAt (w : BraidWord n) (at_ : Letter n → Nat → QPoint) (d : LinkDiagram) : Prop :=
  d.problems = [] ∧ (d.crossings.map fun c => (c.at_, c.sign)).Perm
    (w.letters.zipIdx.map fun a => (at_ a.1 a.2, a.1.exponent))

instance (w : BraidWord n) (at_ : Letter n → Nat → QPoint) (d : LinkDiagram) :
    Decidable (w.HasCrossingsAt at_ d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The diagram has a crossing for each letter and no other crossing, at the height of the letter
between the two places that it exchanges (`Letter.point`), with the exponent of the letter as its
sign. -/
def HasCrossings (w : BraidWord n) (d : LinkDiagram) : Prop := w.HasCrossingsAt Letter.point d

instance (w : BraidWord n) (d : LinkDiagram) : Decidable (w.HasCrossings d) :=
  inferInstanceAs (Decidable (w.HasCrossingsAt _ d))

/-- The braid as an element of a picture, `n - 1` units wide and one unit high for each letter
(`LinkDiagram.draw`). -/
def draw {K : Type} [Scalar K] (w : BraidWord n) (gap : Rat := 7 / 2) (palette : List Ink := [])
    (arrows : Bool := false) : Elem K := w.diagram.draw gap palette arrows

end BraidWord

/-! ### Torus knots -/

/-- The word `(σ₁ σ₂ ⋯ σₚ₋₁) ^ q` on `p` strands, whose closure is the torus link of type
`(p, q)`. -/
def torusWord (p q : Nat) : BraidWord p :=
  BraidWord.pow ⟨(List.range (p - 1)).attach.map fun ⟨i, h⟩ =>
    ⟨i, true, by have := List.mem_range.1 h; omega⟩⟩ q

/-- The stop number `l` of the torus link of type `(p, q)`. The strand that starts as the number `i`
is at the angle `a = l / (2 p)` of the tube, in turns, where it is at the fraction `(p a - i) / q`
of the way round. Seen from above, the strand on the upper half of the tube is over, and two strands
cross where `l` is not divisible by `p`. -/
def torusStop (p q i l : Nat) : Stop :=
  -- the angle of the tube, and its mirror image below the middle of the tube
  let l' := l % (2 * p)
  let up : Bool := l' < p
  let tube := circlePoint (((if up then l' else 2 * p - l' : Nat) : Rat) / (2 * p))
  let width : Rat := (4 / 5) * max 1 ((p : Rat) / 2)
  let middle : Rat := width + max 1 ((q : Rat) / 5)
  let r := middle + width * tube.1
  let round := (((l : Rat) / 2 - i) / q)
  let u := circlePoint (1 / 4 - (round - round.floor))
  let out := width * (if up then -tube.2 else tube.2) * q / p
  ⟨Vec.vsmul r u, if l % p = 0 then .plain else if up then .over else .under,
    some (Vec.vadd (Vec.vsmul out u) (Vec.vsmul r (u.2, -u.1)))⟩

/-- The torus link of type `(p, q)`, with `p` strands round the center: the view of the standard
torus from above. It is made to have `(p - 1) q` crossings, all positive, and as many components as
the greatest common divisor of `p` and `q`, so that it is a knot when they have no common divisor.
The tests check these numbers for `p` from 1 to 5 and `q`
from 1 to 6. `torusKnot 2 3` is a trefoil. The diagram is in a disk of the radius
`(8 / 5) max(1, p / 2) + max(1, q / 5)`. For `p ≤ 1` or `q ≤ 2` the closure of `torusWord p q` is
drawn. -/
def torusKnot (p q : Nat) : LinkDiagram :=
  if p ≤ 1 ∨ q ≤ 2 then (torusWord p q).ring
  else
    let d := Nat.gcd p q
    ⟨(List.range d).map fun i => .loop <|
      (List.range (2 * p * (q / d))).map fun k => torusStop p q i (2 * i + k)⟩

end PILean.Topology
