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
sign 1 (`Letter.crossing_sign`); the crossing of `(σ i)⁻¹` has the sign -1.

Words are not reduced: `σ 1 * (σ 1)⁻¹` has two crossings. Two words can be the same braid, and
nothing here decides it. The permutation and the writhe are the same for the two sides of each
relation of the braid group (`BraidWord.place_braid`, `place_comm`, `place_mul_inv`).

## Main definitions

* `Letter`, `BraidWord`, `braid`, `σ`: braid words with their product, inverse and powers.
* `BraidWord.place`, `BraidWord.perm`, `BraidWord.cycles`, `BraidWord.writhe`.
* `BraidWord.diagram`: the braid as strands that go down the page.
* `BraidWord.closure`, `BraidWord.ring`: the closure, with arcs on the right or round a center.
* `torusWord`, `torusKnot`: the torus knot or link of type `(p, q)`, as a braid and as the view of a
  curve on a torus from above.
* `BraidWord.draw`: the braid as an element of a picture.

## Main results

* `Letter.crossing_sign`: the drawn crossing of a letter has the sign of its exponent.
* `BraidWord.place_mul`, `place_mul_inv`, `place_comm`, `place_braid`: the places at the bottom.
* `BraidWord.writhe_mul`, `BraidWord.writhe_inv`: the writhe.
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

/-- The strand that goes to the right at the letter number `k` of a braid, at the crossing: it is
under for a generator. There it goes `s` units to the right for one unit down. -/
def toRight (a : Letter n) (k : Nat) (s : Rat) : Stop :=
  ⟨((a.i : Rat) + 1 / 2, -(k : Rat) - 1 / 2), if a.positive then .under else .over, some (s, -1)⟩

/-- The strand that goes to the left at the letter number `k` of a braid, at the crossing: it is
over for a generator. There it goes `s` units to the left for one unit down. -/
def toLeft (a : Letter n) (k : Nat) (s : Rat) : Stop :=
  ⟨((a.i : Rat) + 1 / 2, -(k : Rat) - 1 / 2), if a.positive then .over else .under, some (-s, -1)⟩

/-- The crossing that two stops at one point make. -/
def crossingOf (p q : Stop) : Crossing :=
  if p.level = .over then ⟨p.at_, 0, p.dir.getD (0, 0), 1, q.dir.getD (0, 0)⟩
  else ⟨p.at_, 1, q.dir.getD (0, 0), 0, p.dir.getD (0, 0)⟩

/-- The two strands of a letter are at one point, one over and one under, and the sign of their
crossing is the exponent of the letter, for all slopes of the strands. -/
theorem crossing_sign (a : Letter n) (k : Nat) {s t : Rat} (hs : 0 < s) (ht : 0 < t) :
    (a.toRight k s).at_ = (a.toLeft k t).at_ ∧
      (a.toLeft k t).level = (a.toRight k s).level.swap ∧
      (crossingOf (a.toRight k s) (a.toLeft k t)).sign = a.exponent := by
  have right : (Crossing.mk (a.toRight k s).at_ 0 (s, -1) 1 (-t, -1)).sign = -1 := by
    simp only [Crossing.sign, Vec.vcross]
    grind
  have left : (Crossing.mk (a.toRight k s).at_ 1 (-t, -1) 0 (s, -1)).sign = 1 := by
    simp only [Crossing.sign, Vec.vcross]
    grind
  obtain ⟨i, b, h⟩ := a
  cases b
  · exact ⟨rfl, rfl, right⟩
  · exact ⟨rfl, rfl, left⟩

/-- The way that a strand in the place `k` at the top goes at the letter: `1` to the right, `-1` to
the left, `0` straight on. -/
def move (a : Letter n) (k : Nat) : Int :=
  if k = a.i then 1 else if k = a.i + 1 then -1 else 0

/-- The inverse letter puts each strand back. -/
theorem place_inv (a : Letter n) (k : Nat) : a.inv.place (a.place k) = k := by
  simp only [place, inv]
  grind

/-- A strand stays among the `n` places. -/
theorem place_lt (a : Letter n) {k : Nat} (h : k < n) : a.place k < n := by
  have := a.lt
  simp only [place]
  grind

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

/-- The word of a product is the word of the first factor, then the word of the second. -/
theorem letters_mul (u v : BraidWord n) : (u * v).letters = u.letters ++ v.letters := rfl

/-- The word of an inverse has the inverse letters in the opposite order. -/
theorem letters_inv (w : BraidWord n) : w⁻¹.letters = (w.letters.map Letter.inv).reverse := rfl

/-! ### The permutation and the writhe -/

/-- The place at the bottom of the strand in the place `k` at the top, both from 0. -/
def place (w : BraidWord n) (k : Nat) : Nat := w.letters.foldl (fun k a => a.place k) k

/-- The places at the bottom of the strands, in the order of the top. -/
def perm (w : BraidWord n) : List Nat := (List.range n).map w.place

/-- The writhe of the braid with all strands directed down: the sum of the exponents. -/
def writhe (w : BraidWord n) : Int := (w.letters.map Letter.exponent).sum

/-- The strands of a product go through the first word, then through the second one. -/
theorem place_mul (u v : BraidWord n) (k : Nat) : (u * v).place k = v.place (u.place k) := by
  simp [place, letters_mul]

/-- A word followed by its inverse puts each strand back. -/
theorem place_mul_inv (w : BraidWord n) (k : Nat) : (w * w⁻¹).place k = k := by
  have h : ∀ (as : List (Letter n)) (k : Nat),
      ((as.map Letter.inv).reverse).foldl (fun k a => a.place k)
        (as.foldl (fun k a => a.place k) k) = k := by
    intro as
    induction as with
    | nil => intro k; rfl
    | cons a as ih =>
      intro k
      simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih, a.place_inv]
  rw [place_mul]
  exact h w.letters k

/-- Generators that are not neighbors commute on the places. -/
theorem place_comm (i j : Nat) (hi : 1 ≤ i ∧ i < n) (hj : 1 ≤ j ∧ j < n) (h : i + 2 ≤ j)
    (k : Nat) : (σ i hi * σ j hj).place k = (σ j hj * σ i hi).place k := by
  rw [place_mul, place_mul]
  simp only [place, σ, List.foldl_cons, List.foldl_nil, Letter.place]
  grind

/-- The two sides of the braid relation do the same to the places. -/
theorem place_braid (i : Nat) (hi : 1 ≤ i ∧ i < n) (hj : 1 ≤ i + 1 ∧ i + 1 < n) (k : Nat) :
    (σ i hi * σ (i + 1) hj * σ i hi).place k =
      (σ (i + 1) hj * σ i hi * σ (i + 1) hj).place k := by
  rw [place_mul, place_mul, place_mul, place_mul]
  simp only [place, σ, List.foldl_cons, List.foldl_nil, Letter.place]
  grind

/-- A strand stays among the `n` places. -/
theorem place_lt (w : BraidWord n) {k : Nat} (h : k < n) : w.place k < n := by
  unfold place
  induction w.letters generalizing k with
  | nil => exact h
  | cons a as ih => exact ih (a.place_lt h)

/-- The writhe of a product is the sum of the writhes. -/
theorem writhe_mul (u v : BraidWord n) : (u * v).writhe = u.writhe + v.writhe := by
  simp [writhe, letters_mul, List.sum_append]

/-- The writhe of the inverse is the opposite of the writhe. -/
theorem writhe_inv (w : BraidWord n) : w⁻¹.writhe = -w.writhe := by
  simp only [writhe, letters_inv, List.map_reverse, List.sum_reverse, List.map_map]
  induction w.letters with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Function.comp, Letter.exponent, Letter.inv]
    rcases a with ⟨i, b, h⟩
    cases b <;> simp <;> omega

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

/-- The diagram has a crossing for each letter, in the order of the strands, with the exponents as
signs. The kernel decides it for a given word. -/
def HasCrossings (w : BraidWord n) (d : LinkDiagram) : Prop :=
  d.problems = [] ∧ d.crossingNumber = w.letters.length ∧ d.writhe = w.writhe

instance (w : BraidWord n) (d : LinkDiagram) : Decidable (w.HasCrossings d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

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

/-- The torus link of type `(p, q)`, with `p` strands round the center and `(p - 1) q` crossings,
all positive: the view of the standard torus from above. It is a knot when `p` and `q` have no
common divisor, and else it has as many components as their greatest common divisor. `torusKnot 2 3`
is a trefoil. The diagram is in a disk of the radius `(8 / 5) max(1, p / 2) + max(1, q / 5)`. For
`p ≤ 1` or `q ≤ 2` the closure of `torusWord p q` is drawn. -/
def torusKnot (p q : Nat) : LinkDiagram :=
  if p ≤ 1 ∨ q ≤ 2 then (torusWord p q).ring
  else
    let d := Nat.gcd p q
    ⟨(List.range d).map fun i => .loop <|
      (List.range (2 * p * (q / d))).map fun k => torusStop p q i (2 * i + k)⟩

end PILean.Topology
