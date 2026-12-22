/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Basic

/-!
# Cobordisms of circles

A `Cobordism m n` is a surface between `m` circles at the top and `n` circles at the bottom, made
from six pieces: the cylinder, the birth and the death of a circle, the merger of two circles, the
split of a circle, and the exchange of two circles. `f >>> g` puts `g` under `f`, and `f + g` puts
`g` on the right of `f`:

```
def torusWithTwoHoles : Cobordism 1 1 := split >>> merge
def frobenius : Cobordism 2 2 := (split + cylinder) >>> (cylinder + merge)
```

The numbers of circles are in the type, so two surfaces that do not fit together do not elaborate.

The rows of pieces, the Euler characteristic, the number of components and the genus are computed
from the expression. The drawing is made row by row from the pieces (`Cobordism.rows_fit`: the rows
fit together). The lines are the usual picture of the surface in space, not a projection that is
computed; the ends and the places where one tube goes behind another are exact points.

## Main definitions

* `CobordismPiece`, `Cobordism`, `cylinder`, `birth`, `death`, `merge`, `split`, `swap`,
  `cylinders`.
* `Cobordism.euler`, `Cobordism.components`, `Cobordism.genus?`, `Cobordism.rows`.
* `Cobordism.draw`: the surface as an element of a picture.

## Main results

* `Cobordism.rows_fit`: each row starts with the circles with which the row above ends.
* `Cobordism.euler_comp`, `Cobordism.euler_sum`: the Euler characteristic adds.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

/-- A piece of a cobordism. -/
inductive CobordismPiece where
  /-- One circle to one circle. -/
  | cylinder
  /-- No circle to one circle: a disk. -/
  | birth
  /-- One circle to no circle: a disk. -/
  | death
  /-- Two circles to one circle. -/
  | merge
  /-- One circle to two circles. -/
  | split
  /-- Two circles that change places. -/
  | swap
  deriving DecidableEq, Repr, Inhabited

namespace CobordismPiece

/-- The number of circles at the top. -/
def top : CobordismPiece → Nat
  | .cylinder | .death | .split => 1 | .birth => 0 | .merge | .swap => 2

/-- The number of circles at the bottom. -/
def bottom : CobordismPiece → Nat
  | .cylinder | .birth | .merge => 1 | .death => 0 | .split | .swap => 2

/-- The Euler characteristic. -/
def euler : CobordismPiece → Int
  | .cylinder | .swap => 0 | .birth | .death => 1 | .merge | .split => -1

end CobordismPiece

/-- A surface between `m` circles at the top and `n` circles at the bottom, as an expression in the
pieces. -/
inductive Cobordism : Nat → Nat → Type where
  /-- One piece. -/
  | piece (p : CobordismPiece) : Cobordism p.top p.bottom
  /-- The empty surface. -/
  | empty : Cobordism 0 0
  /-- `g` under `f`. -/
  | comp {a b c : Nat} (f : Cobordism a b) (g : Cobordism b c) : Cobordism a c
  /-- `g` on the right of `f`. -/
  | sum {a b c d : Nat} (f : Cobordism a b) (g : Cobordism c d) : Cobordism (a + c) (b + d)
  deriving Repr

/-- The cylinder: one circle to one circle. -/
def cylinder : Cobordism 1 1 := .piece .cylinder

/-- The birth of a circle: a disk. -/
def birth : Cobordism 0 1 := .piece .birth

/-- The death of a circle: a disk. -/
def death : Cobordism 1 0 := .piece .death

/-- The merger of two circles: a pair of pants. -/
def merge : Cobordism 2 1 := .piece .merge

/-- The split of a circle into two: a pair of pants. -/
def split : Cobordism 1 2 := .piece .split

/-- The exchange of two circles: two cylinders that pass each other. -/
def swap : Cobordism 2 2 := .piece .swap

/-- `n` cylinders side by side. -/
def cylinders : (n : Nat) → Cobordism n n
  | 0 => .empty
  | n + 1 => .sum (cylinders n) cylinder

instance {a b c : Nat} : HShiftRight (Cobordism a b) (Cobordism b c) (Cobordism a c) := ⟨.comp⟩
instance {a b c d : Nat} :
    HAdd (Cobordism a b) (Cobordism c d) (Cobordism (a + c) (b + d)) := ⟨.sum⟩

namespace Cobordism

/-- The Euler characteristic. -/
def euler {a b : Nat} : Cobordism a b → Int
  | .piece p => p.euler
  | .empty => 0
  | .comp f g | .sum f g => f.euler + g.euler

/-- The Euler characteristic of a composite is the sum: circles have the Euler characteristic
zero. -/
theorem euler_comp {a b c : Nat} (f : Cobordism a b) (g : Cobordism b c) :
    (f >>> g).euler = f.euler + g.euler := rfl

/-- The Euler characteristic of two surfaces side by side is the sum. -/
theorem euler_sum {a b c d : Nat} (f : Cobordism a b) (g : Cobordism c d) :
    (f + g).euler = f.euler + g.euler := rfl

/-! ### Rows -/

/-- The rows of pieces from the top. In `f + g` the shorter surface goes on with cylinders. -/
def rows {a b : Nat} : Cobordism a b → List (List CobordismPiece)
  | .piece p => [[p]]
  | .empty => []
  | .comp f g => f.rows ++ g.rows
  | @sum _ b _ d f g =>
    let more := fun (n k : Nat) => List.replicate k (List.replicate n CobordismPiece.cylinder)
    List.zipWith (· ++ ·) (f.rows ++ more b (g.rows.length - f.rows.length))
      (g.rows ++ more d (f.rows.length - g.rows.length))

/-- The number of circles at the top of a row. -/
def topOf (r : List CobordismPiece) : Nat := (r.map CobordismPiece.top).sum

/-- The number of circles at the bottom of a row. -/
def bottomOf (r : List CobordismPiece) : Nat := (r.map CobordismPiece.bottom).sum

/-- The rows go from `m` circles to `n` circles, each row from the circles with which the row above
ends. -/
def Fit : Nat → List (List CobordismPiece) → Nat → Prop
  | m, [], n => m = n
  | m, r :: rs, n => topOf r = m ∧ Fit (bottomOf r) rs n

/-- Rows from `a` circles to `b`, and then rows from `b` circles to `c`, go from `a` to `c`. -/
theorem fit_append {a b c : Nat} {rs ss : List (List CobordismPiece)} (h : Fit a rs b)
    (h' : Fit b ss c) : Fit a (rs ++ ss) c := by
  induction rs generalizing a with
  | nil => cases h; exact h'
  | cons r rs ih => exact ⟨h.1, ih h.2⟩

/-- Any number of rows of `n` cylinders each go from `n` circles to `n` circles. -/
theorem fit_cylinders (n k : Nat) :
    Fit n (List.replicate k (List.replicate n CobordismPiece.cylinder)) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : topOf (List.replicate n CobordismPiece.cylinder) = n ∧
        bottomOf (List.replicate n CobordismPiece.cylinder) = n := by
      simp [topOf, bottomOf, CobordismPiece.top, CobordismPiece.bottom]
    exact ⟨h.1, by rw [h.2]; exact ih⟩

/-- Two lists of equally many rows, side by side, go from the circles of both tops to the circles
of both bottoms. -/
theorem fit_zip {a b c d : Nat} {rs ss : List (List CobordismPiece)} (hl : rs.length = ss.length)
    (h : Fit a rs b) (h' : Fit c ss d) : Fit (a + c) (List.zipWith (· ++ ·) rs ss) (b + d) := by
  induction rs generalizing a c ss with
  | nil =>
    cases ss with
    | nil => cases h; cases h'; rfl
    | cons s ss => simp at hl
  | cons r rs ih =>
    cases ss with
    | nil => simp at hl
    | cons s ss =>
      refine ⟨?_, ?_⟩
      · simp [topOf, ← h.1, ← h'.1]
      · have := ih (by simpa using hl) h.2 h'.2
        simpa [bottomOf] using this

/-- The rows of a cobordism fit together, from its circles at the top to those at the bottom. -/
theorem rows_fit {a b : Nat} (f : Cobordism a b) : Fit a f.rows b := by
  induction f with
  | piece p => simp [rows, Fit, topOf, bottomOf]
  | empty => rfl
  | comp f g hf hg => exact fit_append hf hg
  | sum f g hf hg =>
    refine fit_zip ?_ (fit_append hf (fit_cylinders _ _)) (fit_append hg (fit_cylinders _ _))
    simp only [List.length_append, List.length_replicate]
    omega

/-! ### Components and genus -/

/-- The components that the circles at the bottom of a row belong to, and the number of components
so far, from the same data at its top. `fresh` is a number that no component has. -/
def join : List CobordismPiece → List Nat → (fresh count : Nat) → List Nat × Nat × Nat
  | [], cs, fresh, count => (cs, fresh, count)
  | .birth :: ps, cs, fresh, count =>
    let (ds, fresh', count') := join ps cs (fresh + 1) (count + 1)
    (fresh :: ds, fresh', count')
  | .cylinder :: ps, c :: cs, fresh, count =>
    let (ds, fresh', count') := join ps cs fresh count
    (c :: ds, fresh', count')
  | .death :: ps, _ :: cs, fresh, count => join ps cs fresh count
  | .split :: ps, c :: cs, fresh, count =>
    let (ds, fresh', count') := join ps cs fresh count
    (c :: c :: ds, fresh', count')
  | .merge :: ps, c :: _ :: cs, fresh, count =>
    let (ds, fresh', count') := join ps cs fresh count
    (c :: ds, fresh', count')
  | .swap :: ps, c :: d :: cs, fresh, count =>
    let (ds, fresh', count') := join ps cs fresh count
    (d :: c :: ds, fresh', count')
  | _ :: _, cs, fresh, count => (cs, fresh, count)

/-- The pairs of components that the mergers of a row join. -/
def merged : List CobordismPiece → List Nat → List (Nat × Nat)
  | [], _ => []
  | p :: ps, cs =>
    let rest := merged ps (cs.drop p.top)
    match p, cs with
    | .merge, c :: d :: _ => (c, d) :: rest
    | _, _ => rest

/-- The components and their number after one more row. -/
def step (state : List Nat × Nat × Nat) (row : List CobordismPiece) : List Nat × Nat × Nat :=
  let (cs, fresh, count) := state
  let rename := fun (pairs : List (Nat × Nat)) => pairs.foldl (init := (cs, count, pairs))
    fun (cs, count, todo) _ => match todo with
      | [] => (cs, count, [])
      | (c, d) :: rest =>
        if c = d then (cs, count, rest)
        else
          let f := fun x => if x = d then c else x
          (cs.map f, count - 1, rest.map fun (x, y) => (f x, f y))
  let (cs, count, _) := rename (merged row cs)
  join row cs fresh count

/-- The number of components of the surface. -/
def components {a b : Nat} (f : Cobordism a b) : Nat :=
  (f.rows.foldl step (List.range a, a, a)).2.2

/-- The genus of a connected surface, from its Euler characteristic and its boundary circles;
`none` for a surface that is empty or has more than one component. -/
def genus? {a b : Nat} (f : Cobordism a b) : Option Nat :=
  if f.components = 1 then some ((2 - f.euler - a - b) / 2).toNat else none

/-! ### The lines -/

/-- The distance of the middles of two neighboring circles, which is the height of a row too. -/
def pitch : Rat := 8 / 5

/-- The radius of a circle across the page. It is `11 / 32` of the distance of two circles, so that
the lines of two tubes that pass each other meet at the parameters `1 / 4`, `1 / 2` and
`3 / 4`. -/
def radius : Rat := 11 / 20

/-- The radius of a circle down the page. -/
def depth : Rat := 3 / 20

/-- The abscissa of the middle of the circle number `j` of `n`. -/
def place (n j : Nat) : Rat := pitch * ((j : Rat) - ((n : Rat) - 1) / 2)

/-- The side of a tube: from `(x, y)` down one row to the abscissa `x'`. -/
def side (x x' y : Rat) : Cubic :=
  ⟨(x, y), (x, y - pitch / 2), (x', y - pitch / 2), (x', y - pitch)⟩

/-- The lines of a piece whose top is at the height `y`, with the middles of its circles at the top
and at the bottom. -/
def lines (p : CobordismPiece) (tops bottoms : List Rat) (y : Rat) : List (List Cubic) :=
  let r := radius
  let low := y - pitch
  match p, tops, bottoms with
  | .cylinder, [u], [v] => [[side (u - r) (v - r) y], [side (u + r) (v + r) y]]
  | .birth, [], [v] => [Cubic.half (v, low) (-r, 0) (0, 7 / 10)]
  | .death, [u], [] => [Cubic.half (u, y) (-r, 0) (0, -7 / 10)]
  | .merge, [u, u'], [v] =>
    let m := (u + u') / 2
    [[side (u - r) (v - r) y], [side (u' + r) (v + r) y],
      Cubic.half (m, y) (u + r - m, 0) (0, -13 / 20)]
  | .split, [u], [v, v'] =>
    let m := (v + v') / 2
    [[side (u - r) (v - r) y], [side (u + r) (v' + r) y],
      Cubic.half (m, low) (v + r - m, 0) (0, 13 / 20)]
  | .swap, [u, u'], [v, v'] =>
    -- the tube from the left is in front; the lines of the other one stop at its sides
    let left := side (u' - r) (v - r) y
    let right := side (u' + r) (v + r) y
    [[side (u - r) (v' - r) y], [side (u + r) (v' + r) y],
      [left.halves.1.halves.1], [left.halves.2],
      [right.halves.1], [right.halves.2.halves.2]]
  | _, _, _ => []

/-- The lines of a row, from the numbers of circles that are on the left of what is left of it. -/
def rowLines (m n : Nat) (y : Rat) : List CobordismPiece → (i j : Nat) → List (List Cubic)
  | [], _, _ => []
  | p :: ps, i, j =>
    lines p ((List.range p.top).map fun k => place m (i + k))
      ((List.range p.bottom).map fun k => place n (j + k)) y ++
      rowLines m n y ps (i + p.top) (j + p.bottom)

/-- The lines of all rows, from the height `y` down. -/
def allLines : List (List CobordismPiece) → Rat → List (List Cubic)
  | [], _ => []
  | r :: rs, y => rowLines (topOf r) (bottomOf r) y r 0 0 ++ allLines rs (y - pitch)

section Draw

variable {K : Type} [Scalar K]

/-- The circle number `j` of `n` at the height `y`: the half in front, and the half behind. -/
def circleAt (n j : Nat) (y : Rat) : Elem K × Elem K :=
  let c : QPoint := (place n j, y)
  (Picture.draw (Cubic.path (Cubic.half c (-radius, 0) (0, -depth))),
    Picture.draw (Cubic.path (Cubic.half c (-radius, 0) (0, depth))))

/-- The surface as an element of a picture: the circles at the top are at the height 0, and each row
is `8 / 5` high. The half of a circle at the bottom that is behind the surface is dashed. `cuts`
draws the circles between the rows too, in the faint ink. -/
def draw {a b : Nat} (f : Cobordism a b) (cuts : Bool := false) : Elem K :=
  let rs := f.rows
  let ends := (List.range a).flatMap fun j =>
    let (front, back) := circleAt (K := K) a j 0
    [front, back]
  let feet := (List.range b).flatMap fun j =>
    let (front, back) := circleAt (K := K) b j (-(pitch * rs.length))
    [back.dashed, front]
  let between := if cuts then (List.range (rs.length - 1)).flatMap fun k =>
      let n := bottomOf (rs.getD k [])
      (List.range n).flatMap fun j =>
        let (front, back) := circleAt (K := K) n j (-(pitch * ((k : Rat) + 1)))
        [back.faint.dashed, front.faint]
    else []
  let lines := withReduced (allLines rs 0) (·.map fun zs => Picture.draw (Cubic.path zs))
  .scope { style := { width := some (11 / 10), cap := some .round } }
    (between ++ lines ++ ends ++ feet)

end Draw

end Cobordism

end PILean.Topology
