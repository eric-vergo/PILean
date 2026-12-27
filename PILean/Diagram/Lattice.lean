/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.Basic

/-!
# Lattices in the plane

A `PlaneLattice` is the lattice `ℤω₁ + ℤω₂` of two rational vectors, with a window that is a
closed box. It is a lattice of the complex plane, with `ω₁` and `ω₂` read as complex numbers. Its
drawing has these parts:

* a dot at each lattice point in the window. A dot is in accent 1 where a predicate on the
  coefficients marks it, for example the Gaussian primes among the Gaussian integers.
* the fundamental parallelogram `0, ω₁, ω₁ + ω₂, ω₂`
* the two axes.

The drawn lattice points are `points`. These are the points `m ω₁ + n ω₂` in the window, for the
integers `m, n` with `|m|, |n| ≤ bound` (in that order, `m` first). `bound` is computed from the
window and the inverse of the matrix of `ω₁, ω₂`, so that each lattice point in the window has
coefficients in that bound.

## Main definitions

* `PlaneLattice`, `PlaneLattice.det`, `PlaneLattice.bound`, `PlaneLattice.candidates`,
  `PlaneLattice.points`, `PlaneLattice.draw`, `PlaneLattice.figure`
* `Diagram.dots`: the dots that a diagram draws, with their parts and inks
-/

namespace PILean.Diagram

/-- The dots a diagram draws: `(i, p, ink)` for each mark of the part `vertex i` that is a dot
at `p`, in order. -/
def Diagram.dots (d : Diagram) : List (Nat × QPoint × Ink) :=
  d.marks.filterMap fun m => match m.part, m.shape with
    | .vertex i, .dot p => some (i, p, m.ink)
    | _, _ => none

/-- A lattice of the plane with a window and a marking of its points. -/
structure PlaneLattice where
  /-- The first period. -/
  w1 : QPoint
  /-- The second period. -/
  w2 : QPoint
  /-- The lower left corner of the window. -/
  lo : QPoint
  /-- The upper right corner of the window. -/
  hi : QPoint
  /-- True for the points `m ω₁ + n ω₂` that are marked, by their coefficients. -/
  marked : Int → Int → Bool := fun _ _ => false
  /-- The ink of the points that are not marked (the faint ink when the marked ones are what the
  figure shows). -/
  plainInk : Ink := .ink

namespace PlaneLattice

/-- The most points a figure considers: `(2 bound + 1)²` at most. -/
def maxCandidates : Nat := 40000

/-- The determinant `ω₁ × ω₂` (zero when the periods are dependent: no lattice). -/
def det (Λ : PlaneLattice) : Rat := Λ.w1.1 * Λ.w2.2 - Λ.w1.2 * Λ.w2.1

/-- The absolute value. -/
def qabs (q : Rat) : Rat := if q < 0 then -q else q

/-- A bound on the coefficients of the lattice points in the window. Let `X` and `Y` be the
largest absolute coordinates of the window. Then `m = (x ω₂.y - y ω₂.x) / det` gives
`|m| ≤ (|ω₂.y| X + |ω₂.x| Y) / |det|`. In the same way, `n = (y ω₁.x - x ω₁.y) / det` gives a
bound on `|n|`. The result is the larger bound, rounded up. -/
def bound (Λ : PlaneLattice) : Nat :=
  let X := max (qabs Λ.lo.1) (qabs Λ.hi.1)
  let Y := max (qabs Λ.lo.2) (qabs Λ.hi.2)
  let d := qabs Λ.det
  if d = 0 then 0 else
    let bm := (qabs Λ.w2.2 * X + qabs Λ.w2.1 * Y) / d
    let bn := (qabs Λ.w1.1 * Y + qabs Λ.w1.2 * X) / d
    (max bm bn).ceil.toNat

/-- The point `m ω₁ + n ω₂`. -/
def at_ (Λ : PlaneLattice) (m n : Int) : QPoint :=
  (m * Λ.w1.1 + n * Λ.w2.1, m * Λ.w1.2 + n * Λ.w2.2)

/-- True if a point lies in the window (closed). -/
def inWindow (Λ : PlaneLattice) (p : QPoint) : Bool :=
  decide (Λ.lo.1 ≤ p.1) && decide (p.1 ≤ Λ.hi.1) && decide (Λ.lo.2 ≤ p.2) && decide (p.2 ≤ Λ.hi.2)

/-- The coefficients `(m, n)` with `|m|, |n| ≤ bound`, `m` first. -/
def candidates (Λ : PlaneLattice) : List (Int × Int) :=
  let b := (Λ.bound : Int)
  let r := (List.range (2 * Λ.bound + 1)).map fun (i : Nat) => (i : Int) - b
  r.flatMap fun m => r.map fun n => (m, n)

/-- The coefficients of the drawn points: the candidates whose point is in the window. -/
def points (Λ : PlaneLattice) : List (Int × Int) :=
  Λ.candidates.filter fun (m, n) => Λ.inWindow (Λ.at_ m n)

/-- The ink of the point `m ω₁ + n ω₂`: accent 1 when marked, `plainInk` otherwise. -/
def pointInk (Λ : PlaneLattice) (m n : Int) : Ink := if Λ.marked m n then .accent 1 else Λ.plainInk

/-- The marks of the points: the `i`-th drawn point is a dot at its exact position in its ink
(`pointInk`). -/
def pointMarks (Λ : PlaneLattice) : List Mark :=
  Λ.points.zipIdx.map fun ((m, n), i) =>
    { part := .vertex i, shape := .dot (Λ.at_ m n), ink := Λ.pointInk m n }

/-- The decorations with their inks. These are the real axis (`axis 0`) and the imaginary axis
(`axis 1`) across the window, faint. They also include the fundamental parallelogram
`0, ω₁, ω₁ + ω₂, ω₂` (`note 0`) in accent 0. -/
def decorations (Λ : PlaneLattice) : List (Part × Shape × Ink) :=
  let o : QPoint := (0, 0)
  let w12 : QPoint := (Λ.w1.1 + Λ.w2.1, Λ.w1.2 + Λ.w2.2)
  [(.axis 0, .segment (Λ.lo.1, 0) (Λ.hi.1, 0), .faint),
    (.axis 1, .segment (0, Λ.lo.2) (0, Λ.hi.2), .faint),
    (.note 0, .polyline [o, Λ.w1, w12, Λ.w2, o], .accent 0)]

/-- The marks of the decorations. -/
def decorationMarks (Λ : PlaneLattice) : List Mark :=
  Λ.decorations.map fun (p, s, i) => { part := p, shape := s, ink := i }

/-- The diagram: the decorations, then the points. -/
def draw (Λ : PlaneLattice) : Diagram where
  marks := Λ.decorationMarks ++ Λ.pointMarks

/-- The diagram, or a note when the periods are dependent or there are more than `maxCandidates`
candidates. -/
def figure (Λ : PlaneLattice) : Diagram :=
  Diagram.capped (Λ.det ≠ 0 && (2 * Λ.bound + 1) * (2 * Λ.bound + 1) ≤ maxCandidates)
    "dependent periods, or too many points to draw" fun _ => { Λ.draw with width := 360 }

end PlaneLattice

end PILean.Diagram
