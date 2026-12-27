/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Link

/-!
# The Reidemeister moves

Each move is a pair of diagrams of a tangle with the same ends, `before` and `after`. The first move
takes away a kink, the second one pulls two strands apart, and the third one takes a strand past a
crossing of two other strands. The directions of the strands are up the page.

The second and the third move keep the Kauffman bracket of a tangle, the first one multiplies it by
`-A³` or `-A⁻³`, and the writhe changes only in the first move, by the sign of the kink.
`LinkDiagram.tangleBracket` and `LinkDiagram.writhe` compute them for the two diagrams of a move,
and tests compare the values.

## Main definitions

* `Move`, `reidemeister1`, `reidemeister2`, `reidemeister3`, `Move.mirror`, `Move.draw`.
-/

namespace PILean.Topology

open PILean.Picture

/-- A move: two diagrams of a tangle. -/
structure Move where
  /-- The diagram before the move. -/
  before : LinkDiagram
  /-- The diagram after the move. -/
  after : LinkDiagram
  deriving DecidableEq, Repr, Inhabited

/-- The first move: a kink with a positive crossing, and the strand without it. -/
def reidemeister1 : Move where
  before := ⟨[.arc [thru (-1 / 2) (-1) (some (0, 1)), over 0 0 (some (1, 1)),
    thru (1 / 2) (2 / 5) (some (1, 0)), thru (9 / 10) 0 (some (0, -1)),
    thru (1 / 2) (-2 / 5) (some (-1, 0)), under 0 0 (some (-1, 1)),
    thru (-1 / 2) 1 (some (0, 1))]]⟩
  after := ⟨[.arc [thru (-1 / 2) (-1) (some (0, 1)), thru (-1 / 2) 1 (some (0, 1))]]⟩

/-- The second move: a strand over another one with two crossings, and the two strands apart. -/
def reidemeister2 : Move where
  before := ⟨[
    .arc [thru (-1 / 2) (-1) (some (0, 1)), over 0 (-1 / 2) (some (1, 1)),
      thru (3 / 10) 0 (some (0, 1)), over 0 (1 / 2) (some (-1, 1)),
      thru (-1 / 2) 1 (some (0, 1))],
    .arc [thru (1 / 2) (-1) (some (0, 1)), under 0 (-1 / 2) (some (-1, 1)),
      thru (-3 / 10) 0 (some (0, 1)), under 0 (1 / 2) (some (1, 1)),
      thru (1 / 2) 1 (some (0, 1))]]⟩
  after := ⟨[
    .arc [thru (-1 / 2) (-1) (some (0, 1)), thru (-1 / 5) 0 (some (0, 1)),
      thru (-1 / 2) 1 (some (0, 1))],
    .arc [thru (1 / 2) (-1) (some (0, 1)), thru (1 / 5) 0 (some (0, 1)),
      thru (1 / 2) 1 (some (0, 1))]]⟩

/-- The third move: a strand between two others, in height, goes past their crossing from the left
to the right. -/
def reidemeister3 : Move where
  before := ⟨[
    .arc [thru (-1) (-1), over (-1 / 2) (-1 / 2) (some (1, 1)), over 0 0 (some (1, 1)), thru 1 1],
    .arc [thru 1 (-1), under 0 0 (some (-1, 1)), under (-1 / 2) (1 / 2) (some (-1, 1)),
      thru (-1) 1],
    .arc [thru 0 (-1) (some (0, 1)), under (-1 / 2) (-1 / 2) (some (-1, 1)),
      thru (-7 / 10) 0 (some (0, 1)), over (-1 / 2) (1 / 2) (some (1, 1)),
      thru 0 1 (some (0, 1))]]⟩
  after := ⟨[
    .arc [thru (-1) (-1), over 0 0 (some (1, 1)), over (1 / 2) (1 / 2) (some (1, 1)), thru 1 1],
    .arc [thru 1 (-1), under (1 / 2) (-1 / 2) (some (-1, 1)), under 0 0 (some (-1, 1)),
      thru (-1) 1],
    .arc [thru 0 (-1) (some (0, 1)), over (1 / 2) (-1 / 2) (some (1, 1)),
      thru (7 / 10) 0 (some (0, 1)), under (1 / 2) (1 / 2) (some (-1, 1)),
      thru 0 1 (some (0, 1))]]⟩

namespace Move

/-- The move with over and under exchanged at each crossing. -/
def mirror (m : Move) : Move := ⟨m.before.mirror, m.after.mirror⟩

/-- The first and the last point of each strand. -/
def ends (d : LinkDiagram) : List (Option QPoint × Option QPoint) :=
  d.strands.map fun s => (s.stops.head?.map (·.at_), s.stops.getLast?.map (·.at_))

/-- The two diagrams have the same ends, and no diagram has a problem. -/
def SameEnds (m : Move) : Prop :=
  ends m.before = ends m.after ∧ m.before.problems = [] ∧ m.after.problems = []

instance (m : Move) : Decidable m.SameEnds := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The move as an element of a picture: the two diagrams side by side, each in a square of the side
2, with an arrow that points both ways between them. -/
def draw {K : Type} [Scalar K] (m : Move) (gap : Rat := 7 / 2) (palette : List Ink := [])
    (arrows : Bool := false) : Elem K :=
  let move := fun (x : Rat) (e : Elem K) => e.shift (Scalar.ofRat x, Scalar.ofRat 0)
  scope [move (-7 / 4) (m.before.draw gap palette arrows),
    segment (pt (-2 / 5, 0)) (pt (2 / 5, 0)) |>.tips { head := [{}], tail := [{}] },
    move (7 / 4) (m.after.draw gap palette arrows)]

end Move

end PILean.Topology
