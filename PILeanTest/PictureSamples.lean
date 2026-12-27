/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture

/-!
# Sample pictures of the picture core

Six pictures written with the picture core, each for a part of its range. They show how a picture
reads. `dataChecks` evaluates their plans and compares positions, resolved paths, styles and ids
with the expected values.

## Main definitions

* `triangle`, `pullback`, `automaton`, `parabola`, `rosette`, `lens`: the samples.
* `axes`, `petal`: a small picture that is used again is a Lean function.
* `meetNode`: a node at an intersection of two named paths.
* `dataChecks`: the checks, by name.
-/

namespace PILeanTest.PictureSamples

open PILean PILean.Picture

/-- A triangle with its circumcircle, the altitude from `C` and the right angle at its foot. Every
point is rational: `circumcenter` and `foot` are arithmetic in the field. -/
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let C : QPoint := (4, 5)
    let O := Geo.circumcenter A B C
    let F := Geo.foot C A B
    [ circle O A |>.faint,
      polygon [A, B, C],
      segment C F |>.dashed,
      rightAngle C F B,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above,
      dot F |>.label "$F$" .below,
      dot O |>.label "$O$" .right |>.faint ]

/-- A pullback square: four objects on a grid, four labelled arrows cut at the borders of the
objects, and the corner mark. A label stands on the left of its arrow; `mirror` puts it on the
right. -/
def pullback : Picture Rat where
  title := "A pullback square"
  elems :=
    [ node "P" "$A \\times_C B$",
      node "A" "$A$" |>.rightOf "P" 2,
      node "B" "$B$" |>.belowOf "P",
      node "C" "$C$" |>.belowOf "A",
      arrow "P" "A" |>.label "$p_1$",
      arrow "P" "B" |>.label "$p_2$" |>.mirror,
      arrow "A" "C" |>.label "$f$",
      arrow "B" "C" |>.label "$g$" |>.mirror,
      cornerMark "P" "C" ]

/-- An automaton with two states. The second state stands beside the first, 48 points from
border to border; the two edges bend apart; each state has a loop; a dashed frame behind the
states fits around them. -/
def automaton : Picture Rat where
  title := "An automaton with two states"
  elems :=
    [ state "q0" "$q_0$" |>.initial,
      state "q1" "$q_1$" |>.accepting |>.beside "q0" .right 48,
      arrow "q0" "q1" |>.bend |>.label "$a$",
      arrow "q1" "q0" |>.bend |>.label "$b$",
      loop "q0" |>.label "$b$",
      loop "q1" .right |>.label "$a$",
      fit "frame" ["q0", "q1"] (sep := 22) |>.dashed |>.onLayer .background ]

/-- Axes from the origin to `(x, 0)` and to `(0, y)`, with their names at the tips. A small
picture that is used again is a function. -/
def axes (x y : Rat) : Elem Rat :=
  scope
    [ arrow at(-1 / 2, 0) at(x, 0) |>.label "$x$" .below (pos := 1),
      arrow at(0, -1 / 2) at(0, y) |>.label "$y$" .left (pos := 1) ]

/-- The area under `y = x²` from 0 to 2. The arc of the parabola is one quadratic curve, with its
control point where the tangents at its ends meet, so the curve is exact. Its name is a node at
the point `(3/2, 9/4)` of the curve: a label at a fraction of the length of the curve is a
floating part. The hatching is a hatched rectangle clipped to the region. -/
def parabola : Picture Rat where
  title := "The area under a parabola"
  elems :=
    let O : QPoint := (0, 0)
    let a : QPoint := (2, 0)
    let P : QPoint := (2, 4)
    let arc := Path.start O |>.quadTo at(1, 0) P
    [ rect O P |>.hatch (deg 45) 6 |>.noStroke |>.clip (arc |>.lineTo a |>.close),
      axes 3 (9 / 2),
      segment a P |>.dashed,
      draw arc |>.accent 0 |>.thick,
      node "" "$y = x^2$" |>.pos at(3 / 2, 9 / 4) .southEast,
      brace O a |>.mirror |>.label "$2$" ]

/-- A petal: a closed outline of two quadratic curves in the named style `petal`, and its middle
line in the named style `vein`. -/
def petal : Elem Rat :=
  scope
    [ draw (Path.start at(0, 0) |>.quadTo at(1, 1) at(3, 0) |>.quadTo at(1, -1) at(0, 0) |>.close)
        |>.use "petal" |>.named "outline",
      segment at(0, 0) at(3, 0) |>.use "vein" ]

/-- Four copies of a petal, each turned a quarter turn more (exact over the rationals), in two
named styles of the picture. The third copy changes the style `petal` for its own elements. A
dashed circle is drawn behind them, although it is written last. -/
def rosette : Picture Rat where
  title := "Four copies of a petal"
  styles :=
    [ ("petal", { stroke := some (.accent 0), fill := some (.flat (.accent 0)) }),
      ("vein", { stroke := some .faint, dash := some (.dashed) }) ]
  elems :=
    [ petal |>.named "e",
      petal |>.rotate (deg 90) |>.named "n",
      petal |>.rotate (deg 180) |>.named "w"
        |>.restyle "petal" { stroke := some (.accent 1), fill := some (.flat (.accent 1)) },
      petal |>.rotate (deg 270) |>.named "s",
      circle at(0, 0) at(3, 0) |>.faint |>.dashed |>.onLayer .background ]

/-- The lens of two disks, as the intersection of their regions, and the point `X` where the two
circles meet, used as a coordinate. The disks have the radius 5 about `(0, 0)` and `(6, 0)`, so
the circles meet at the rational points `(3, 4)` and `(3, -4)`. -/
def lens : Picture Rat where
  title := "The lens of two disks"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let a := Path.disk A 5
    let b := Path.disk B 5
    [ fill (a ∩ b) |>.named "lens",
      draw a |>.named "a",
      draw b |>.named "b",
      coord "X" (.meet "a" "b"),
      segment A "X" |>.dashed,
      segment B "X" |>.dashed,
      dot A |>.label "$A$" .below,
      dot B |>.label "$B$" .below,
      dot "X" |>.label "$X$" .above ]

/-- Two circles and a node at their second meeting point. A coordinate before the node asks for
the meeting points of the same pair, so resolution has kept them when it places the node. -/
def meetNode : Picture Rat where
  elems :=
    [ draw (Path.disk at(0, 0) 5) |>.named "a",
      draw (Path.disk at(6, 0) 5) |>.named "b",
      coord "X" (.meet "a" "b"),
      .leaf (.node "N" (.meet "a" "b" 1) "$n$") ]

/-- The evaluated checks of the sample pictures. That a sample has no problem and no floating part
is checked in `PILeanTest.PictureChecks.checks`. -/
def dataChecks : Array (String × Bool) :=
  #[("sample triangle: the right angle is at the foot of the altitude, and the ids",
      triangle.plan.marks[3]?.map (·.shape) ==
          some (.annot (.rightAngle (.exact ⟨(4, 5), 0⟩) (.exact ⟨(4, 0), 0⟩)
            (.exact ⟨(6, 0), 0⟩))) &&
        triangle.ids == ["#0", "#1", "#2", "#3", "#4", "#4.#l0", "#5", "#5.#l0", "#6", "#6.#l0",
          "#7", "#7.#l0", "#8", "#8.#l0"]),
    ("sample pullback: the objects are on the grid",
      [("P", (0, 0)), ("A", (2, 0)), ("B", (0, -1)), ("C", (2, -1))].all fun (id, p) =>
        pullback.plan.center? id == some (.exact { world := p })),
    ("sample automaton: the second state is beside the first, 48 points from border to border",
      automaton.plan.center? "q1" == some (.exact ⟨(0, 0), ⟨⟨48, [(0, 1), (5, 1)]⟩, 0⟩⟩)),
    ("sample parabola: the hatched rectangle is clipped by the region under the arc",
      parabola.plan.groups.map (fun g => (g.id, g.clip)) ==
        [("#0", some (.segs [.move (.exact ⟨(0, 0), 0⟩),
          .quad (.exact ⟨(1, 0), 0⟩) (.exact ⟨(2, 4), 0⟩), .line (.exact ⟨(2, 0), 0⟩),
          .close]))]),
    ("sample rosette: the outline turned a quarter turn, the styles of two copies, and the ids",
      rosette.plan.pathOf? "n.outline" ==
          some (.segs [.move (.exact ⟨(0, 0), 0⟩), .quad (.exact ⟨(-1, 1), 0⟩) (.exact ⟨(0, 3), 0⟩),
            .quad (.exact ⟨(1, 1), 0⟩) (.exact ⟨(0, 0), 0⟩), .close]) &&
        (rosette.plan.mark? "w.outline").bind (·.style.stroke) == some (.accent 1) &&
        (rosette.plan.mark? "e.outline").bind (·.style.stroke) == some (.accent 0) &&
        rosette.ids == ["e.outline", "e.#1", "n.outline", "n.#1", "w.outline", "w.#1",
          "s.outline", "s.#1", "#4"]),
    ("sample lens: the circles meet at (3, 4) first",
      lens.plan.center? "X" == some (.exact { world := (3, 4) })),
    ("sample meetNode: the node is at the second meeting point",
      meetNode.plan.center? "N" == some (.exact { world := (3, -4) }))]

end PILeanTest.PictureSamples
