/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Picture.Faithful

/-!
# Sample pictures of the picture core

Six pictures written with the picture core, each for a part of its range. They show how a picture
reads. After each picture, a theorem states what the picture is: positions for every measure,
resolved paths, that no part is floating and that there is no problem. The kernel checks each
theorem by evaluating the plan of the picture (`decide +kernel`); a statement for every measure
follows from the plan by `Picture.center?_of_plan`. `PILeanTest.SpecMutations` checks that a
change to a picture breaks its theorem.

## Main definitions

* `triangle`, `pullback`, `automaton`, `parabola`, `rosette`, `lens`: the samples.
* `axes`, `petal`: a small picture that is used again is a Lean function.

## Main results

* `triangle_spec`, `pullback_spec`, `automaton_spec`, `parabola_spec`, `rosette_spec`,
  `lens_spec`: what each sample is.
* `meetNode_center`: the statement of the library about the place of a node, for a node at an
  intersection of two named paths.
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

/-- The triangle has no problem and no floating part; the right-angle mark is at the foot
`(4, 0)` of the altitude from `C = (4, 5)`, toward `B = (6, 0)`; and its marks have its ids. -/
theorem triangle_spec :
    triangle.problems = [] ∧ triangle.inexact = [] ∧
      triangle.plan.marks[3]?.map (·.shape) =
        some (.annot (.rightAngle (.exact ⟨(4, 5), 0⟩) (.exact ⟨(4, 0), 0⟩) (.exact ⟨(6, 0), 0⟩))) ∧
      triangle.ids = ["#0", "#1", "#2", "#3", "#4", "#4.#l0", "#5", "#5.#l0", "#6", "#6.#l0",
        "#7", "#7.#l0", "#8", "#8.#l0"] := by
  decide +kernel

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

/-- For every measure, the objects of the pullback square are on the grid: a position on the grid
does not depend on the size of a label. The square has no problem and no floating part (an end
of an arrow cut at the border of a node is a convention of drawing). -/
theorem pullback_spec :
    (∀ m, (pullback.resolve m).center? "P" = some (.exact { world := (0, 0) }) ∧
      (pullback.resolve m).center? "A" = some (.exact { world := (2, 0) }) ∧
      (pullback.resolve m).center? "B" = some (.exact { world := (0, -1) }) ∧
      (pullback.resolve m).center? "C" = some (.exact { world := (2, -1) })) ∧
    pullback.problems = [] ∧ pullback.inexact = [] :=
  ⟨fun m => ⟨Picture.center?_of_plan (by decide +kernel) m,
    Picture.center?_of_plan (by decide +kernel) m, Picture.center?_of_plan (by decide +kernel) m,
    Picture.center?_of_plan (by decide +kernel) m⟩, by decide +kernel, by decide +kernel⟩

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

/-- The second state of the automaton is at the world point of the first, moved to the right on
the page by 48 points and the half widths of the two states (the atoms 0 and 5 are the half
widths of the boxes of the nodes number 0 and 1). The automaton has no problem and no floating
part. -/
theorem automaton_spec :
    automaton.plan.center? "q1" =
        some (.exact ⟨(0, 0), ⟨⟨48, [(0, 1), (5, 1)]⟩, 0⟩⟩) ∧
      automaton.problems = [] ∧ automaton.inexact = [] := by
  decide +kernel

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

/-- The picture of the parabola has no problem and no floating part; the hatched rectangle is
clipped by the group `#0`, whose clip path is the region under the arc. -/
theorem parabola_spec :
    parabola.problems = [] ∧ parabola.inexact = [] ∧
      parabola.plan.groups.map (fun g => (g.id, g.clip)) =
        [("#0", some (.segs [.move (.exact ⟨(0, 0), 0⟩),
          .quad (.exact ⟨(1, 0), 0⟩) (.exact ⟨(2, 4), 0⟩), .line (.exact ⟨(2, 0), 0⟩),
          .close]))] := by
  decide +kernel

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

/-- The outline of the petal turned a quarter turn is the outline turned exactly; the third copy
has its own style `petal`; the circle on the background layer is written last; there is no
problem and no floating part. -/
theorem rosette_spec :
    rosette.plan.pathOf? "n.outline" =
        some (.segs [.move (.exact ⟨(0, 0), 0⟩), .quad (.exact ⟨(-1, 1), 0⟩) (.exact ⟨(0, 3), 0⟩),
          .quad (.exact ⟨(1, 1), 0⟩) (.exact ⟨(0, 0), 0⟩), .close]) ∧
      (rosette.plan.mark? "w.outline").bind (·.style.stroke) = some (.accent 1) ∧
      (rosette.plan.mark? "e.outline").bind (·.style.stroke) = some (.accent 0) ∧
      rosette.ids = ["e.outline", "e.#1", "n.outline", "n.#1", "w.outline", "w.#1", "s.outline",
        "s.#1", "#4"] ∧
      rosette.problems = [] ∧ rosette.inexact = [] := by
  decide +kernel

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

/-- The two circles of the lens meet at `(3, 4)` first, in the order of the circle `a` from its
starting point counterclockwise: for every measure, `X` is there. The lens has no problem and no
floating part. -/
theorem lens_spec :
    (∀ m, (lens.resolve m).center? "X" = some (.exact { world := (3, 4) })) ∧
      lens.problems = [] ∧ lens.inexact = [] :=
  ⟨Picture.center?_of_plan (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- Two circles and a node at their second meeting point. A coordinate before the node asks for
the meeting points of the same pair, so resolution has kept them when it places the node. -/
def meetNode : Picture Rat where
  elems :=
    [ draw (Path.disk at(0, 0) 5) |>.named "a",
      draw (Path.disk at(6, 0) 5) |>.named "b",
      coord "X" (.meet "a" "b"),
      .leaf (.node "N" (.meet "a" "b" 1) "$n$") ]

/-- The statement of the library about the place of a node (`Picture.center?_node`) applies to a
node placed at an intersection: its hypothesis about the coordinate is checked in the context
that resolution reads, which has the kept meeting points. For every measure, the node is at
`(3, -4)`. -/
theorem meetNode_center (m : Measure) :
    (meetNode.resolve m).center? "N" = some (.exact { world := (3, -4) }) :=
  Picture.center?_of_plan
    (Picture.center?_node meetNode 3 "N" (.meet "a" "b" 1) "$n$" {} [] [] (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) m

/-- The context in which the node of `meetNode` is placed has the meeting points of the two
circles, kept when the coordinate before it asked for them. -/
theorem meetNode_kept :
    (meetNode.ctxAt 3 [.meet "a" "b" 1]).meets.map (·.1) = [("a", "b")] := by decide +kernel

end PILeanTest.PictureSamples
