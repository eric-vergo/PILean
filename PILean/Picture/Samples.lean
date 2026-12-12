/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Sketch

/-!
# The picture core: sample pictures of the design

Six pictures written with the declarations of `PILean.Picture.Sketch`, for the design in
`docs/design/picture-core.md`. They show how a picture reads. The library root does not import
this module, and nothing draws these pictures: `PILeanTest.PictureSketch` checks that they
resolve without a problem.

## Main definitions

* `triangle`, `pullback`, `automaton`, `parabola`, `rosette`, `lens`: the samples.
* `axes`, `petal`: a small picture that is used again is a Lean function.
-/

namespace PILean.Picture.Samples

open PILean.Picture

/-- A triangle with its circumcircle, the altitude from `C` and the right angle at its foot. Every
point is rational: `circumcenter` and `foot` are arithmetic in the field.

TikZ: coordinates, the `calc` projection, `tkz-euclide`'s circumcircle and right-angle mark,
`label` on a point. -/
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let C : QPoint := (4, 5)
    let O := circumcenter A B C
    let F := foot C A B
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
right.

TikZ: `tikz-cd` (a matrix of nodes, `\arrow` with labels, `swap`, the `\lrcorner` mark), node
names as coordinates, `positioning`. -/
def pullback : Picture Rat where
  title := "A pullback square"
  elems :=
    [ node `P "$A \\times_C B$",
      node `A "$A$" |>.rightOf `P 2,
      node `B "$B$" |>.belowOf `P,
      node `C "$C$" |>.belowOf `A,
      arrow `P `A |>.label "$p_1$",
      arrow `P `B |>.label "$p_2$" |>.mirror,
      arrow `A `C |>.label "$f$",
      arrow `B `C |>.label "$g$" |>.mirror,
      cornerMark `P `C ]

/-- An automaton with two states. The second state stands beside the first, 48 points from
border to border; the two edges bend apart; each state has a loop; a dashed frame behind the
states fits around them.

TikZ: the `automata` library (`state`, `initial`, `accepting`), `positioning` (`right=of`),
`bend left`, `loop above`, the `fit` library, the `backgrounds` library. -/
def automaton : Picture Rat where
  title := "An automaton with two states"
  elems :=
    [ state `q₀ "$q_0$" |>.initial,
      state `q₁ "$q_1$" |>.accepting |>.beside `q₀ .right 48,
      arrow `q₀ `q₁ |>.bend |>.label "$a$",
      arrow `q₁ `q₀ |>.bend |>.label "$b$",
      loop `q₀ |>.label "$b$",
      loop `q₁ .right |>.label "$a$",
      fit `frame [`q₀, `q₁] (sep := 14) |>.dashed |>.onLayer .background ]

/-- Axes from the origin to `(x, 0)` and to `(0, y)`, with their names at the tips. A small
picture that is used again is a function. -/
def axes (x y : Rat) : Elem Rat :=
  scope
    [ arrow (.pt (-1 / 2, 0)) (.pt (x, 0)) |>.label "$x$" .below (pos := 1),
      arrow (.pt (0, -1 / 2)) (.pt (0, y)) |>.label "$y$" .left (pos := 1) ]

/-- The area under `y = x²` from 0 to 2. The arc of the parabola is one quadratic curve, with its
control point where the tangents at its ends meet, so the curve is exact. The hatching is a
hatched rectangle clipped to the region.

TikZ: `\clip` in a scope, the `patterns` library, a parabola, the `decorations.pathreplacing`
brace with `mirror` and a label, `\draw[->]` axes. -/
def parabola : Picture Rat where
  title := "The area under a parabola"
  elems :=
    let O : QPoint := (0, 0)
    let a : QPoint := (2, 0)
    let P : QPoint := (2, 4)
    let arc := Path.start O |>.quadTo (.pt (1, 0)) P
    [ rect O P |>.hatch (1 / 8) 6 |>.width 0 |>.clip (arc |>.lineTo a |>.close),
      axes 3 (9 / 2),
      segment a P |>.dashed,
      draw arc |>.accent 0 |>.thick |>.label "$y = x^2$" .left (pos := 3 / 4),
      brace O a |>.mirror |>.label "$2$" ]

/-- A petal: a closed outline of two quadratic curves in the named style `petal`, and its middle
line in the named style `vein`. -/
def petal : Elem Rat :=
  let tip : Coord Rat := .pt (3, 0)
  scope
    [ draw (Path.start (.pt (0, 0)) |>.quadTo (.pt (1, 1)) tip |>.quadTo (.pt (1, -1)) (.pt (0, 0))
        |>.close) |>.use `petal |>.named `outline,
      segment (.pt (0, 0)) tip |>.use `vein ]

/-- Four copies of a petal, each turned a quarter turn more (exact over the rationals), in two
named styles of the picture. The third copy changes the style `petal` for its own elements. A
dashed circle is drawn behind them, although it is written last.

TikZ: `scope` with `rotate`, named styles (`petal/.style`), a style changed in a scope
(`petal/.append style`), `pic`, layers (`on background layer`). -/
def rosette : Picture Rat where
  title := "Four copies of a petal"
  styles :=
    [ (`petal, { stroke := some (.accent 0), fill := some (.flat (.accent 0)) }),
      (`vein, { stroke := some .faint, dash := some .dashed }) ]
  elems :=
    [ petal |>.named `e,
      petal |>.rotate (1 / 4) |>.named `n,
      petal |>.rotate (1 / 2) |>.named `w
        |>.restyle `petal { stroke := some (.accent 1), fill := some (.flat (.accent 1)) },
      petal |>.rotate (3 / 4) |>.named `s,
      circle (.pt (0, 0)) (.pt (3, 0)) |>.faint |>.dashed |>.onLayer .background ]

/-- The lens of two disks, as the intersection of their regions, and the point `X` where the two
circles meet, used as a coordinate. The disks have the radius 5 about `(0, 0)` and `(6, 0)`, so
the circles meet at the rational points `(3, 4)` and `(3, -4)`.

TikZ: `\clip` used twice for an intersection (here a true intersection of regions), `name path`
and `name intersections` of the `intersections` library, a named coordinate. -/
def lens : Picture Rat where
  title := "The lens of two disks"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let a := Path.disk A 5
    let b := Path.disk B 5
    [ fill (a ∩ b) |>.named `lens,
      draw a |>.named `a,
      draw b |>.named `b,
      coord `X (.meet `a `b),
      segment A `X |>.dashed,
      segment B `X |>.dashed,
      dot A |>.label "$A$" .below,
      dot B |>.label "$B$" .below,
      dot `X |>.label "$X$" .above ]

end PILean.Picture.Samples
