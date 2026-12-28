/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Pictures" =>
%%%
tag := "pictures"
%%%

```lean -show
namespace PictureGuide
```

A picture is a value of the type {name}`PILean.Picture`. The type has one parameter: the field
of the numbers of the picture. A picture over {name}`Rat` is an exact picture. A picture is a
list of elements. A builder makes an element, and a modifier changes an element. You write a
modifier after `|>.`.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture
```

The second import is for `@[figure]`, which records a figure
({ref "trust-build"}[Builds, Fingerprints and Checks]). You do not need it for a picture alone.

In this chapter, the objects of a picture come first, and then the picture that draws them. Several
pictures use the same names, such as `A`. Thus the objects of each picture are in a namespace, and
the line `open … in` opens it for one declaration.

This page tells you how to write a picture. The page
"Drawing a Picture" tells you how to write the files of a picture.

The picture core ({PILeanManual.api}`PILean.Picture`) resolves a picture: it finds each name,
applies each
transformation and calculates each position. The result is a list of marks with exact positions.

# Points and Constructions
%%%
tag := "pictures-points"
%%%

A world point is a pair of numbers of the field. Give a name to a point with `def`. The functions
{name}`PILean.Picture.Geo.circumcenter` and {name}`PILean.Picture.Geo.foot` calculate in the
field, so
their results are exact points.

```lean
namespace Triangle

/-- The vertices of the triangle. -/
def A : QPoint := (0, 0)
def B : QPoint := (6, 0)
def C : QPoint := (4, 5)

/-- The circumcenter of the triangle. -/
def O : QPoint := Geo.circumcenter A B C

/-- The foot of the altitude from `C`. -/
def F : QPoint := Geo.foot C A B

end Triangle

open Triangle in
/-- The triangle with its circumcircle and an altitude. -/
@[figure]
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    [ circle O A |>.faint,
      polygon [A, B, C],
      segment C F |>.dashed,
      rightAngle C F B,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above,
      dot F |>.label "$F$" .below,
      dot O |>.label "$O$" .right |>.faint ]
```

:::figure PictureGuide.triangle (alt := "A triangle A B C with the gray circle through its vertices and the center O of the circle. A dashed line goes from C straight down to the point F on the side A B, with the mark of a right angle at F.") (width := "70%")
A triangle with its circumcircle, the circumcenter `O`, and the altitude from `C` to its foot `F`.
:::

The element {name}`PILean.Picture.rightAngle` is a mark of a right angle. The picture has a
problem if the angle is not a right angle. {name}`PILean.Picture.problems` gives the problems of
a picture, and {name}`PILean.Picture.inexact` gives the parts that are not exact.

```lean (name := triangleChecks)
#eval triangle.problems.length
#eval triangle.inexact.length
#eval Triangle.O
```

```PILeanManual.leanResult triangleChecks
```

# Names
%%%
tag := "pictures-names"
%%%

A reference to an element is a string, the name of the element. A name is not empty, has no `.`
in it, and does not start with `#`. A reference must come after the element that it names.
In a named scope, a reference to a name
that the scope has is a reference to the element of the scope. If the scope does not have the
name, the reference is to the element with that name outside the scope. An id of an element
without a name, for example `#3`, is not a reference: give a name to an element to refer to it.

```lean
@[figure]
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
```

:::figure PictureGuide.pullback (alt := "A square of four objects: the fiber product of A and B over C at the top left, A at the top right, B at the bottom left and C at the bottom right. Arrows with the labels p1, p2, f and g go to the right and down, and a small corner mark is at the fiber product.") (width := "60%")
The pullback of `f` and `g`: the fiber product `A ×_C B` with its projections `p₁` and `p₂`.
:::

The modifier {name}`PILean.Picture.Elem.rightOf` puts the center of a node at a distance in
world units from the center of a different node. Thus the centers are on a grid, and their
positions do not change when the size of a label changes.

An arrow between two nodes stops at the borders of the nodes. The renderer calculates the two
border points. This is a convention of drawing, and the arrow stays an exact part. A border point
is such a convention only as the end of a straight line or of a bent line, or as the position of
a marker or of a label. Each other use is a calculation, and its result is not exact: the center
of an arc, a point on a circle, a control point of a curve, the corner of
{name}`PILean.Picture.Path.hvTo`, a point between two border points. Then
{name}`PILean.Picture.inexact` lists the element with the reason
{name}`PILean.Picture.Reason.derived`.

# Sizes on the Page
%%%
tag := "pictures-page"
%%%

A length on the page is a number of points. It does not change with the scale of the picture. A
position has two parts: a world point, and an offset on the page.

```lean
@[figure]
def automaton : Picture Rat where
  title := "An automaton with two states"
  elems :=
    [ state "q0" "$q_0$" |>.initial,
      state "q1" "$q_1$" |>.accepting |>.beside "q0" .right 48,
      arrow "q0" "q1" |>.bend |>.label "$a$",
      arrow "q1" "q0" |>.bend |>.label "$b$",
      loop "q0" |>.label "$b$",
      loop "q1" .right |>.label "$a$",
      fit "frame" ["q0", "q1"] (sep := 22)
        |>.dashed |>.onLayer .background ]
```

:::figure PictureGuide.automaton (alt := "Two states in circles, q0 with an incoming arrow and q1 with a double circle. Bent arrows with the labels a and b connect them, and each has a loop. A dashed frame is around the two states.") (width := "70%")
An automaton that accepts exactly the words in `a` and `b` that end with `a`.
:::

The modifier {name}`PILean.Picture.Elem.beside` puts a node 48 points from the border of a
different node. The offset of the second state is 48 points and the half widths of the two
states. {name}`PILean.Picture.plan` keeps this offset as a sum, because the widths come from the
measure of the text.

# Paths, Clips and Patterns
%%%
tag := "pictures-paths"
%%%

A path is a list of segments: lines, Bézier curves, conics, arcs and circles. Where a coordinate
is necessary and the point has no name, write `at(x, y)`. The word `at` is a reserved word of Lean.
Thus the notation cannot change the meaning of a name of yours. A small picture that you use
again is a
Lean function that gives an element.

```lean
def axes (x y : Rat) : Elem Rat :=
  scope
    [ arrow at(-1 / 2, 0) at(x, 0) |>.label "$x$" .below (pos := 1),
      arrow at(0, -1 / 2) at(0, y) |>.label "$y$" .left (pos := 1) ]

namespace Parabola

/-- The corners of the region under the parabola. -/
def O : QPoint := (0, 0)
def a : QPoint := (2, 0)
def P : QPoint := (2, 4)

/-- The arc of the parabola `y = x²` from `O` to `P`. -/
def arc : Path (Coord Rat) := Path.start O |>.quadTo at(1, 0) P

end Parabola

open Parabola in
/-- The region between the parabola and the axis. -/
@[figure]
def parabola : Picture Rat where
  title := "The area under a parabola"
  elems :=
    [ rect O P |>.hatch (deg 45) 6 |>.noStroke
        |>.clip (arc |>.lineTo a |>.close),
      axes 3 (9 / 2),
      segment a P |>.dashed,
      draw arc |>.accent 0 |>.thick,
      node "" "$y = x^2$" |>.pos at(3 / 2, 9 / 4) .southEast,
      brace O a |>.mirror |>.label "$2$" ]
```

:::figure PictureGuide.parabola (alt := "The parabola y = x² from 0 to 2 in blue, with its axes. The region below the curve is hatched up to the dashed line at x = 2, and a brace below the axis has the label 2.") (width := "60%")
The parabola `y = x²`, with the region between it and the x-axis from 0 to 2.
:::

The arc of the parabola is one quadratic curve, so it is exact. The name of the curve is a node
at a point of the curve. A label at a fraction of the length of a straight line is exact. A label
at a fraction of the length of a curve is not exact, unless the field has the point:
{name}`PILean.Picture.inexact` lists the label with the reason
{name}`PILean.Picture.Reason.length`. An angle is a fraction of a turn.
{name}`PILean.Picture.deg` changes degrees into a fraction of a turn.

# Scopes and Styles
%%%
tag := "pictures-scopes"
%%%

A scope is a group of elements with a transformation, a style and a name. The id of an element in
a named scope is the name of the scope, a `.`, and the name of the element. A rotation by a
quarter turn is exact over the rational numbers.

```lean
def petal : Elem Rat :=
  scope
    [ draw (Path.start at(0, 0) |>.quadTo at(1, 1) at(3, 0)
        |>.quadTo at(1, -1) at(0, 0) |>.close)
        |>.use "petal" |>.named "outline",
      segment at(0, 0) at(3, 0) |>.use "vein" ]

@[figure]
def rosette : Picture Rat where
  title := "Four copies of a petal"
  styles :=
    [ ("petal",
        { stroke := some (.accent 0), fill := some (.flat (.accent 0)) }),
      ("vein", { stroke := some .faint, dash := some (.dashed) }) ]
  elems :=
    [ petal |>.named "e",
      petal |>.rotate (deg 90) |>.named "n",
      petal |>.rotate (deg 180) |>.named "w"
        |>.restyle "petal"
          { stroke := some (.accent 1), fill := some (.flat (.accent 1)) },
      petal |>.rotate (deg 270) |>.named "s",
      circle at(0, 0) at(3, 0) |>.faint |>.dashed |>.onLayer .background ]
```

:::figure PictureGuide.rosette (alt := "Four petals from one center to the right, up, to the left and down, in a dashed circle. Three petals are blue, and the left one is orange. Each has a dashed line along its middle.") (width := "50%")
A petal and its images under the quarter turns about the center.
:::

```lean (name := rosetteIds)
#eval rosette.ids
```

```PILeanManual.leanResult rosetteIds
```

A rotation by a turn that the field does not have is not exact. For example, an eighth of a turn
is not exact over the rational numbers. It is exact over the field {name}`PILean.Exact.QSqrt` of
the square root of 2.

# Intersections and Regions
%%%
tag := "pictures-meets"
%%%

The coordinate {name}`PILean.Picture.Coord.meet` is an intersection of two named paths. The
picture core calculates the intersection in the field if the two paths are lines, circles and
arcs of circles. The operators `∩`, `∪` and `\` make a region from two paths.

```lean
namespace TwoDisks

/-- The centers of the disks. -/
def A : QPoint := (0, 0)
def B : QPoint := (6, 0)

/-- The disks of radius 5 about `A` and `B`. -/
def a : Path (Coord Rat) := Path.disk A 5
def b : Path (Coord Rat) := Path.disk B 5

end TwoDisks

open TwoDisks in
/-- The two disks, their intersection, and a point where their circles
meet. -/
@[figure]
def lens : Picture Rat where
  title := "The lens of two disks"
  elems :=
    [ fill (a ∩ b) |>.named "lens",
      draw a |>.named "a",
      draw b |>.named "b",
      coord "X" (.meet "a" "b"),
      segment A "X" |>.dashed,
      segment B "X" |>.dashed,
      dot A |>.label "$A$" .below,
      dot B |>.label "$B$" .below,
      dot "X" |>.label "$X$" .above ]
```

:::figure PictureGuide.lens (alt := "Two circles that overlap, with centers A and B. The lens between them is filled. Dashed lines go from A and from B to the upper point X where the circles meet.") (width := "70%")
The intersection of two disks of radius 5 whose centers `A` and `B` are 6 apart, with the point `X`
where their circles meet.
:::

The two circles have the intersections `(3, 4)` and `(3, -4)`. The order of the intersections is
the order along the first path, so `X` is the point `(3, 4)`. The picture has no part that is not
exact:

```lean (name := lensInexact)
#eval lens.inexact.length
```

```PILeanManual.leanResult lensInexact
```

If an intersection needs a square root that the field does not have, the position is not exact.
Then {name}`PILean.Picture.inexact` lists the element with the reason
{name}`PILean.Picture.Reason.root`.

# Problems
%%%
tag := "pictures-problems"
%%%

The picture core does not guess. An error that it finds in a picture is a value of the type
{name}`PILean.Picture.Problem`. A modifier that does not apply to an element, or that cannot
change what you see of it, is such an error. Examples are an arrow tip on a closed path, a dash
pattern on a text without an outline, and a change of a named style that nothing uses. A closed path
has ends for a tip, a cap or a shorter line when {name}`PILean.Picture.Elem.trim` draws only a part
of it. A style that
you give to a scope is for the elements in it that can show it: it is not an error if there is none.

An element that leaves nothing on the page is an error too: a line between two equal points, a line
that `shorten` cuts to nothing, an arrow between two nodes that overlap. A scene is different: a
thing that moves can have no length at a moment, and this is not an error. A clip can also draw a
part of a closed path, thus a cap there is an error only if no clip does. An operation on two
regions can also give nothing: the common part of two regions that are apart is empty.

Modifiers apply in the sequence in which you write them. A modifier that moves or clips an
element puts the element in a scope. A modifier of the element itself, for example
{name}`PILean.Picture.Elem.named` or {name}`PILean.Picture.Elem.label`, then applies to the
element in that scope. If you clip an element and then move it, the clip region moves with the
element. If you move an element and then clip it, the clip region does not move. The place that
{name}`PILean.Picture.Elem.placedAt` gives also moves with the transformations that you write after
it. If a name gives this place, only a translation can move it, and another transformation is an
error.

A transformation of an element moves the full element. If a name gives an end of the element, the
end moves with the element: `segment "a" "b" |>.shift (0, 5)` is the line between the two named
points, moved up by 5 units. An image turns with its element, and so does the corner of a line that
{name}`PILean.Picture.Path.hvTo` makes. A text stays upright. An arrow between two nodes stops at
the borders of the nodes, thus the nodes give its ends. You cannot move such an arrow: the
transformation is an error. In a scope that you write, a transformation changes the coordinates of
the scope, and a name keeps its position.

Some parts of an element follow its path, and others follow the page. A decoration, and a label
without a side, stay on the left of the path in its direction, also after a reflection:
{name}`PILean.Picture.Elem.mirror` puts them on the other side. The lines of a pattern, the
direction of a shading and the displacement `nudge` of a label keep their direction on the page when
the element turns.

```lean (name := pictureProblems)
def problemsOf (es : List (Elem Rat)) : List String :=
  (({ elems := es } : Picture Rat).problems).map (·.text)

#eval problemsOf [node "A" "$A$", arrow "A" "B"]
#eval problemsOf [arrow "A" "B", node "A" "$A$", node "B" "$B$"]
#eval problemsOf [node "A" "$A$", node "A" "$B$"]
#eval problemsOf [dot at(0, 0) |>.bend]
#eval problemsOf [circle at(0, 0) at(1, 0) |>.tips { head := [{}] }]
#eval problemsOf [node "A" "$A$", node "B" "$B$" |>.rightOf "A",
  arrow "A" "B" |>.shift (0, 1)]
#eval problemsOf [rightAngle at(4, 0) at(0, 0) at(4, 3)]
```

```PILeanManual.leanResult pictureProblems
```

```lean -show
end PictureGuide
```
