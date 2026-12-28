/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILeanVersoManual
import PILeanManual.Meta
import PILeanManual.Pictures

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Constructions of Plane Geometry" =>
%%%
tag := "constructions"
%%%

```lean -show
namespace ConstructionsGuide
```

The library `PILean.Euclid` has the constructions of plane geometry: lines, circles, triangles and
conics. Each construction calculates in the field of the picture, so its result is exact. A line, a
circle or a triangle draws itself with `draw`, and all modifiers of a picture apply to it.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture PILean.Picture.Geo
open PILean.CompGeom (drawSites)
open PILean.Hyperbolic.Modular (fareySequence)
open PILean.Exact (QSqrt)
```

The second import is for `@[figure]`, which records a figure
({ref "trust-build"}[Builds, Fingerprints and Checks]). You do not need it for a picture alone.

In this chapter, the objects of a picture come first, and then the picture that draws them. Several
pictures use the same names, such as `A`. Thus the objects of each picture are in a namespace, and
the line `open … in` opens it for one declaration.

With the package `pilean-mathlib`, you can draw an `Affine.Triangle` of Mathlib with its centers
and circles ({ref "mathlib-objects-plane"}[Drawing Mathlib Objects]).

# Lines and Circles
%%%
tag := "constructions-lines"
%%%

A {name}`PILean.Picture.Geo.Line` is a line through two points. A
{name}`PILean.Picture.Geo.Circ` is a circle with a center and a point on it. The library has
these constructions, with others:

* {name}`PILean.Picture.Geo.perpendicular`, {name}`PILean.Picture.Geo.parallel`,
  {name}`PILean.Picture.Geo.perpBisector`, {name}`PILean.Picture.Geo.bisector`,
  {name}`PILean.Picture.Geo.altitude` and {name}`PILean.Picture.Geo.median` give a line.
* {name}`PILean.Picture.Geo.circumcircle`, {name}`PILean.Picture.Geo.incircle`,
  {name}`PILean.Picture.Geo.excircle`, {name}`PILean.Picture.Geo.ninePointCircle`,
  {name}`PILean.Picture.Geo.apollonius` and {name}`PILean.Picture.Geo.orthogonalCircle` give a
  circle.
* {name}`PILean.Picture.Geo.Line.meet?`, {name}`PILean.Picture.Geo.Line.foot`,
  {name}`PILean.Picture.Geo.Line.reflect` and {name}`PILean.Picture.Geo.Circ.at_` give a point.

The next picture shows the nine-point circle of a triangle.

```lean
namespace Heronian

/-- The vertices of a triangle with the sides 13, 14 and 15. -/
def A : QPoint := (0, 0)
def B : QPoint := (14, 0)
def C : QPoint := (5, 12)

/-- The orthocenter of the triangle. -/
def H : QPoint := orthocenter A B C

end Heronian
```

```lean
open Heronian in
/-- The nine-point circle of a triangle: the middles of the sides, the feet
of the altitudes, and the middles between the vertices and the orthocenter.
-/
@[figure]
def ninePoint : Picture Rat where
  title := "The nine-point circle"
  elems :=
    [ (altitude A B C).draw |>.faint,
      (altitude B C A).draw |>.faint,
      (altitude C A B).draw |>.faint,
      polygon [A, B, C],
      (ninePointCircle A B C).draw |>.accent 0,
      drawSites (medialTriangle A B C).toList,
      drawSites (orthicTriangle A B C).toList |>.stroke (.accent 1),
      drawSites (eulerTriangle A B C).toList |>.stroke (.accent 2),
      dot H,
      node "" "$H$" |>.pos (.pt H) |>.shift (-2 / 5, 1 / 2),
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above ]
```

:::figure ConstructionsGuide.ninePoint (alt := "A triangle A B C with its three altitudes, which meet at H. A blue circle goes through nine points: the middle of each side, the foot of each altitude, and the middle between H and each vertex.")
:::

The nine points are exactly on the circle. A calculation tests this for the points of the picture:

```lean (name := ninePointTest)
open Heronian in
#eval ((medialTriangle A B C).toList ++
  (orthicTriangle A B C).toList ++ (eulerTriangle A B C).toList).all
    (ninePointCircle A B C).contains
#eval (ninePoint.problems.length, ninePoint.inexact.length)
```

```PILeanManual.leanResult ninePointTest
```

# Square Roots
%%%
tag := "constructions-roots"
%%%

Some constructions have a square root in them. The incenter needs the lengths of the sides, and the
two points where two circles meet need the root of a number. The result is exact when the root is
in the field. A function whose name ends with `?` gives an option: it has no value when the field
does not hold the root. The function with the same name without `?` is for data whose result exists.
Lean tests this with a calculation when it compiles the file.

Five functions without `?` have no such test: {name}`PILean.Picture.Geo.foot`,
{name}`PILean.Picture.Geo.reflectLine`, {name}`PILean.Picture.Geo.circumcenter`,
{name}`PILean.Picture.Geo.orthocenter` and {name}`PILean.Picture.Geo.ninePointCenter`. They need no
square root, and they give a point for all data. The point has no meaning if the line goes through
two equal points, or if the three vertices are on one line. {name}`PILean.Picture.Geo.foot?`,
{name}`PILean.Picture.Geo.reflectLine?`, {name}`PILean.Picture.Geo.circumcenter?`,
{name}`PILean.Picture.Geo.orthocenter?` and {name}`PILean.Picture.Geo.ninePointCenter?` have no
value for such data. Use them for data that you did not write yourself.

The sides of the triangle of the last picture are 13, 14 and 15. Thus the centers of its incircle
and of its three excircles are rational points.

```lean
namespace Heronian

/-- The incenter of the triangle. -/
def I : QPoint := incenter A B C

/-- The three excenters of the triangle. -/
def U : QPoint := excenter A B C
def V : QPoint := excenter B C A
def W : QPoint := excenter C A B

end Heronian
```

```lean
open Heronian in
/-- The incircle and the three excircles of the triangle with the sides 13,
14 and 15, the triangle of the excenters, and the bisectors. -/
@[figure]
def touching : Picture Rat where
  title := "The four circles that touch the lines of a triangle"
  elems :=
    [ polygon [U, V, W] |>.faint |>.dashed,
      (Line.mk A U).draw |>.faint,
      (Line.mk B V).draw |>.faint,
      (Line.mk C W).draw |>.faint,
      (Line.mk A B).draw 1 1,
      (Line.mk B C).draw 1 1,
      (Line.mk C A).draw 1 1,
      (incircle A B C).draw |>.accent 0,
      (excircle A B C).draw |>.accent 1,
      (excircle B C A).draw |>.accent 1,
      (excircle C A B).draw |>.accent 1,
      dot I |>.label "$I$" .belowRight,
      dot U |>.label "$I_A$" .right,
      dot V |>.label "$I_B$" .left,
      dot W |>.label "$I_C$" .below ]
```

:::figure ConstructionsGuide.touching (alt := "The three lines of the sides of a triangle, the incircle in blue in the triangle, and the three excircles in orange outside it. The bisectors connect the vertices to the centers of the excircles, and a dashed triangle connects these centers.")
:::

The lines of the sides touch the four circles.

When the root is not in the rational numbers, use a larger field. The type
{name}`PILean.Exact.QSqrt` with the parameter 3 holds the numbers $`a + b\sqrt3` with rational
`a` and `b`.

```lean
namespace Bisector

/-- The ends of the segment. -/
def A : QSqrt 3 × QSqrt 3 := (0, 0)
def B : QSqrt 3 × QSqrt 3 := (4, 0)

/-- The two circles, each about one end through the other end. -/
def c : Circ (QSqrt 3) := ⟨A, B⟩
def d : Circ (QSqrt 3) := ⟨B, A⟩

/-- The points where the two circles meet. -/
def P : QSqrt 3 × QSqrt 3 := (c.meets d).1
def Q : QSqrt 3 × QSqrt 3 := (c.meets d).2

/-- The middle of the segment. -/
def M : QSqrt 3 × QSqrt 3 := midpoint A B

end Bisector
```

```lean
open Bisector in
/-- The perpendicular bisector of a segment by compass and straightedge. The
field `ℚ(√3)` holds the two points where the circles through the ends meet.
-/
@[figure]
def compassBisector : Picture (QSqrt 3) where
  title := "The perpendicular bisector, by compass and straightedge"
  elems :=
    [ c.draw |>.faint |>.dashed,
      d.draw |>.faint |>.dashed,
      compass A P, compass A Q, compass B P, compass B Q,
      (Line.mk P Q).draw (1 / 6) (1 / 6) |>.accent 0,
      equalLengths [(A, M), (M, B)],
      rightAngle B M P,
      dot A |>.label "$A$" .left,
      dot B |>.label "$B$" .right,
      dot M |>.label "$M$" .belowLeft,
      dot P,
      node "" "$P$" |>.pos (.pt P) |>.shift (2 / 5, 0),
      dot Q,
      node "" "$Q$" |>.pos (.pt Q) |>.shift (2 / 5, 0) ]
```

:::figure ConstructionsGuide.compassBisector (alt := "A segment A B with two dashed circles of the same radius about its ends. Short arcs show where the circles meet, at P and Q. The blue line P Q cuts the segment at its middle M, with a mark of a right angle and marks of equal lengths.")
:::

{name}`PILean.Picture.compass` draws the short arc that a compass makes about a point.

If you draw a line, a circle or a triangle of a construction that has no result, the picture has a
problem, and a picture with a problem gives no file:

```lean (name := noIncircle)
#eval ({ elems := [(incircle (0, 0) (1, 0) (0, 1)).draw] } :
  Picture Rat).problems.length
#eval (incenter? ((0, 0) : QPoint) (1, 0) (0, 1)).isSome
#eval (incenter? ((0, 0) : QSqrt 2 × QSqrt 2) (1, 0) (0, 1)).isSome
```

```PILeanManual.leanResult noIncircle
```

# Tangents and Polars
%%%
tag := "constructions-tangents"
%%%

{name}`PILean.Picture.Geo.tangents` gives the two tangents of a circle from a point. Each result
is a line from the point to the point of contact. {name}`PILean.Picture.Geo.polar` gives the
polar of the point, and {name}`PILean.Picture.Geo.pole?` gives the point again.
{name}`PILean.Picture.Geo.outerTangents` and {name}`PILean.Picture.Geo.innerTangents` give the
common tangents of two circles.

```lean
namespace Tangents

/-- The center of the circle. -/
def O : QPoint := (0, 0)

/-- The point outside the circle. -/
def P : QPoint := (5, 0)

/-- The circle of radius 3 about `O`. -/
def c : Circ Rat := ⟨O, (3, 0)⟩

/-- The two tangents of the circle from `P`. -/
def s : Line Rat := (tangents c P).1
def t : Line Rat := (tangents c P).2

end Tangents
```

```lean
open Tangents in
/-- The two tangents of a circle from a point, and the polar of the point,
which goes through the points of contact. -/
@[figure]
def tangentsPolar : Picture Rat where
  title := "Tangents from a point, and its polar"
  elems :=
    [ c.draw,
      s.draw 0 (1 / 2) |>.accent 0,
      t.draw 0 (1 / 2) |>.accent 0,
      (polar c P).drawIn (-1, -4) (3, 4) |>.accent 1,
      segment O P |>.faint,
      segment O s.q |>.faint,
      segment O t.q |>.faint,
      rightAngle O s.q P,
      rightAngle O t.q P,
      equalAngles [(s.q, P, O), (O, P, t.q)],
      dot O |>.label "$O$" .left,
      dot P |>.label "$P$" .right,
      dot s.q |>.label "$S$" .aboveRight,
      dot t.q |>.label "$T$" .belowRight ]
```

:::figure ConstructionsGuide.tangentsPolar (alt := "A circle with the center O and a point P outside it. Two blue tangents from P touch the circle at S and T, with marks of right angles between the radii and the tangents and a mark of two equal angles at P. The orange polar of P goes through S and T.")
:::

A tangent is perpendicular to the radius at its point of contact, and the polar of a point goes
through the points of contact of the tangents from this point.

# Radical Axes
%%%
tag := "constructions-radical"
%%%

The power of a point for a circle is the square of its distance to the center minus the square
of the radius. {name}`PILean.Picture.Geo.radicalAxis` gives the radical axis of two circles. Each
point of this line has equal powers for the two circles. The three axes of three circles meet in
{name}`PILean.Picture.Geo.radicalCenter`. No square root is necessary, so all results are rational.

```lean
namespace ThreeCircles

/-- Three circles, each by its center and a point on it. -/
def c : Circ Rat := ⟨(0, 0), (3, 0)⟩
def d : Circ Rat := ⟨(8, 0), (6, 0)⟩
def e : Circ Rat := ⟨(3, 7), (3, 5)⟩

/-- The radical center of the three circles. -/
def R : QPoint := radicalCenter c d e

end ThreeCircles
```

```lean
open ThreeCircles in
/-- Three circles, their three radical axes, and the radical center. -/
@[figure]
def radical : Picture Rat where
  title := "The radical center of three circles"
  elems :=
    [ (radicalAxis c d).drawIn (-3, -3) (10, 9) |>.accent 0,
      (radicalAxis d e).drawIn (-3, -3) (10, 9) |>.accent 0,
      (radicalAxis c e).drawIn (-3, -3) (10, 9) |>.accent 0,
      c.draw,
      d.draw,
      e.draw,
      dot R,
      node "" "$R$" |>.pos (.pt R) |>.shift (-2 / 5, 1 / 2) ]
```

:::figure ConstructionsGuide.radical (alt := "Three circles that do not touch, and their three radical axes in blue. The three lines meet at one point, R.")
:::

# Inversion
%%%
tag := "constructions-inversion"
%%%

{name}`PILean.Picture.Geo.invert` is the inversion of a point in a circle.
{name}`PILean.Picture.Geo.Circ.invert` gives the image of a circle, and
{name}`PILean.Picture.Geo.Line.invert` the image of a line. The first argument is the circle of the
inversion. The image can be a circle or a line, and {name}`PILean.Picture.Geo.Cline` is the type of
the two.

```lean (name := inversionKinds)
#eval (Circ.invert ⟨(0, 0), (6, 0)⟩ ⟨(3, 4), (0, 0)⟩ : Cline Rat) matches
  .line _
#eval (Line.invert ⟨(0, 0), (6, 0)⟩ ⟨(1, 1), (2, 5)⟩ : Cline Rat) matches
  .circle _
```

```PILeanManual.leanResult inversionKinds
```

Two equal inversions give the point again. The image of a circle or a line contains the images of
its points.

An inversion takes two circles that touch each other to two parallel lines. The next picture uses
this fact: it has the images of equal circles between two parallel lines.

```lean
/-- The first `n` circles: the images of equal circles in a column. -/
def chain (n : Nat) : List (Circ Rat) :=
  let k : Circ Rat := ⟨(0, 0), (6, 0)⟩
  (List.range n).filterMap fun (i : Nat) =>
    match k.invert ⟨(15 / 2, 3 * (i : Rat)), (9, 3 * (i : Rat))⟩ with
    | .circle c => some c
    | .line _ => none
```

```lean
/-- The arbelos with a chain of touching circles, by an inversion. -/
@[figure]
def pappusChain : Picture Rat where
  title := "A chain of touching circles in the arbelos"
  elems :=
    [ semicircle (6, 0) (0, 0),
      semicircle (4, 0) (0, 0),
      segment at(0, 0) at(6, 0),
      scope ((chain 7).drop 1 |>.map fun c => c.draw |>.tint (.accent 0)),
      semicircle (6, 0) (4, 0) |>.tint (.accent 0) ]
```

:::figure ConstructionsGuide.pappusChain (alt := "A large half circle with a smaller half circle in it that touches it at the left end. A chain of blue circles fills the space between them. Each circle touches the two half circles and the next circle, and the circles become smaller to the left.")
:::

Each of the seven circles touches the next one and the two half circles. Their circles have the
diameters from 0 to 6 and from 0 to 4. A calculation tests it:

```lean (name := chainTest)
#eval (chain 7).length
#eval ((chain 7).zip ((chain 7).drop 1)).all fun (c, next) =>
  c.touches next
#eval (chain 7).all fun c =>
  c.touches ⟨(3, 0), (6, 0)⟩ && c.touches ⟨(2, 0), (4, 0)⟩
```

```PILeanManual.leanResult chainTest
```

The first circle of the list is not drawn: the picture has its upper half, the third half circle of
the arbelos.

The next picture is the image of a ring of six equal circles. Each circle touches its two neighbors,
the inner circle and the outer circle.

```lean
/-- The inner circle, the outer circle, and the six circles between them. -/
def steinerCircles : List (Circ (QSqrt 3)) :=
  let k : Circ (QSqrt 3) := ⟨(5, 0), (1, 0)⟩
  let o : QSqrt 3 × QSqrt 3 := (0, 0)
  let ring : List (Circ (QSqrt 3)) :=
    ((regularPolygon? 6 o (2, 0)).getD []).map fun c => ⟨c, midpoint o c⟩
  ((⟨o, (1, 0)⟩ :: ⟨o, (3, 0)⟩ :: ring).map k.invert).filterMap fun
    | .circle c => some c
    | .line _ => none
```

```lean
/-- A chain of Steiner: a closed ring of touching circles between two
circles, by an inversion of a ring of equal circles. -/
@[figure]
def steiner : Picture (QSqrt 3) where
  title := "A chain of Steiner"
  elems := steinerCircles.zipIdx.map fun (c, i) =>
    if i < 2 then c.draw else c.draw |>.tint (.accent 0)
```

:::figure ConstructionsGuide.steiner (alt := "A small circle inside a large circle, not in its middle. Six blue circles of different sizes fill the space between them. Each one touches the two circles and its two neighbors.")
:::

```lean (name := steinerTest)
#eval match steinerCircles with
  | inner :: outer :: ring =>
    (ring.zip (ring.drop 1 ++ ring.take 1)).all fun (c, next) =>
      c.touches inner && c.touches outer && c.touches next
  | _ => false
```

```PILeanManual.leanResult steinerTest
```

# Marks That the Data Satisfy
%%%
tag := "constructions-marks"
%%%

A mark of equal lengths, equal angles, equal arcs or parallel lines is a statement about the data.
The picture tests the statement in the field. If the statement is false, the picture has a problem.
If the element with the mark, or a scope around it, is transformed, the picture tests the statement
again for the points after the transformation. The field possibly does not have the direction of a
rotation, for example one eighth of a turn over the rational numbers. A rotation that is the last
step does not change the statement, so the test is exact without it. For a rotation before a map
that is not a similarity, the picture calculates with a direction near the correct one. If the
statement is then false by more than the error, the picture has a problem. If not, the picture
cannot decide the statement, and the mark has the reason `unchecked` in
{name}`PILean.Picture.inexact`. A right angle has this reason also if one of its points is known
only on the page. In a picture over the floating-point numbers, the picture does not test a
statement.

* {name}`PILean.Picture.equalLengths` takes a list of segments. It draws the segments with the
  marks.
* {name}`PILean.Picture.equalAngles` takes a list of angles. An angle is three points, with the
  vertex in the middle. If two of the angles have a common side, as the halves of a bisected angle,
  each arc has a stroke across it. Without the strokes, the arcs would look like the mark of one
  angle.
* {name}`PILean.Picture.equalArcs` takes a list of arcs, and
  {name}`PILean.Picture.parallelMarks` a list of segments.
* {name}`PILean.Picture.rightAngle` is the mark of a right angle.

```lean
namespace Parallelogram

/-- The vertices of a parallelogram. -/
def A : QPoint := (0, 0)
def B : QPoint := (6, 0)
def C : QPoint := (8, 3)
def D : QPoint := (2, 3)

end Parallelogram
```

```lean
open Parallelogram in
/-- The marks that the data must satisfy, on a parallelogram, and a
dimension line. -/
@[figure]
def marks : Picture Rat where
  title := "Marks that the data satisfy"
  elems :=
    [ fillAngle (4, 0) A (4, 3) (1 / 4),
      parallelMarks [(A, B), (D, C)],
      parallelMarks [(A, D), (B, C)] 2,
      equalAngles [(B, A, D), (D, C, B)],
      equalAngles [(A, B, C), (C, D, A)] 2,
      segment A at(4, 3) |>.dashed,
      dimension A B "$a$" (-1 / 8),
      dot A |>.label "$A$" .left,
      dot B |>.label "$B$" .right,
      dot C |>.label "$C$" .right,
      dot D |>.label "$D$" .left ]
```

:::figure ConstructionsGuide.marks (alt := "A parallelogram A B C D. Single and double arrowheads mark the two pairs of parallel sides, and single and double arcs mark the two pairs of equal angles. A blue sector fills an angle at A between the side and a dashed line. A dimension line below the side A B has the label a.")
:::

```lean (name := falseMark)
#eval sameLengths [(((0, 0) : QPoint), ((3, 4) : QPoint)), ((0, 0), (5, 0))]
#eval sameLengths [(((0, 0) : QPoint), ((3, 4) : QPoint)), ((0, 0), (4, 0))]
```

```PILeanManual.leanResult falseMark
```

The size of a mark and its position on the segment are choices of drawing. The mark does not state
them.

Two more marks have a radius in the units of the picture. {name}`PILean.Picture.rightAngleDot`
is a quarter of a circle with a dot, and {name}`PILean.Picture.tickedAngles` marks equal angles
with strokes across the arcs. For a bisected angle, use {name}`PILean.Picture.equalAngles`. Use
{name}`PILean.Picture.tickedAngles` if the arcs must become larger with the picture. The field must
then hold the ends of the arcs.

The marks of the next picture show why an inscribed angle is half of the central angle. The radii
have equal lengths, so each of the two triangles has two equal angles.

```lean
namespace Inscribed

/-- The center of the circle. -/
def O : QPoint := (0, 0)

/-- The circle of radius 5 about `O`. -/
def c : Circ Rat := ⟨O, (5, 0)⟩

/-- Three points of the circle. -/
def A : QPoint := (-4, -3)
def B : QPoint := (24 / 5, -7 / 5)
def C : QPoint := (7 / 5, 24 / 5)

/-- The point of the circle opposite to `C`. -/
def D : QPoint := reflectPoint C O

end Inscribed
```

```lean
open Inscribed in
/-- An inscribed angle is half of the central angle on the same arc: the two
radii to the vertex make two triangles with equal sides. -/
@[figure]
def inscribed : Picture Rat where
  title := "The inscribed angle"
  elems :=
    [ c.draw,
      equalAngles [(A, C, O), (O, A, C)],
      equalAngles [(O, C, B), (C, B, O)] 2,
      polyline [.pt A, .pt C, .pt B] |>.accent 0,
      polyline [.pt A, .pt O, .pt B] |>.accent 1,
      segment C D |>.dashed |>.faint,
      dot O |>.label "$O$" .aboveRight,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .right,
      dot C |>.label "$C$" .above ]
```

:::figure ConstructionsGuide.inscribed (alt := "A circle with the center O and three points A, B and C on it. The blue angle at C and the orange angle at O are on the same arc. Single and double arcs mark the equal angles of the triangles A O C and B O C, and a dashed diameter goes through C.")
:::

# Compass and Straightedge
%%%
tag := "constructions-compass"
%%%

These functions draw the arcs of a construction. The points where the arcs meet are in the field.

* {name}`PILean.Picture.perpBisectorTrace`: the perpendicular bisector of a segment.
* {name}`PILean.Picture.perpendicularTrace`: the perpendicular from a point to a line.
* {name}`PILean.Picture.bisectorTrace`: the bisector of an angle.
* {name}`PILean.Picture.parallelTrace`: the parallel through a point.

```lean
/-- Four constructions with a compass, each with its traces: the
perpendicular bisector, the perpendicular from a point, the bisector of an
angle, and the parallel through a point. -/
@[figure]
def traces : Picture Rat where
  title := "Four constructions with a compass"
  elems :=
    let q : Rat → Rat → QPoint := fun x y => (x, y)
    let at' : QPoint → List (Elem Rat) → Elem Rat := fun p es =>
      scope es |>.shift p
    [ at' (0, 0) [ segment at(0, 0) at(4, 0),
        perpBisectorTrace (q 0 0) (q 4 0) (1 / 2),
        (perpBisector (q 0 0) (q 4 0)).drawIn (0, -3) (4, 3) |>.accent 0,
        dot (q 0 0), dot (q 4 0) ],
      at' (6, 0) [ segment at(0, -1) at(5, -1),
        perpendicularTrace (q (5 / 2) 1) (q 0 (-1)) (q 5 (-1)) (3 / 4),
        (Line.mk (q (5 / 2) 1) (q (5 / 2) (-1))).drawIn (0, -7 / 2) (5, 2)
          |>.accent 0,
        dot (q (5 / 2) 1) ],
      at' (0, -9) [ segment at(0, 0) at(5, 0),
        segment at(0, 0) at(7 / 5, 24 / 5),
        bisectorTrace (q 5 0) (q 0 0) (q (7 / 5) (24 / 5)) (3 / 5),
        (bisector (q 5 0) (q 0 0) (q (7 / 5) (24 / 5))).drawIn
          (0, 0) (6, 9 / 2) |>.accent 0,
        tickedAngles [(q 5 0, q 0 0, q 4 3),
          (q 4 3, q 0 0, q (7 / 5) (24 / 5))],
        dot (q 0 0) ],
      at' (6, -9) [ segment at(0, 0) at(5, 0), dot (q 1 3),
        parallelTrace (q 1 3) (q 1 0) (q 4 0),
        (Geo.parallel (q 1 3) (q 1 0) (q 4 0)).drawIn (0, 0) (5, 4)
          |>.accent 0,
        dot (q 1 0), dot (q 4 0) ] ]
```

:::figure ConstructionsGuide.traces (alt := "Four constructions. The bisector of a segment through the two points where arcs meet, the perpendicular from a point to a line, the bisector of an angle with a stroke across each half, and the parallel to a line through a point. The results are blue and the arcs are black.")
:::

The golden section of a segment needs $`\sqrt5`. {name}`PILean.Picture.Geo.atDistance?` gives
the point at a distance from a point on a line, and {name}`PILean.Picture.Geo.goldenPoint?`
gives the golden section. {name}`PILean.Picture.given` draws the elements for the result of a
function that gives an option.

```lean
namespace GoldenSection

/-- The vertices of a right triangle in which `BC` is half of `AB`. -/
def A : QSqrt 5 × QSqrt 5 := (0, 0)
def B : QSqrt 5 × QSqrt 5 := (4, 0)
def C : QSqrt 5 × QSqrt 5 := (4, 2)

/-- The point of `CA` at the distance 2 from `C`, if the field holds it. -/
def D? : Option (QSqrt 5 × QSqrt 5) := atDistance? C A 2

/-- The golden section of `AB`, if the field holds it. -/
def E? : Option (QSqrt 5 × QSqrt 5) := goldenPoint? A B

end GoldenSection
```

```lean
open GoldenSection in
/-- The golden section of a segment by compass and straightedge, over
`ℚ(√5)`: `BC` is half of `AB`, the circle about `C` through `B` cuts `AC` in
`D`, and the circle about `A` through `D` cuts `AB` in `E`. -/
@[figure]
def golden : Picture (QSqrt 5) where
  title := "The golden section, by compass and straightedge"
  elems :=
    given (do return (← D?, ← E?)) (fun (D, E) =>
      [ polygon [A, B, C],
        rightAngleDot A B C (1 / 12),
        draw (.segs [.move (.pt B), .arc (.pt C) (.pt D) false])
          |>.accent 1,
        draw (.segs [.move (.pt D), .arc (.pt A) (.pt E) false])
          |>.accent 0,
        dot A |>.label "$A$" .left,
        dot B |>.label "$B$" .right,
        dot C |>.label "$C$" .right,
        dot D |>.label "$D$" .above,
        dot E |>.label "$E$" .below ]) :: []
```

:::figure ConstructionsGuide.golden (alt := "A right triangle A B C in which B C is half of A B. An orange arc about C goes from B to D on the hypotenuse, and a blue arc about A goes from D to E on the side A B. The point E divides the side in the golden section.")
:::

{name}`PILean.Picture.Geo.regularPolygon?` gives a regular polygon when the field holds its
vertices. The field $`\mathbb Q(\sqrt3)` holds an equilateral triangle, a square, a hexagon and
a dodecagon. No field `QSqrt d` holds a regular pentagon with two rational vertices.

# Configurations
%%%
tag := "constructions-configurations"
%%%

The next picture shows the configuration of the theorem of Desargues, for two triangles whose
vertices are rational.

```lean
namespace Desargues

/-- The center of the perspective. -/
def O : QPoint := (0, 0)

/-- The vertices of the first triangle. -/
def A : QPoint := (6, 1)
def B : QPoint := (3, -1)
def C : QPoint := (4, 3)

/-- The vertices of the second triangle. -/
def A' : QPoint := (12, 2)
def B' : QPoint := (9, -3)
def C' : QPoint := (6, 9 / 2)

/-- The points where corresponding sides meet. -/
def P : QPoint := (Line.mk A B).meet ⟨A', B'⟩
def Q : QPoint := (Line.mk B C).meet ⟨B', C'⟩
def R : QPoint := (Line.mk A C).meet ⟨A', C'⟩

end Desargues
```

```lean
open Desargues in
/-- Two triangles in perspective from the point `O`: the three points where
corresponding sides meet are on one line. -/
@[figure]
def desargues : Picture Rat where
  title := "The theorem of Desargues"
  elems :=
    [ polygon [A, B, C] |>.tint (.accent 0) |>.accent 0,
      scope ([A', B', C'].map fun X => segment (.pt O) (.pt X)) |>.faint,
      scope ([(B, P), (B', P), (B, Q), (B', Q), (A, R), (A', R)].map
          fun (X, Y) => segment (.pt X) (.pt Y))
        |>.faint |>.dashed,
      polygon [A', B', C'] |>.accent 1,
      (Line.mk R P).draw (1 / 16) (1 / 16) |>.thick,
      drawSites [A, B, C, A', B', C'],
      dot O |>.label "$O$" .left,
      dot P |>.label "$P$" .above, dot Q |>.label "$Q$" .above,
      dot R |>.label "$R$" .above ]
```

:::figure ConstructionsGuide.desargues (alt := "Two triangles, one blue and one orange, whose corresponding vertices are on three gray lines through O. Dashed lines continue the corresponding sides, which meet in P, Q and R. A thick line goes through these three points.")
:::

```lean (name := desarguesTest)
open Desargues in
#eval collinear P Q R
```

```PILeanManual.leanResult desarguesTest
```

Polygons with rational vertices are sufficient to show a rearrangement:

```lean
namespace Pythagoras

/-- Four right triangles that leave the square on the hypotenuse. -/
def around : List (List QPoint) :=
  [[(0, 0), (4, 0), (0, 3)], [(4, 0), (7, 0), (7, 4)],
    [(7, 4), (7, 7), (3, 7)], [(3, 7), (0, 7), (0, 3)]]

/-- The same triangles, moved so that they leave the two other squares. -/
def paired : List (List QPoint) :=
  [[(4, 0), (7, 0), (7, 4)], [(4, 0), (7, 4), (4, 4)],
    [(0, 4), (4, 4), (4, 7)], [(0, 4), (4, 7), (0, 7)]]

/-- The square of side 7. -/
def square : List QPoint := [(0, 0), (7, 0), (7, 7), (0, 7)]

end Pythagoras
```

```lean
open Pythagoras in
/-- The theorem of Pythagoras by rearrangement: four equal right triangles
in a square of side `a + b` leave the square on the hypotenuse, or the
squares on the two other sides. -/
@[figure]
def pythagoras : Picture Rat where
  title := "The theorem of Pythagoras, by rearrangement"
  elems :=
    let tile := fun (vs : List QPoint) =>
      (polygonOf vs |>.tint (.accent 0) : Elem Rat)
    let text := fun (s : String) (p : QPoint) =>
      (node "" s |>.pos (.pt p) : Elem Rat)
    [ scope (around.map tile ++ [
        rightAngle at(4, 0) at(0, 0) at(0, 3),
        rightAngle at(7, 4) at(7, 0) at(4, 0),
        rightAngle at(3, 7) at(7, 7) at(7, 4),
        rightAngle at(0, 3) at(0, 7) at(3, 7),
        text "$c^2$" (7 / 2, 7 / 2),
        text "$a$" (2, -2 / 5), text "$b$" (11 / 2, -2 / 5) ]),
      scope (polygonOf square :: paired.map tile ++ [
        text "$a^2$" (2, 2), text "$b^2$" (11 / 2, 11 / 2),
        text "$a$" (2, -2 / 5), text "$b$" (11 / 2, -2 / 5) ])
        |>.shift (9, 0) ]
```

:::figure ConstructionsGuide.pythagoras (alt := "Two equal squares. In the first, four blue right triangles leave a tilted white square with the area c squared. In the second, the same triangles leave two white squares with the areas a squared and b squared.")
:::

The lines of the Fano plane are six lines and one circle:

```lean
namespace Fano

/-- The vertices of an equilateral triangle. -/
def A : QSqrt 3 × QSqrt 3 := (-1, 0)
def B : QSqrt 3 × QSqrt 3 := (1, 0)
def C : QSqrt 3 × QSqrt 3 := (0, ⟨0, 1⟩)

/-- The triangle of the middles of the sides. -/
def m : Tri (QSqrt 3) := medialTriangle A B C

/-- The seven points of the plane. -/
def points : List (QSqrt 3 × QSqrt 3) :=
  [A, B, C, m.a, m.b, m.c, centroid A B C]

end Fano
```

```lean
open Fano in
/-- The Fano plane: seven points and seven lines, of which one is drawn as
the incircle of the triangle. -/
@[figure]
def fano : Picture (QSqrt 3) where
  title := "The Fano plane"
  width := 260
  elems :=
    [ (incircle A B C).draw |>.accent 0,
      polygon [A, B, C],
      (median A B C).draw, (median B C A).draw, (median C A B).draw,
      scope (points.map fun p => dot (.pt p)) ]
```

:::figure ConstructionsGuide.fano (alt := "A triangle with its three medians and its incircle in blue. The seven points are the vertices, the middles of the sides and the center.")
:::

The circle of Ford at a fraction $`p/q` touches the axis at the fraction and has the radius
$`1/(2q^2)`. Two circles touch if their fractions are neighbors of a Farey sequence.

```lean
/-- The circle of Ford at the fraction `x`. -/
def fordCircle (x : Rat) : Circ Rat :=
  ⟨(x, 1 / (2 * (x.den : Rat) * x.den)), (x, 0)⟩
```

```lean
/-- The circles of Ford at the fractions from 0 to 1 with denominators up to
7. -/
@[figure]
def ford : Picture Rat where
  title := "The circles of Ford"
  view := some ((-1 / 8, -1 / 8), (9 / 8, 1))
  elems :=
    (fareySequence 7).map (fun x =>
        (fordCircle x).draw |>.tint (.accent (x.den - 1))) ++
      [ segment at(-1 / 8, 0) at(9 / 8, 0) ] ++
      [(0, "$0$"), (1 / 3, "$\\frac13$"), (1 / 2, "$\\frac12$"),
        (2 / 3, "$\\frac23$"), (1, "$1$")].map fun (x, s) =>
          node "" s |>.pos (.pt (x, 0)) .north
```

:::figure ConstructionsGuide.ford (alt := "Circles on a horizontal axis at the fractions from 0 to 1. The largest are at 0 and 1, the next one is at 1/2, and then there are smaller ones at 1/3 and 2/3 and at the fractions with larger denominators. Neighbors touch.")
:::

{name}`PILean.Picture.Geo.Line.reflect` reflects a point in a line. The picture shows the
reflection principle for a walk that reaches a level.

```lean
namespace Walk

/-- The steps of the walk, up and down. -/
def steps : List Rat := [1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1]

/-- The points of the walk from the origin. -/
def walk : List QPoint :=
  (steps.foldl (fun (s : List QPoint) d => match s with
    | (x, y) :: r => (x + 1, y + d) :: (x, y) :: r
    | [] => []) [(0, 0)]).reverse

/-- The level that the walk reaches. -/
def level : Line Rat := ⟨(0, 3), (12, 3)⟩

/-- The walk after its first visit to the level, reflected in it. -/
def reflected : List QPoint := (walk.drop 5).map level.reflect

end Walk
```

```lean
open Walk in
/-- The reflection principle: a walk that reaches the level 3 and the walk
reflected in that level after the first visit. -/
@[figure]
def reflection : Picture Rat where
  title := "The reflection principle"
  elems :=
    [ grid (0, -1) (12, 7) (12, 8) |>.faint |>.thin,
      level.draw |>.accent 1,
      polyline (walk.map .pt) |>.thick,
      polyline (reflected.map .pt) |>.accent 0 |>.thick |>.dashed,
      dot at(5, 3) |>.accent 1 ]
```

:::figure ConstructionsGuide.reflection (alt := "A walk of twelve steps on a grid. It reaches an orange level line after five steps. The dashed blue path is the reflection of the remaining steps in the level.")
:::

A picture over {name}`Float` has no exact points, and you can use the same constructions in it. The
chords of the next picture touch a cardioid.

```lean
namespace TimesTable

/-- The number of points on the circle. -/
def n : Nat := 144

/-- The point `k` of the circle. -/
def p (k : Nat) : Float × Float :=
  (rotate? ((k : Rat) / n) (0, 0) (-1, 0)).getD (0, 0)

/-- The chords from the point `k` to the point `2 k`. -/
def chords : List ((Float × Float) × (Float × Float)) :=
  (List.range n).drop 1 |>.map fun k => (p k, p (2 * k % n))

end TimesTable
```

```lean
open TimesTable in
/-- The chords from `k` to `2 k` on a circle of 144 points: they touch a
cardioid. The points are calculated in floating point, since no quadratic
field holds them. -/
@[figure]
def timesTable : Picture Float where
  title := "The table of two on a circle"
  elems :=
    [ circle at(0, 0) at(-1, 0),
      scope (chords.map fun (a, b) => segment (.pt a) (.pt b))
        |>.accent 0 |>.width (2 / 5) ]
```

:::figure ConstructionsGuide.timesTable (alt := "A circle with 144 points and a blue chord from each point k to the point 2k. The chords make the shape of a heart, a cardioid.")
:::

# Conics and Loci
%%%
tag := "constructions-conics"
%%%

{name}`PILean.Picture.Geo.Conic` is a conic with its equation.
{name}`PILean.Picture.Geo.Conic.through` gives the conic through five points, and
{name}`PILean.Picture.Geo.Conic.ofFocus` the conic with a focus, a directrix and an
eccentricity. {name}`PILean.Picture.Geo.parabolaPath` and
{name}`PILean.Picture.Geo.hyperbolaPath` give exact curves.

```lean
namespace Parabola

/-- The focus of the parabola. -/
def F : QPoint := (0, 1)

/-- The directrix of the parabola. -/
def l : Line Rat := ⟨(-1, -1), (1, -1)⟩

/-- A point of the parabola. -/
def P : QPoint := (3, 9 / 4)

/-- The foot of `P` on the directrix. -/
def D : QPoint := l.foot P

end Parabola
```

```lean
open Parabola in
/-- A parabola with its focus and directrix. For a point `P` of it, the
distance to the focus `F` and the distance to the directrix are equal, and
the tangent bisects the angle. -/
@[figure]
def conics : Picture Rat where
  title := "A parabola, its focus and its directrix"
  elems :=
    [ (perpBisector F D).drawIn (-1, -2) (4, 4) |>.faint,
      draw (parabolaPath F l 2) |>.accent 0 |>.thick,
      l.drawIn (-4, -2) (4, 5),
      equalLengths [(F, P), (P, D)],
      equalAngles [(F, P, foot P F D), (foot P F D, P, D)],
      segment F D |>.dashed,
      rightAngle P D at(-4, -1),
      dot F |>.label "$F$" .left,
      dot P |>.label "$P$" .right,
      dot D |>.label "$D$" .below ]
```

:::figure ConstructionsGuide.conics (alt := "A blue parabola with its focus F and its horizontal directrix. A point P of the parabola has equal distances to F and to its foot D on the directrix. The gray tangent at P halves the angle between the two segments.")
:::

{name}`PILean.Picture.Geo.Conic.draw` draws a conic from its equation and one of its points. A
parabola and a hyperbola go to infinity, so they need a box: the curve goes to the sides of the box.
The next picture shows three conics with the same focus and the same directrix.

```lean
namespace ThreeConics

/-- The focus of the three conics. -/
def F : QPoint := (0, 0)

/-- The directrix of the three conics. -/
def l : Line Rat := ⟨(-3, 0), (-3, 1)⟩

/-- The conics with the eccentricities 1/2, 1 and 2. -/
def ellipse : Conic Rat := .ofFocus F l (1 / 2)
def parabola : Conic Rat := .ofFocus F l 1
def hyperbola : Conic Rat := .ofFocus F l 2

end ThreeConics
```

```lean
open ThreeConics in
/-- An ellipse, a parabola and a hyperbola with one focus and one directrix:
the eccentricities are 1/2, 1 and 2. -/
@[figure]
def eccentricities : Picture Rat where
  title := "Three conics with one focus and one directrix"
  elems :=
    let box : Option (QPoint × QPoint) := some ((-9, -5), (6, 5))
    [ l.drawIn (-9, -5) (6, 5) |>.dashed,
      ellipse.draw (-1, 0) box |>.accent 0,
      parabola.draw (-3 / 2, 0) box |>.accent 1,
      hyperbola.draw (-2, 0) box |>.accent 2,
      dot F |>.label "$F$" .right ]
```

:::figure ConstructionsGuide.eccentricities (alt := "A blue ellipse, an orange parabola and a green hyperbola about the point F, with a dashed vertical line, their directrix, on the left.")
:::

{name}`PILean.Picture.Geo.Conic.points` gives exact points of a conic, and
{name}`PILean.Picture.locus` and {name}`PILean.Picture.locusOn` calculate exact points of a locus.
The curve between two of these points is an illustration. The picture tells you this:
{name}`PILean.Picture.inexact` lists the curve.
The line goes through the calculated points, in their order. Where a conic goes to infinity between
two points, the curve has a gap.

```lean
namespace Loci

/-- Five points, no three of them on a line. -/
def A : QPoint := (0, 0)
def B : QPoint := (4, 0)
def C : QPoint := (5, 2)
def D : QPoint := (2, 4)
def E : QPoint := (-1, 2)

/-- The conic through the five points. -/
def q : Conic Rat := .through A B C D E

/-- The fixed point of the chords. -/
def P : QPoint := (12, 2)

/-- The circle of the chords, which goes through `P`. -/
def c : Circ Rat := ⟨(9, 2), P⟩

end Loci
```

```lean
open Loci in
/-- The conic through five points, and a locus: the middle of a chord
through a fixed point. The two curves join exact points, and the picture
says that they are illustrations. -/
@[figure]
def loci : Picture Rat where
  title := "The conic through five points, and a locus"
  elems :=
    [ q.draw A |>.accent 0,
      drawSites [A, B, C, D, E],
      c.draw,
      locusOn c (midpoint P) |>.accent 1,
      segment P (c.at_ 2) |>.faint,
      dot (midpoint P (c.at_ 2)), dot (c.at_ 2), dot P ]
```

:::figure ConstructionsGuide.loci (alt := "On the left, a blue ellipse through five marked points. On the right, a black circle with a chord from a fixed point, and the orange circle of the middles of all these chords.")
:::

```lean (name := lociInexact)
#eval loci.inexact.length
```

```PILeanManual.leanResult lociInexact
```

A division by zero gives zero in Lean. Thus {name}`PILean.Picture.locus` at a pole of its function
draws a point that is not on the locus. For a function with a pole, use
{name}`PILean.Picture.locusPartial`. Its function gives an option, and the curve has a gap where the
value is `none`. Select the number of steps such that the pole is at a step.

```lean
example : Elem Rat :=
  locusPartial (fun t => if t = 0 then none else some (t, 1 / t)) (-2) 2
    (n := 16)
```

```lean -show
end ConstructionsGuide
```
