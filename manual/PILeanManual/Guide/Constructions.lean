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

#doc (Manual) "Constructions of Plane Geometry" =>
%%%
tag := "constructions"
%%%

```lean -show
namespace PILeanManual.ConstructionsGuide
open PILean PILean.Picture PILean.Picture.Geo
open PILean.CompGeom (drawSites)
open PILean.Exact (QSqrt)
```

The library `PILean.Euclid` has the constructions of plane geometry: lines, circles, triangles and
conics. Each construction calculates in the field of the picture, so its result is exact. A line, a
circle or a triangle draws itself with `draw`, and all modifiers of a picture apply to it.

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
@[figure]
def ninePoint : Picture Rat where
  title := "The nine-point circle"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (14, 0)
    let C : QPoint := (5, 12)
    let H := orthocenter A B C
    [ (altitude A B C).draw |>.faint,
      (altitude B C A).draw |>.faint,
      (altitude C A B).draw |>.faint,
      polygon [A, B, C],
      (ninePointCircle A B C).draw |>.accent 0,
      drawSites (medialTriangle A B C).toList,
      drawSites (orthicTriangle A B C).toList |>.stroke (.accent 1),
      drawSites (eulerTriangle A B C).toList |>.stroke (.accent 2),
      dot H |>.label "$H$" .right,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above ]
```

:::figure PILeanManual.ConstructionsGuide.ninePoint (alt := "A triangle A B C with its three altitudes, which meet at H. A blue circle goes through nine points: the middle of each side, the foot of each altitude, and the middle between H and each vertex.")
:::

The theorem {name}`PILean.Picture.Geo.ninePointCircle_contains` states that the nine points are
on the circle for each triangle. For one picture, the kernel of Lean calculates the statement:

```lean
theorem ninePoint_exact :
    (∀ p ∈ ninePoints (K := Rat) (0, 0) (14, 0) (5, 12),
      (ninePointCircle (0, 0) (14, 0) (5, 12)).contains p = true) ∧
      ninePoint.problems = [] ∧ ninePoint.inexact = [] := by
  decide +kernel
```

# Square Roots
%%%
tag := "constructions-roots"
%%%

Some constructions have a square root in them. The incenter needs the lengths of the sides, and the
two points where two circles meet need the root of a number. The result is exact when the root is
in the field. A function whose name ends with `?` gives an option: it has no value when the field
does not hold the root. The function with the same name without `?` takes a proof that the result
exists, and Lean finds the proof with a calculation.

The sides of the next triangle are 13, 14 and 15. Thus the centers of its four circles are rational
points.

```lean
@[figure]
def touching : Picture Rat where
  title := "The four circles that touch the lines of a triangle"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (14, 0)
    let C : QPoint := (5, 12)
    let I := incenter A B C
    let U := excenter A B C
    let V := excenter B C A
    let W := excenter C A B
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

:::figure PILeanManual.ConstructionsGuide.touching (alt := "The three lines of the sides of a triangle, the incircle in blue in the triangle, and the three excircles in orange outside it. The bisectors connect the vertices to the centers of the excircles, and a dashed triangle connects these centers.")
:::

The theorems {name}`PILean.Picture.Geo.incircle_touches` and
{name}`PILean.Picture.Geo.excircle_touches` state that the lines of the sides touch the circles.

When the root is not in the rational numbers, use a larger field. The type
{name}`PILean.Exact.QSqrt` with the parameter 3 holds the numbers $`a + b\sqrt3` with rational
`a` and `b`.

```lean
@[figure]
def compassBisector : Picture (QSqrt 3) where
  title := "The perpendicular bisector, by compass and straightedge"
  elems :=
    let A : QSqrt 3 × QSqrt 3 := (0, 0)
    let B : QSqrt 3 × QSqrt 3 := (4, 0)
    let (P, Q) := (Circ.mk A B).meets (Circ.mk B A)
    let M := midpoint A B
    [ (Circ.mk A B).draw |>.faint |>.dashed,
      (Circ.mk B A).draw |>.faint |>.dashed,
      compass A P, compass A Q, compass B P, compass B Q,
      (Line.mk P Q).draw (1 / 6) (1 / 6) |>.accent 0,
      equalLengths [(A, M), (M, B)],
      rightAngle B M P,
      dot A |>.label "$A$" .left,
      dot B |>.label "$B$" .right,
      dot M |>.label "$M$" .belowLeft,
      dot P |>.label "$P$" .right,
      dot Q |>.label "$Q$" .right ]
```

:::figure PILeanManual.ConstructionsGuide.compassBisector (alt := "A segment A B with two dashed circles of the same radius about its ends. Short arcs show where the circles meet, at P and Q. The blue line P Q cuts the segment at its middle M, with a mark of a right angle and marks of equal lengths.")
:::

{name}`PILean.Picture.compass` draws the short arc that a compass makes about a point.

If you draw a construction that has no result, the picture has a problem, and a picture with a
problem gives no file:

```lean (name := noIncircle)
#eval ({ elems := [(incircle (0, 0) (1, 0) (0, 1)).draw] } : Picture Rat).problems.length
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
@[figure]
def tangentsPolar : Picture Rat where
  title := "Tangents from a point, and its polar"
  elems :=
    let O : QPoint := (0, 0)
    let P : QPoint := (5, 0)
    let c := Circ.mk O (3, 0)
    let (s, t) := tangents c P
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

:::figure PILeanManual.ConstructionsGuide.tangentsPolar (alt := "A circle with the center O and a point P outside it. Two blue tangents from P touch the circle at S and T, with marks of right angles between the radii and the tangents and a mark of two equal angles at P. The orange polar of P goes through S and T.")
:::

{name}`PILean.Picture.Geo.tangentAt_perpendicular` states that a tangent is perpendicular to the
radius, and {name}`PILean.Picture.Geo.polar_contact` states that the polar goes through the
points of contact.

# Radical Axes
%%%
tag := "constructions-radical"
%%%

The power of a point for a circle is the square of its distance to the center minus the square
of the radius. {name}`PILean.Picture.Geo.radicalAxis` gives the line of the points that have
equal powers for two circles ({name}`PILean.Picture.Geo.radicalAxis_power`). The three axes of
three circles meet in {name}`PILean.Picture.Geo.radicalCenter`. No square root is necessary, so
all results are rational.

```lean
@[figure]
def radical : Picture Rat where
  title := "The radical center of three circles"
  elems :=
    let c : Circ Rat := ⟨(0, 0), (3, 0)⟩
    let d : Circ Rat := ⟨(8, 0), (6, 0)⟩
    let e : Circ Rat := ⟨(3, 7), (3, 5)⟩
    let R := radicalCenter c d e
    [ (radicalAxis c d).drawIn (-3, -3) (10, 9) |>.accent 0,
      (radicalAxis d e).drawIn (-3, -3) (10, 9) |>.accent 0,
      (radicalAxis c e).drawIn (-3, -3) (10, 9) |>.accent 0,
      c.draw,
      d.draw,
      e.draw,
      dot R |>.label "$R$" .right ]
```

:::figure PILeanManual.ConstructionsGuide.radical (alt := "Three circles that do not touch, and their three radical axes in blue. The three lines meet at one point, R.")
:::

# Inversion
%%%
tag := "constructions-inversion"
%%%

{name}`PILean.Picture.Geo.invert` is the inversion of a point in a circle.
{name}`PILean.Picture.Geo.Cline` is a circle or a line, and
{name}`PILean.Picture.Geo.Cline.invert` gives its image, which is also a circle or a line. The
theorem {name}`PILean.Picture.Geo.invert_invert` states that two equal inversions give the point
again.

An inversion takes two circles that touch each other to two parallel lines. The next picture uses
this fact: it has the images of equal circles between two parallel lines.

```lean
def chain (n : Nat) : List (Circ Rat) :=
  let k : Circ Rat := ⟨(0, 0), (6, 0)⟩
  (List.range n).filterMap fun (i : Nat) =>
    match Cline.invert k (.circle ⟨(15 / 2, 3 * (i : Rat)), (9, 3 * (i : Rat))⟩) with
    | .circle c => some c
    | .line _ => none
```

```lean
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

:::figure PILeanManual.ConstructionsGuide.pappusChain (alt := "A large half circle with a smaller half circle in it that touches it at the left end. A chain of blue circles fills the space between them. Each circle touches the two half circles and the next circle, and the circles become smaller to the left.")
:::

```lean
theorem chain_touches :
    ∀ p ∈ (chain 7).zip ((chain 7).drop 1), p.1.touches p.2 = true := by
  decide +kernel
```

# Marks That the Data Satisfy
%%%
tag := "constructions-marks"
%%%

A mark of equal lengths, equal angles, equal arcs or parallel lines is a statement about the data.
The picture tests the statement in the field. If the statement is false, the picture has a problem.

* {name}`PILean.Picture.equalLengths` takes a list of segments. It draws the segments with the
  marks.
* {name}`PILean.Picture.equalAngles` takes a list of angles. An angle is three points, with the
  vertex in the middle.
* {name}`PILean.Picture.equalArcs` takes a list of arcs, and
  {name}`PILean.Picture.parallelMarks` a list of segments.
* {name}`PILean.Picture.rightAngle` is the mark of a right angle.

```lean
@[figure]
def marks : Picture Rat where
  title := "Marks that the data satisfy"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let C : QPoint := (8, 3)
    let D : QPoint := (2, 3)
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

:::figure PILeanManual.ConstructionsGuide.marks (alt := "A parallelogram A B C D. Single and double arrowheads mark the two pairs of parallel sides, and single and double arcs mark the two pairs of equal angles. A blue sector fills an angle at A between the side and a dashed line. A dimension line below the side A B has the label a.")
:::

```lean (name := falseMark)
#eval sameLengths [(((0, 0) : QPoint), ((3, 4) : QPoint)), ((0, 0), (5, 0))]
#eval sameLengths [(((0, 0) : QPoint), ((3, 4) : QPoint)), ((0, 0), (4, 0))]
```

```PILeanManual.leanResult falseMark
```

The size of a mark and its position on the segment are choices of drawing. The mark does not state
them.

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
@[figure]
def conics : Picture Rat where
  title := "A parabola, its focus and its directrix"
  elems :=
    let F : QPoint := (0, 1)
    let l : Line Rat := ⟨(-1, -1), (1, -1)⟩
    let P : QPoint := (3, 9 / 4)
    let D := l.foot P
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

:::figure PILeanManual.ConstructionsGuide.conics (alt := "A blue parabola with its focus F and its horizontal directrix. A point P of the parabola has equal distances to F and to its foot D on the directrix. The gray tangent at P halves the angle between the two segments.")
:::

{name}`PILean.Picture.Geo.Conic.points` gives exact points of a conic, and
{name}`PILean.Picture.locus` and {name}`PILean.Picture.locusOn` calculate exact points of a
locus. The curve between two of these points is an illustration. The picture tells you this:
{name}`PILean.Picture.inexact` lists the curve.

```lean
@[figure]
def loci : Picture Rat where
  title := "The conic through five points, and a locus"
  elems :=
    let q := Conic.through ((0, 0) : QPoint) (4, 0) (5, 2) (2, 4) (-1, 2)
    let c : Circ Rat := ⟨(9, 2), (12, 2)⟩
    [ q.draw (0, 0) |>.accent 0,
      drawSites [(0, 0), (4, 0), (5, 2), (2, 4), (-1, 2)],
      c.draw,
      locusOn c (midpoint (12, 2)) |>.accent 1,
      segment at(12, 2) (c.at_ 2) |>.faint,
      dot (midpoint (12, 2) (c.at_ 2)), dot (c.at_ 2), dot at(12, 2) ]
```

:::figure PILeanManual.ConstructionsGuide.loci (alt := "On the left, a blue ellipse through five marked points. On the right, a black circle with a chord from a fixed point, and the orange circle of the middles of all these chords.")
:::

```lean (name := lociInexact)
#eval loci.inexact.length
```

```PILeanManual.leanResult lociInexact
```

```lean -show
end PILeanManual.ConstructionsGuide
```
