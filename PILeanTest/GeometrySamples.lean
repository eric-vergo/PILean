/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Euclid
import PILean.CompGeom
import PILean.Hyperbolic

/-!
# Sample pictures of constructions, of computational geometry and of the hyperbolic plane

One picture for each group of `PILean.Euclid`, `PILean.CompGeom` and `PILean.Hyperbolic`. After each
picture, a theorem says what it is: the property of the construction that the picture shows, that
the picture has no problem, and which parts are not exact. The kernel checks each theorem by
evaluation (`decide +kernel`).

## Main definitions

* `ninePoint`, `touching`, `compassBisector`, `tangentsPolar`, `radical`, `pappusChain`, `conics`,
  `loci`, `marks`, `pythagoras`, `inscribed`, `desargues`, `steiner`, `golden`, `traces`,
  `eccentricities`, `fano`, `ford`, `reflection`, `timesTable`: constructions.
* `convexHull`, `hullSum`, `delaunayVoronoi`, `emptyCircles`, `newton`, `newtonTwo`:
  computational geometry.
* `halfPlane`, `disk`, `modular`, `modularDisk`, `fareySides`: the hyperbolic plane.
* `files`: the files of all of them, by their names in `examples/`.
-/

namespace PILeanTest.GeometrySamples

open PILean PILean.Picture PILean.CompGeom PILean.Hyperbolic Geo
open PILean.Exact (QSqrt)

/-! ### Constructions -/

/-- The nine-point circle of a triangle: the middles of the sides, the feet of the altitudes, and
the middles between the vertices and the orthocenter. -/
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
      dot H,
      node "" "$H$" |>.pos (.pt H) |>.shift (-2 / 5, 1 / 2),
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above ]

/-- The nine points are on the circle; the picture has no problem and no floating part. -/
theorem ninePoint_spec :
    (∀ p ∈ ninePoints (K := Rat) (0, 0) (14, 0) (5, 12),
      (ninePointCircle (0, 0) (14, 0) (5, 12)).contains p = true) ∧
      ninePoint.problems = [] ∧ ninePoint.inexact = [] := by
  decide +kernel

/-- The incircle and the three excircles of the triangle with the sides 13, 14 and 15, the triangle
of the excenters, and the bisectors. -/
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

/-- The lines of the three sides touch the four circles; the picture has no problem and no floating
part. -/
theorem touching_spec :
    (∀ l ∈ sides (K := Rat) (0, 0) (14, 0) (5, 12),
      l.touches (incircle (0, 0) (14, 0) (5, 12)) = true ∧
      l.touches (excircle (0, 0) (14, 0) (5, 12)) = true ∧
      l.touches (excircle (14, 0) (5, 12) (0, 0)) = true ∧
      l.touches (excircle (5, 12) (0, 0) (14, 0)) = true) ∧
      touching.problems = [] ∧ touching.inexact = [] := by
  decide +kernel

/-- The perpendicular bisector of a segment by compass and straightedge. The field `ℚ(√3)` holds the
two points where the circles through the ends meet. -/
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
      dot P,
      node "" "$P$" |>.pos (.pt P) |>.shift (2 / 5, 0),
      dot Q,
      node "" "$Q$" |>.pos (.pt Q) |>.shift (2 / 5, 0) ]

/-- The line through the two points is the perpendicular bisector; the picture has no problem and no
floating part. -/
theorem compassBisector_spec :
    (∀ p ∈ [((Circ.mk (0, 0) (4, 0) : Circ (QSqrt 3)).meets (.mk (4, 0) (0, 0))).1,
        ((Circ.mk (0, 0) (4, 0) : Circ (QSqrt 3)).meets (.mk (4, 0) (0, 0))).2],
      (perpBisector (0, 0) (4, 0)).contains p = true) ∧
      compassBisector.problems = [] ∧ compassBisector.inexact = [] := by
  decide +kernel

/-- The two tangents of a circle from a point, and the polar of the point, which goes through the
points of contact. -/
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

/-- The tangents touch the circle, and the polar goes through the points of contact. -/
theorem tangentsPolar_spec :
    (let c : Circ Rat := ⟨(0, 0), (3, 0)⟩
     let (s, t) := tangents c (5, 0)
     s.touches c = true ∧ t.touches c = true ∧ (polar c (5, 0)).contains s.q = true ∧
       (polar c (5, 0)).contains t.q = true) ∧
      tangentsPolar.problems = [] ∧ tangentsPolar.inexact = [] := by
  decide +kernel

/-- Three circles, their three radical axes, and the radical center. -/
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
      dot R,
      node "" "$R$" |>.pos (.pt R) |>.shift (-2 / 5, 1 / 2) ]

/-- The radical center has one power for the three circles, and is on the third axis. -/
theorem radical_spec :
    (let c : Circ Rat := ⟨(0, 0), (3, 0)⟩
     let d : Circ Rat := ⟨(8, 0), (6, 0)⟩
     let e : Circ Rat := ⟨(3, 7), (3, 5)⟩
     let R := radicalCenter c d e
     c.power R = d.power R ∧ d.power R = e.power R ∧ (radicalAxis d e).contains R = true) ∧
      radical.problems = [] ∧ radical.inexact = [] := by
  decide +kernel

/-- The circles of a chain in the arbelos with the diameter from `(0, 0)` to `(6, 0)` and the point
`(4, 0)`: the inversion in the circle about the origin through `(6, 0)` takes the two half circles
to parallel lines, and the chain to equal circles between them. -/
def chain (n : Nat) : List (Circ Rat) :=
  let k : Circ Rat := ⟨(0, 0), (6, 0)⟩
  -- the images of the two circles are the lines `x = 6` and `x = 9`
  (List.range n).filterMap fun (i : Nat) =>
    match k.invert ⟨(15 / 2, 3 * (i : Rat)), (9, 3 * (i : Rat))⟩ with
    | .circle c => some c
    | .line _ => none

/-- The arbelos with a chain of touching circles, by an inversion. -/
def pappusChain : Picture Rat where
  title := "A chain of touching circles in the arbelos"
  elems :=
    [ semicircle (6, 0) (0, 0),
      semicircle (4, 0) (0, 0),
      segment at(0, 0) at(6, 0),
      scope ((chain 7).drop 1 |>.map fun c => c.draw |>.tint (.accent 0)),
      semicircle (6, 0) (4, 0) |>.tint (.accent 0) ]

/-- Every circle of the chain touches the two half circles and the next circle. -/
theorem pappusChain_spec :
    (∀ c ∈ chain 7, c.touches ⟨(3, 0), (0, 0)⟩ = true ∧ c.touches ⟨(2, 0), (0, 0)⟩ = true) ∧
      (∀ p ∈ (chain 7).zip ((chain 7).drop 1), p.1.touches p.2 = true) ∧
      pappusChain.problems = [] ∧ pappusChain.inexact = [] := by
  decide +kernel

/-- A parabola with its focus and directrix. For a point `P` of it, the distance to the focus `F`
and the distance to the directrix are equal, and the tangent bisects the angle. -/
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

/-- The bisector of the segment from the focus to the foot is the tangent of the conic at `P`. -/
theorem conics_spec :
    (let q := Conic.ofFocus ((0, 1) : QPoint) ⟨(-1, -1), (1, -1)⟩ 1
     q.contains (3, 9 / 4) = true ∧
       (q.tangent (3, 9 / 4)).parallel (perpBisector (0, 1) (3, -1)) = true ∧
       (perpBisector ((0, 1) : QPoint) (3, -1)).contains (3, 9 / 4) = true) ∧
      conics.problems = [] ∧ conics.inexact = [] := by
  decide +kernel

/-- The conic through five points, and a locus: the middle of a chord through a fixed point. The two
curves join exact points, and the picture says that they are illustrations. -/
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

/-- The five points are on the conic, and the two curves are the only parts that are not exact. -/
theorem loci_spec :
    (∀ p ∈ [((0, 0) : QPoint), (4, 0), (5, 2), (2, 4), (-1, 2)],
      (Conic.through ((0, 0) : QPoint) (4, 0) (5, 2) (2, 4) (-1, 2)).contains p = true) ∧
      loci.problems = [] ∧ loci.inexact.length = 2 := by
  decide +kernel

/-- The marks that the data must satisfy, on a parallelogram, and a dimension line. -/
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

/-- The marks hold: the picture has no problem. -/
theorem marks_spec :
    allParallel [(((0, 0) : QPoint), ((6, 0) : QPoint)), ((2, 3), (8, 3))] = true ∧
      sameAngles [(((6, 0) : QPoint), ((0, 0) : QPoint), ((2, 3) : QPoint)),
        ((2, 3), (8, 3), (6, 0))] = true ∧
      marks.problems = [] ∧ marks.inexact = [] := by
  decide +kernel

/-- The theorem of Pythagoras by rearrangement: four equal right triangles in a square of side
`a + b` leave the square on the hypotenuse, or the squares on the two other sides. -/
def pythagoras : Picture Rat where
  title := "The theorem of Pythagoras, by rearrangement"
  elems :=
    let tile := fun (vs : List QPoint) => (polygonOf vs |>.tint (.accent 0) : Elem Rat)
    let text := fun (s : String) (p : QPoint) => (node "" s |>.pos (.pt p) : Elem Rat)
    [ scope [
        tile [(0, 0), (4, 0), (0, 3)], tile [(4, 0), (7, 0), (7, 4)],
        tile [(7, 4), (7, 7), (3, 7)], tile [(3, 7), (0, 7), (0, 3)],
        rightAngle at(4, 0) at(0, 0) at(0, 3), rightAngle at(7, 4) at(7, 0) at(4, 0),
        rightAngle at(3, 7) at(7, 7) at(7, 4), rightAngle at(0, 3) at(0, 7) at(3, 7),
        text "$c^2$" (7 / 2, 7 / 2), text "$a$" (2, -2 / 5), text "$b$" (11 / 2, -2 / 5) ],
      scope [
        polygonOf ([(0, 0), (7, 0), (7, 7), (0, 7)] : List QPoint),
        tile [(4, 0), (7, 0), (7, 4)], tile [(4, 0), (7, 4), (4, 4)],
        tile [(0, 4), (4, 4), (4, 7)], tile [(0, 4), (4, 7), (0, 7)],
        text "$a^2$" (2, 2), text "$b^2$" (11 / 2, 11 / 2), text "$a$" (2, -2 / 5),
        text "$b$" (11 / 2, -2 / 5) ] |>.shift (9, 0) ]

/-- The quadrilateral that the four triangles leave is a square, and the areas are equal. -/
theorem pythagoras_spec :
    squareOn ((4, 0) : QPoint) (7, 4) = [(4, 0), (7, 4), (3, 7), (0, 3)] ∧
      polygonArea2 [(4, 0), (7, 4), (3, 7), (0, 3)] = 2 * (4 * 4 + 3 * 3) ∧
      pythagoras.problems = [] ∧ pythagoras.inexact = [] := by
  decide +kernel

/-- An inscribed angle is half of the central angle on the same arc: the two radii to the vertex
make two triangles with equal sides. -/
def inscribed : Picture Rat where
  title := "The inscribed angle"
  elems :=
    let O : QPoint := (0, 0)
    let c : Circ Rat := ⟨O, (5, 0)⟩
    let A : QPoint := (-4, -3)
    let B : QPoint := (24 / 5, -7 / 5)
    let C : QPoint := (7 / 5, 24 / 5)
    let D := reflectPoint C O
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

/-- The three points are on the circle, and the picture has no problem: the marked angles are
equal. -/
theorem inscribed_spec :
    (∀ p ∈ [((-4, -3) : QPoint), (24 / 5, -7 / 5), (7 / 5, 24 / 5)],
      (⟨(0, 0), (5, 0)⟩ : Circ Rat).contains p = true) ∧
      inscribed.problems = [] ∧ inscribed.inexact = [] := by
  decide +kernel

/-- Two triangles in perspective from the point `O`: the three points where corresponding sides meet
are on one line. -/
def desargues : Picture Rat where
  title := "The theorem of Desargues"
  elems :=
    let O : QPoint := (0, 0)
    let A : QPoint := (6, 1)
    let B : QPoint := (3, -1)
    let C : QPoint := (4, 3)
    let A' : QPoint := (12, 2)
    let B' : QPoint := (9, -3)
    let C' : QPoint := (6, 9 / 2)
    let P := (Line.mk A B).meet ⟨A', B'⟩
    let Q := (Line.mk B C).meet ⟨B', C'⟩
    let R := (Line.mk A C).meet ⟨A', C'⟩
    [ polygon [A, B, C] |>.tint (.accent 0) |>.accent 0,
      scope ([A', B', C'].map fun X => segment (.pt O) (.pt X)) |>.faint,
      scope ([(B, P), (B', P), (B, Q), (B', Q), (A, R), (A', R)].map fun (X, Y) =>
          segment (.pt X) (.pt Y))
        |>.faint |>.dashed,
      polygon [A', B', C'] |>.accent 1,
      (Line.mk R P).draw (1 / 16) (1 / 16) |>.thick,
      drawSites [A, B, C, A', B', C'],
      dot O |>.label "$O$" .left,
      dot P |>.label "$P$" .above, dot Q |>.label "$Q$" .above, dot R |>.label "$R$" .above ]

/-- Each pair of vertices is on a line with `O`, and the three points are on one line. -/
theorem desargues_spec :
    (∀ p ∈ [(((6, 1) : QPoint), ((12, 2) : QPoint)), ((3, -1), (9, -3)), ((4, 3), (6, 9 / 2))],
      collinear (0, 0) p.1 p.2 = true) ∧
      (let P := (Line.mk ((6, 1) : QPoint) (3, -1)).meet ⟨(12, 2), (9, -3)⟩
       let Q := (Line.mk ((3, -1) : QPoint) (4, 3)).meet ⟨(9, -3), (6, 9 / 2)⟩
       let R := (Line.mk ((6, 1) : QPoint) (4, 3)).meet ⟨(12, 2), (6, 9 / 2)⟩
       collinear P Q R = true) ∧
      desargues.problems = [] ∧ desargues.inexact = [] := by
  decide +kernel

/-- The images of six equal circles in a ring, of the circle in the ring and of the circle around
it, by the inversion in the circle about `(5, 0)` through `(1, 0)`. The first two are the inner and
the outer circle. -/
def steinerCircles : List (Circ (QSqrt 3)) :=
  let k : Circ (QSqrt 3) := ⟨(5, 0), (1, 0)⟩
  let o : QSqrt 3 × QSqrt 3 := (0, 0)
  let ring : List (Circ (QSqrt 3)) :=
    ((regularPolygon? 6 o (2, 0)).getD []).map fun c => ⟨c, midpoint o c⟩
  ((⟨o, (1, 0)⟩ :: ⟨o, (3, 0)⟩ :: ring).map k.invert).filterMap fun
    | .circle c => some c
    | .line _ => none

/-- A chain of Steiner: a closed ring of touching circles between two circles, by an inversion of a
ring of equal circles. -/
def steiner : Picture (QSqrt 3) where
  title := "A chain of Steiner"
  elems := steinerCircles.zipIdx.map fun (c, i) =>
    if i < 2 then c.draw else c.draw |>.tint (.accent 0)

/-- Each circle of the chain touches the inner circle, the outer circle and the next circle of the
ring. -/
theorem steiner_spec :
    (match steinerCircles with
      | inner :: outer :: ring => ring.length == 6 &&
          (ring.zip (ring.drop 1 ++ ring.take 1)).all fun (c, next) =>
            c.touches inner && c.touches outer && c.touches next
      | _ => false) = true ∧
      steiner.problems = [] ∧ steiner.inexact = [] := by
  decide +kernel

/-- The golden section of a segment by compass and straightedge, over `ℚ(√5)`: `BC` is half of `AB`,
the circle about `C` through `B` cuts `AC` in `D`, and the circle about `A` through `D` cuts `AB` in
`E`. -/
def golden : Picture (QSqrt 5) where
  title := "The golden section, by compass and straightedge"
  elems :=
    let A : QSqrt 5 × QSqrt 5 := (0, 0)
    let B : QSqrt 5 × QSqrt 5 := (4, 0)
    let C : QSqrt 5 × QSqrt 5 := (4, 2)
    given (do let D ← atDistance? C A 2
              let E ← goldenPoint? A B
              return (D, E)) (fun (D, E) =>
      [ polygon [A, B, C],
        rightAngleDot A B C (1 / 12),
        draw (.segs [.move (.pt B), .arc (.pt C) (.pt D) false]) |>.accent 1,
        draw (.segs [.move (.pt D), .arc (.pt A) (.pt E) false]) |>.accent 0,
        dot A |>.label "$A$" .left,
        dot B |>.label "$B$" .right,
        dot C |>.label "$C$" .right,
        dot D |>.label "$D$" .above,
        dot E |>.label "$E$" .below ]) :: []

/-- The square of `AE` is the product of `AB` and `EB`: the point divides the segment in the golden
section, and it is on the circle about `A` through `D`. -/
theorem golden_spec :
    (let A : QSqrt 5 × QSqrt 5 := (0, 0)
     match goldenPoint? A (4, 0), atDistance? (4, 2) A 2 with
      | some E, some D => E.1 * E.1 == 4 * (4 - E.1) && radiusSq A E == radiusSq A D
      | _, _ => false) = true ∧
      golden.problems = [] ∧ golden.inexact = [] := by
  decide +kernel

/-- Four constructions with a compass, each with its traces: the perpendicular bisector, the
perpendicular from a point, the bisector of an angle, and the parallel through a point. -/
def traces : Picture Rat where
  title := "Four constructions with a compass"
  elems :=
    let q : Rat → Rat → QPoint := fun x y => (x, y)
    let at' : QPoint → List (Elem Rat) → Elem Rat := fun p es => scope es |>.shift p
    [ at' (0, 0) [ segment at(0, 0) at(4, 0), perpBisectorTrace (q 0 0) (q 4 0) (1 / 2),
        (perpBisector (q 0 0) (q 4 0)).drawIn (0, -3) (4, 3) |>.accent 0,
        dot (q 0 0), dot (q 4 0) ],
      at' (6, 0) [ segment at(0, -1) at(5, -1),
        perpendicularTrace (q (5 / 2) 1) (q 0 (-1)) (q 5 (-1)) (3 / 4),
        (Line.mk (q (5 / 2) 1) (q (5 / 2) (-1))).drawIn (0, -7 / 2) (5, 2) |>.accent 0,
        dot (q (5 / 2) 1) ],
      at' (0, -9) [ segment at(0, 0) at(5, 0), segment at(0, 0) at(7 / 5, 24 / 5),
        bisectorTrace (q 5 0) (q 0 0) (q (7 / 5) (24 / 5)) (3 / 5),
        (bisector (q 5 0) (q 0 0) (q (7 / 5) (24 / 5))).drawIn (0, 0) (6, 9 / 2) |>.accent 0,
        tickedAngles [(q 5 0, q 0 0, q 4 3), (q 4 3, q 0 0, q (7 / 5) (24 / 5))],
        dot (q 0 0) ],
      at' (6, -9) [ segment at(0, 0) at(5, 0), dot (q 1 3), parallelTrace (q 1 3) (q 1 0) (q 4 0),
        (Geo.parallel (q 1 3) (q 1 0) (q 4 0)).drawIn (0, 0) (5, 4) |>.accent 0,
        dot (q 1 0), dot (q 4 0) ] ]

/-- The picture has no problem, and only the places of the strokes across the two arcs of the equal
angles are not exact. -/
theorem traces_spec : traces.problems = [] ∧ traces.inexact.length = 2 := by
  decide +kernel

/-- An ellipse, a parabola and a hyperbola with one focus and one directrix: the eccentricities are
1/2, 1 and 2. -/
def eccentricities : Picture Rat where
  title := "Three conics with one focus and one directrix"
  elems :=
    let F : QPoint := (0, 0)
    let l : Line Rat := ⟨(-3, 0), (-3, 1)⟩
    let box : Option (QPoint × QPoint) := some ((-9, -5), (6, 5))
    [ l.drawIn (-9, -5) (6, 5) |>.dashed,
      (Conic.ofFocus F l (1 / 2)).draw (-1, 0) box |>.accent 0,
      (Conic.ofFocus F l 1).draw (-3 / 2, 0) box |>.accent 1,
      (Conic.ofFocus F l 2).draw (-2, 0) box |>.accent 2,
      dot F |>.label "$F$" .right ]

/-- The vertices are on the conics, the discriminants have the signs of an ellipse, a parabola and a
hyperbola, and the three curves are the only parts that are not exact. -/
theorem eccentricities_spec :
    (let q := fun (e : Rat) => Conic.ofFocus ((0, 0) : QPoint) ⟨(-3, 0), (-3, 1)⟩ e
     (q (1 / 2)).contains (-1, 0) = true ∧ (q 1).contains (-3 / 2, 0) = true ∧
       (q 2).contains (-2, 0) = true ∧ (q (1 / 2)).disc < 0 ∧ (q 1).disc = 0 ∧ 0 < (q 2).disc) ∧
      eccentricities.problems = [] ∧ eccentricities.inexact.length = 3 := by
  decide +kernel

/-- The Fano plane: seven points and seven lines, of which one is drawn as the incircle of the
triangle. -/
def fano : Picture (QSqrt 3) where
  title := "The Fano plane"
  width := 260
  elems :=
    let A : QSqrt 3 × QSqrt 3 := (-1, 0)
    let B : QSqrt 3 × QSqrt 3 := (1, 0)
    let C : QSqrt 3 × QSqrt 3 := (0, ⟨0, 1⟩)
    let m := medialTriangle A B C
    [ (incircle A B C).draw |>.accent 0,
      polygon [A, B, C],
      (median A B C).draw, (median B C A).draw, (median C A B).draw,
      scope ([A, B, C, m.a, m.b, m.c, centroid A B C].map fun p => dot (.pt p)) ]

/-- The middles of the sides are on the circle, and the center is the centroid. -/
theorem fano_spec :
    (let A : QSqrt 3 × QSqrt 3 := (-1, 0)
     let B : QSqrt 3 × QSqrt 3 := (1, 0)
     let C : QSqrt 3 × QSqrt 3 := (0, ⟨0, 1⟩)
     (∀ p ∈ (medialTriangle A B C).toList, (incircle A B C).contains p = true) ∧
       (incircle A B C).center = centroid A B C) ∧
      fano.problems = [] ∧ fano.inexact = [] := by
  decide +kernel

/-- The circle of Ford at the fraction `x`: it touches the axis there, and its radius is
`1 / (2 q²)` for the denominator `q`. -/
def fordCircle (x : Rat) : Circ Rat :=
  ⟨(x, 1 / (2 * (x.den : Rat) * x.den)), (x, 0)⟩

/-- The circles of Ford at the fractions from 0 to 1 with denominators up to 7. -/
def ford : Picture Rat where
  title := "The circles of Ford"
  view := some ((-1 / 8, -1 / 8), (9 / 8, 1))
  elems :=
    (Modular.fareySequence 7).map (fun x => (fordCircle x).draw |>.tint (.accent (x.den - 1))) ++
      [ segment at(-1 / 8, 0) at(9 / 8, 0) ] ++
      [(0, "$0$"), (1 / 3, "$\\frac13$"), (1 / 2, "$\\frac12$"), (2 / 3, "$\\frac23$"),
        (1, "$1$")].map fun (x, s) => node "" s |>.pos (.pt (x, 0)) .north

/-- The circles at two neighbors of the Farey sequence touch. -/
theorem ford_spec :
    (∀ p ∈ (Modular.fareySequence 7).zip ((Modular.fareySequence 7).drop 1),
      (fordCircle p.1).touches (fordCircle p.2) = true) ∧
      ford.problems = [] ∧ ford.inexact = [] := by
  decide +kernel

/-- The reflection principle: a walk that reaches the level 3 and the walk reflected in that level
after the first visit. -/
def reflection : Picture Rat where
  title := "The reflection principle"
  elems :=
    let steps : List Rat := [1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1]
    let walk := (steps.foldl (fun (s : List QPoint) d => match s with
      | (x, y) :: r => (x + 1, y + d) :: (x, y) :: r
      | [] => []) [(0, 0)]).reverse
    let level : Line Rat := ⟨(0, 3), (12, 3)⟩
    let after := walk.drop 5
    [ grid (0, -1) (12, 7) (12, 8) |>.faint |>.thin,
      level.draw |>.accent 1,
      polyline (walk.map .pt) |>.thick,
      polyline (after.map fun p => .pt (level.reflect p)) |>.accent 0 |>.thick |>.dashed,
      dot at(5, 3) |>.accent 1 ]

/-- The picture has no problem and no floating part. -/
theorem reflection_spec : reflection.problems = [] ∧ reflection.inexact = [] := by
  decide +kernel

/-- The chords from `k` to `2 k` on a circle of 144 points: they touch a cardioid. The points are
calculated in floating point, since no quadratic field holds them. -/
def timesTable : Picture Float where
  title := "The table of two on a circle"
  elems :=
    let n : Nat := 144
    let p := fun (k : Nat) =>
      (Coord.pt ((rotate? ((k : Rat) / n) (0, 0) (-1, 0)).getD (0, 0)) : Coord Float)
    [ circle at(0, 0) at(-1, 0),
      scope ((List.range n).drop 1 |>.map fun (k : Nat) => segment (p k) (p (2 * k % n)))
        |>.accent 0 |>.width (2 / 5) ]

/-! ### Computational geometry -/

/-- Points in the plane. One of them is on a side of the hull, and is not a vertex. -/
def hullPoints : List Pt :=
  [(0, 1), (1, 4), (2, 2), (5 / 2, 5), (3, 1 / 2), (3, 3), (4, 3), (9 / 2, 2), (5, 5),
    (11 / 2, 9 / 2), (6, 1), (13 / 2, 7 / 2), (7, 2)]

/-- The convex hull of thirteen points. -/
def convexHull : Picture Rat where
  title := "The convex hull of a set of points"
  elems := [ drawHull hullPoints |>.tint |>.accent 0, drawSites hullPoints ]

/-- The vertices of the hull with their certificate: each is one of the points, each turn is a left
turn, and no point is outside a side. -/
theorem convexHull_spec :
    IsHull hullPoints
        [(0, 1), (3, 1 / 2), (6, 1), (7, 2), (13 / 2, 7 / 2), (5, 5), (5 / 2, 5), (1, 4)] ∧
      hull hullPoints =
        [(0, 1), (3, 1 / 2), (6, 1), (7, 2), (13 / 2, 7 / 2), (5, 5), (5 / 2, 5), (1, 4)] ∧
      convexHull.problems = [] ∧ convexHull.inexact = [] := by
  decide +kernel

/-- A triangle, a square, and the Minkowski sum. -/
def hullSum : Picture Rat where
  title := "The Minkowski sum of two polygons"
  elems :=
    let P : List Pt := [(0, 0), (3, 0), (1, 2)]
    let Q : List Pt := [(0, 0), (1, 0), (1, 1), (0, 1)]
    [ drawPolygon P |>.tint |>.accent 0 |>.shift (-5, 0),
      drawPolygon Q |>.tint (.accent 1) |>.accent 1 |>.shift (-7, 0),
      drawMinkowski P Q |>.tint .faint,
      drawPolygon P |>.accent 0 |>.dashed,
      drawSites (sums P Q),
      node "" "$P$" |>.pos at(-11 / 3, 2 / 3),
      node "" "$Q$" |>.pos at(-13 / 2, 1 / 2),
      node "" "$P + Q$" |>.pos at(5 / 2, 3 / 2) ]

/-- The certificate of the sum, and its vertices. -/
theorem hullSum_spec :
    IsHull (sums [(0, 0), (3, 0), (1, 2)] [(0, 0), (1, 0), (1, 1), (0, 1)])
        [(0, 0), (4, 0), (4, 1), (2, 3), (1, 3), (0, 1)] ∧
      minkowski [(0, 0), (3, 0), (1, 2)] [(0, 0), (1, 0), (1, 1), (0, 1)] =
        [(0, 0), (4, 0), (4, 1), (2, 3), (1, 3), (0, 1)] ∧
      hullSum.problems = [] ∧ hullSum.inexact = [] := by
  decide +kernel

/-- The points of the Delaunay triangulation and the Voronoi diagram. -/
def sites : List Pt :=
  [(1, 1), (4, 1 / 2), (7, 1), (5 / 2, 3), (5, 5 / 2), (8, 7 / 2), (1, 5), (4, 6), (13 / 2, 11 / 2)]

/-- A Delaunay triangulation on the Voronoi diagram of its points, with one cell filled. -/
def delaunayVoronoi : Picture Rat where
  title := "A Voronoi diagram and its Delaunay triangulation"
  elems :=
    [ drawVoronoi (-1, -1) (10, 7) sites (fun i => if i = 4 then some (.accent 1) else none)
        |>.faint,
      drawDelaunay sites |>.accent 0,
      drawSites sites ]

/-- The certificates of the two, which say that no point is in the circle of a triangle, and that a
point of the box is in a cell when no other point is nearer. -/
theorem delaunayVoronoi_spec :
    IsDelaunay sites (delaunay sites) ∧
      IsVoronoi (-1, -1) (10, 7) sites (voronoi (-1, -1) (10, 7) sites) ∧
      delaunayVoronoi.problems = [] ∧ delaunayVoronoi.inexact = [] := by
  decide +kernel

/-- The empty circles of the triangulation. -/
def emptyCircles : Picture Rat where
  title := "The empty circles of a Delaunay triangulation"
  elems :=
    [ drawEmptyCircles sites |>.faint,
      drawDelaunay sites |>.accent 0,
      drawSites sites ]

/-- The picture has no problem and no floating part. -/
theorem emptyCircles_spec :
    IsDelaunay sites (delaunay sites) ∧ emptyCircles.problems = [] ∧
      emptyCircles.inexact = [] := by
  decide +kernel

/-- The Newton polygon at 2 of `8 + 4 x + 6 x³ + x⁴ + 4 x⁵ + 2 x⁶`. -/
def newton : Picture Rat where
  title := "A Newton polygon at the prime 2"
  elems :=
    [ grid (0, 0) (6, 4) (6, 4) |>.faint,
      drawNewtonPolygon 2 [8, 4, 0, 6, 1, 4, 2] |>.thick,
      arrow at(0, 0) at(7, 0) |>.label "$i$" .below 1,
      arrow at(0, 0) at(0, 5) |>.label "$v_2(a_i)$" .left 1 ]

/-- The vertices of the polygon and the slopes of its sides with their lengths. -/
theorem newton_spec :
    newtonPolygon 2 [8, 4, 0, 6, 1, 4, 2] = [(0, 3), (1, 2), (4, 0), (6, 1)] ∧
      IsLowerHull (newtonPoints 2 [8, 4, 0, 6, 1, 4, 2]) [(0, 3), (1, 2), (4, 0), (6, 1)] ∧
      slopes [(0, 3), (1, 2), (4, 0), (6, 1)] = [(-1, 1), (-2 / 3, 3), (1 / 2, 2)] ∧
      newton.problems = [] ∧ newton.inexact = [] := by
  decide +kernel

/-- The Newton polytope of `1 + x³ + y² + x y + x² y³ + x⁴ y²`. -/
def newtonTwo : Picture Rat where
  title := "The Newton polytope of a polynomial in two variables"
  elems :=
    [ grid (0, 0) (5, 4) (5, 4) |>.faint,
      drawNewtonPolytope [(0, 0), (3, 0), (0, 2), (1, 1), (2, 3), (4, 2)] |>.accent 0,
      arrow at(0, 0) at(6, 0) |>.label "$x$" .below 1,
      arrow at(0, 0) at(0, 5) |>.label "$y$" .left 1 ]

/-- The vertices of the polytope. -/
theorem newtonTwo_spec :
    newtonPolytope [(0, 0), (3, 0), (0, 2), (1, 1), (2, 3), (4, 2)] =
        [(0, 0), (3, 0), (4, 2), (2, 3), (0, 2)] ∧
      newtonTwo.problems = [] ∧ newtonTwo.inexact = [] := by
  decide +kernel

/-! ### The hyperbolic plane -/

/-- Two points of the upper half-plane with the geodesic segment between them, the perpendicular
bisector, the circle about the one through the other, a geodesic, and an ideal triangle. -/
def halfPlane : Picture Rat where
  title := "The upper half-plane"
  elems :=
    let p : QPoint := (0, 1)
    let q : QPoint := (4, 4)
    [ UHP.polygon [(7, 0), (9, 0), (13, 0)] |>.tint (.accent 2),
      UHP.line (-3, 4) (0, 5) |>.faint,
      UHP.geodesic (.bisector p q) |>.accent 1,
      UHP.circle p q |>.dashed,
      UHP.segment p q |>.accent 0 |>.thick,
      UHP.axis (-6) 14,
      dot p |>.label "$p$" .left,
      dot q |>.label "$q$" .aboveRight ]

/-- The ends of the bisector on the axis: the square root is in the field. The picture has no
problem and no floating part. -/
theorem halfPlane_spec :
    (UHP.Geodesic.bisector ((0, 1) : QPoint) (4, 4)).ends? = some (-14 / 3, 2) ∧
      halfPlane.problems = [] ∧ halfPlane.inexact = [] := by
  decide +kernel

/-- The disk with an ideal hexagon, two circles about one point, and the geodesics from the point to
two vertices. -/
def disk : Picture (QSqrt 3) where
  title := "The disk"
  elems :=
    let r : QSqrt 3 → QSqrt 3 × QSqrt 3 := fun x => (x, 0)
    let c : QSqrt 3 × QSqrt 3 := (0, ⟨3 / 10, 0⟩)
    [ given (Disk.regular? 6 (r 1)) (fun vs => [Disk.polygon vs |>.tint]),
      Disk.circle c (0, ⟨1 / 2, 0⟩) |>.accent 1,
      Disk.circle c (0, 0) |>.accent 1,
      Disk.segment (r (-1)) c |>.accent 0,
      Disk.segment c (r 1) |>.accent 0,
      dot c,
      Disk.boundary ]

/-- The picture has no problem and no floating part. -/
theorem disk_spec : disk.problems = [] ∧ disk.inexact = [] := by
  decide +kernel

/-- The modular domain and its translates by the words of at most four letters, up to the height 2.
A tile goes up without an end; the view cuts it. -/
def modular : Picture (QSqrt 3) where
  title := "Translates of the modular domain"
  width := 480
  view := some ((⟨-5 / 2, 0⟩, 0), (⟨5 / 2, 0⟩, 2))
  elems :=
    [ Modular.drawTiling (Modular.translates 4) |>.thin,
      Modular.drawTile Modular.I |>.tint (.accent 0),
      UHP.axis ⟨-5 / 2, 0⟩ ⟨5 / 2, 0⟩ ]

/-- Every tile is a translate by a matrix of integers with the determinant 1, and the picture has no
problem and no floating part. -/
theorem modular_spec :
    (∀ m ∈ Modular.translates 4, Modular.det m = 1) ∧ modular.problems = [] ∧
      modular.inexact = [] := by
  decide +kernel

/-- The modular domain in the disk, with its translates by the words of at most five letters. -/
def modularDisk : Picture (QSqrt 3) where
  title := "Translates of the modular domain, in the disk"
  elems :=
    [ Modular.drawTilingDisk (Modular.translates 5) |>.thin,
      Modular.drawTilingDisk [Modular.I] |>.tint (.accent 0),
      Disk.boundary ]

/-- The picture has no problem and no floating part. -/
theorem modularDisk_spec : modularDisk.problems = [] ∧ modularDisk.inexact = [] := by
  decide +kernel

/-- The fractions between 0 and 1 with denominators up to 5, and the geodesics between neighbors. -/
def fareySides : Picture Rat where
  title := "The Farey tessellation"
  elems :=
    let ticks := (Modular.fareySequence 5).map fun x =>
      let s := if x.den = 1 then s!"{x.num}" else s!"\\frac{x.num}{x.den}"
      node "" s!"${s}$" |>.pos at(x, 0) .north
    [ scope ((Modular.fareySides 5).map fun (x, y) => Modular.farey x y),
      Modular.farey 0 1 |>.accent 0,
      UHP.axis (-1 / 8) (9 / 8) ] ++ ticks

/-- The eleven fractions, and the nineteen pairs of neighbors. Every side is between neighbors, so
the picture has no problem. -/
theorem fareySides_spec :
    Modular.fareySequence 5 =
        [0, 1 / 5, 1 / 4, 1 / 3, 2 / 5, 1 / 2, 3 / 5, 2 / 3, 3 / 4, 4 / 5, 1] ∧
      (Modular.fareySides 5).length = 19 ∧ fareySides.problems = [] ∧
      fareySides.inexact = [] := by
  decide +kernel

/-- The pictures over the rationals, by the names of their files. -/
def rational : List (String × Picture Rat) :=
  [("nine-point", ninePoint), ("touching", touching), ("tangents", tangentsPolar),
    ("radical", radical), ("chain", pappusChain), ("parabola", conics), ("loci", loci),
    ("marks", marks), ("pythagoras", pythagoras), ("inscribed", inscribed),
    ("desargues", desargues), ("traces", traces), ("eccentricities", eccentricities),
    ("ford", ford), ("reflection", reflection), ("hull", convexHull),
    ("minkowski", hullSum),
    ("delaunay", delaunayVoronoi),
    ("empty-circles", emptyCircles), ("newton", newton), ("newton-two", newtonTwo),
    ("half-plane", halfPlane), ("farey", fareySides)]

/-- The pictures over `ℚ(√3)`, by the names of their files. -/
def rootThree : List (String × Picture (QSqrt 3)) :=
  [("compass", compassBisector), ("steiner", steiner), ("fano", fano), ("disk", disk),
    ("modular", modular),
    ("modular-disk", modularDisk)]

-- the files are calculated when they are needed, not each time that the test driver starts
set_option compiler.extract_closed false in
/-- The files of all pictures, in the light and in the dark theme, by name. -/
def files (_ : Unit) : List (String × ByteArray) :=
  let of : {K : Type} → [Scalar K] → [Approx K] → String × Picture K → List (String × ByteArray) :=
    fun (name, pic) => [("", Theme.light), ("-dark", Theme.dark)].flatMap fun (suffix, theme) =>
      let d := pic.drawing { theme }
      let stem := s!"geometry-{name}{suffix}"
      [(s!"{stem}.svg", (Picture.Impl.svgOf d).toUTF8), (s!"{stem}.pdf", Picture.Impl.pdfOf d),
        (s!"{stem}.png", (d.toPng 2).toOption.getD .empty)]
  rational.flatMap of ++ rootThree.flatMap of ++ of ("golden", golden) ++
    of ("times-table", timesTable)

end PILeanTest.GeometrySamples
