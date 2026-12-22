/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.GeometrySamples

/-!
# Checks of the constructions, of computational geometry and of the hyperbolic plane

The theorems of `PILean.Euclid`, `PILean.CompGeom` and `PILean.Hyperbolic` hold for all data. The
checks here run the definitions on many data and compare the results with a second way to the same
answer. For each certificate and for each mark that the data must satisfy, a check gives wrong data
and holds when they are refused.

## Main definitions

* `checks`: the checks, by name.
* `goldenChecks`: the files of `GeometrySamples.files` are the files in `examples/`.
* `writeFiles`: the same files in another directory, to look at them.
-/

-- the checks are calculated when they run, not each time that the test driver starts
set_option compiler.extract_closed false

namespace PILeanTest.GeometryChecks

open PILean PILean.Picture PILean.CompGeom PILean.Hyperbolic Geo
open PILean.Exact (QSqrt)

/-! ### Data -/

/-- Pseudorandom points with coordinates that are multiples of 1/2, from the seed `s`. -/
def scatter (s n : Nat) : List Pt :=
  let step := fun (x : Nat) => (x * 1103515245 + 12345) % 2147483648
  let rec go : Nat → Nat → List Pt
    | 0, _ => []
    | n + 1, x =>
      let y := step x
      let z := step y
      ((((y / 65536) % 41 : Nat) : Rat) / 2, (((z / 65536) % 31 : Nat) : Rat) / 2) :: go n z
  (go n (step s)).eraseDups

/-- The sets of points of the checks: scattered ones, a square grid, which has many points on one
circle and on one line, points on a circle, and a grid without a corner. -/
def pointSets : List (List Pt) :=
  let square := (List.range 4).flatMap fun (i : Nat) =>
    (List.range 4).map fun (j : Nat) => ((i : Rat), (j : Rat))
  let c : Circ Rat := ⟨(0, 0), (5, 0)⟩
  (List.range 12).map (fun s => scatter (s + 1) (6 + s)) ++
    [square, c.around 3, square.drop 1, (0, 0) :: c.around 2, [(0, 0), (2, 0), (1, 0), (1, 3)]]

/-- Triangles of rational points. The sides of the first four are rational. -/
def triangles : List (QPoint × QPoint × QPoint) :=
  [((0, 0), (14, 0), (5, 12)), ((0, 0), (4, 0), (0, 3)), ((1, 1), (1, 9), (7, 1)),
    ((0, 0), (21, 0), (6, 8)), ((0, 0), (5, 1), (2, 7)), ((-3, 2), (4, -1), (1 / 2, 5)),
    ((0, 0), (0, 3), (8, 1))]

/-- The triangles with rational sides. -/
def rationalTriangles : List (QPoint × QPoint × QPoint) := triangles.take 4

/-! ### Constructions -/

/-- The value of an optional point, or the origin. -/
def val (o : Option QPoint) : QPoint := o.getD (0, 0)

/-- The checks of the constructions on many data. -/
def constructionChecks (_ : Unit) : List (String × Bool) :=
  let each := fun (f : QPoint → QPoint → QPoint → Bool) => triangles.all fun (a, b, c) => f a b c
  let eachRational := fun (f : QPoint → QPoint → QPoint → Bool) =>
    rationalTriangles.all fun (a, b, c) => f a b c
  let c : Circ Rat := ⟨(1, 2), (4, 6)⟩
  let d : Circ Rat := ⟨(20, 2), (20, 5)⟩
  [("lines: the three altitudes meet in the orthocenter", each fun a b c =>
      (altitude a b c).meet? (altitude b c a) == some (orthocenter a b c) &&
        (altitude c a b).contains (orthocenter a b c)),
    ("lines: the three medians meet in the centroid", each fun a b c =>
      (median a b c).meet? (median b c a) == some (centroid a b c) &&
        (median c a b).contains (centroid a b c)),
    ("lines: the Euler line has the centroid, the circumcenter and the orthocenter",
      each fun a b c =>
        [centroid a b c, circumcenter a b c, orthocenter a b c, ninePointCenter a b c].all
          (eulerLine a b c).contains),
    ("lines: a bisector goes through the incenter, and the outer one is perpendicular",
      eachRational fun a b c => (bisector a b c).contains (val (incenter? a b c)) &&
        (bisector b c a).contains (val (incenter? a b c)) &&
        (bisector a b c).perpendicular (outerBisector a b c)),
    ("lines: a bisector gives the two sides one distance", each fun a b c =>
      (bisector a b c).ok → (Line.mk b a).distSq ((bisector a b c).at_ 1) ==
        (Line.mk b c).distSq ((bisector a b c).at_ 1)),
    ("lines: a parallel is parallel, a perpendicular is perpendicular", each fun a b c =>
      (Geo.parallel a b c).parallel ⟨b, c⟩ && (Geo.perpendicular a b c).perpendicular ⟨b, c⟩ &&
        !(Geo.parallel a b c).perpendicular ⟨b, c⟩),
    ("lines: a reflection twice is the point", each fun a b c =>
      (Line.mk b c).reflect ((Line.mk b c).reflect a) == a),
    ("lines: a line is cut at the box", (Line.mk ((0, 0) : QPoint) (1, 1)).within? (-1, -2) (4, 3)
      |>.any fun l => l.p == (-1, -1) && l.q == (3, 3)),
    ("lines: a line outside the box has no part in it",
      ((Line.mk ((0, 9) : QPoint) (1, 9)).within? (0, 0) (4, 4)).isNone),
    ("lines: the harmonic conjugate of the conjugate is the point",
      ((harmonicConjugate? ((0, 0) : QPoint) (6, 0) (4, 0)).bind fun x =>
        harmonicConjugate? (0, 0) (6, 0) x) == some (4, 0)),
    ("lines: a point at a distance", atDistance? ((0, 0) : QPoint) (3, 4) 10 == some (6, 8)),
    ("lines: no point at a distance when the length is not in the field",
      atDistance? ((0, 0) : QPoint) (1, 1) 1 == none),
    ("circles: the circumcircle, the nine-point circle", each fun a b c =>
      [a, b, c].all (circumcircle a b c).contains &&
        (ninePoints a b c).all (ninePointCircle a b c).contains),
    ("circles: four circles touch the three sides", eachRational fun a b c =>
      let l := sides a b c
      l.all fun s => s.touches (incircle a b c) && s.touches (excircle a b c) &&
        s.touches (excircle b c a) && s.touches (excircle c a b)),
    ("circles: the nine-point circle touches the incircle and the excircles",
      eachRational fun a b c => let n := ninePointCircle a b c
        n.touches (incircle a b c) && n.touches (excircle a b c) &&
          n.touches (excircle b c a) && n.touches (excircle c a b)),
    ("circles: the Feuerbach point is on the two circles", (rationalTriangles.take 4).all
      fun (a, b, c) => let f := val (feuerbach? a b c)
        (ninePointCircle a b c).contains f && (incircle a b c).contains f),
    ("circles: the tangents of a point touch the circle", let (s, t) := tangents c (14, 2)
      s.ok && t.ok && s.q != t.q && [s, t].all fun l => l.touches c && l.contains (14, 2)),
    ("circles: the tangents of (5, 0) and the circle of radius 3",
      let (s, t) := tangents (⟨(0, 0), (3, 0)⟩ : Circ Rat) (5, 0)
      s.q == (9 / 5, 12 / 5) && t.q == (9 / 5, -12 / 5) ||
        s.q == (9 / 5, -12 / 5) && t.q == (9 / 5, 12 / 5)),
    ("circles: a tangent without a result when the root is not in the field",
      !(tangents (⟨(0, 0), (1, 0)⟩ : Circ Rat) (2, 0)).1.ok),
    ("circles: the common tangents touch the two circles",
      let c : Circ Rat := ⟨(0, 0), (4, 0)⟩
      let d : Circ Rat := ⟨(5, 0), (6, 0)⟩
      let (s, t) := outerTangents c d
      [s, t].all fun l => l.ok && l.touches c && l.touches d),
    ("circles: the inner tangents touch the two circles",
      let c : Circ Rat := ⟨(0, 0), (1, 0)⟩
      let d : Circ Rat := ⟨(5, 0), (7, 0)⟩
      let (s, t) := innerTangents c d
      [s, t].all fun l => l.ok && l.touches c && l.touches d),
    ("circles: the pole of the polar is the point",
      pole? c (polar c (7, 1)) == some (7, 1)),
    ("circles: the radical axis has equal powers, and is perpendicular to the centers",
      [0, 1, -5 / 3].all fun (t : Rat) => let x := (radicalAxis c d).at_ t
        c.power x == d.power x && (radicalAxis c d).perpendicular ⟨c.center, d.center⟩),
    ("circles: no radical center for three centers on a line",
      radicalCenter? c d ⟨(-20, 2), (-19, 2)⟩ == none),
    ("circles: a circle around a point is orthogonal",
      (orthogonalCircle c (9, 3) (2, 11)).orthogonal c),
    ("circles: Apollonius",
      let k := apollonius ((0, 0) : QPoint) (6, 0) 2
      (k.around 3).all fun x => radiusSq (0, 0) x == 4 * radiusSq (6, 0) x),
    ("circles: exact points once around",
      let ps := c.around 5
      ps.length == 20 && ps.all c.contains && ps.eraseDups.length == 20),
    ("circles: the meets are on the two circles",
      match (⟨(0, 0), (5, 0)⟩ : Circ Rat).meets? ⟨(6, 0), (11, 0)⟩ with
      | some (p, q) => p != q && [p, q].all fun x => x == (3, 4) || x == (3, -4)
      | none => false),
    ("inversion: twice is the point, and circles go to circles or lines",
      let k : Circ Rat := ⟨(0, 0), (6, 0)⟩
      let e : Circ Rat := ⟨(3, 1), (5, 1)⟩
      let through : Circ Rat := ⟨(3, 4), (0, 0)⟩
      (e.around 3).all (fun x => Geo.invert k (Geo.invert k x) == x &&
        (Cline.invert k (.circle e)).contains (Geo.invert k x)) &&
        (match Cline.invert k (.circle through) with
          | .line l => (through.around 3).all fun x => x == (0, 0) || l.contains (Geo.invert k x)
          | .circle _ => false) &&
        (match Cline.invert k (.line ⟨(1, 1), (2, 5)⟩) with
          | .circle c => c.contains (0, 0)
          | .line _ => false)),
    ("centers: cevians through the points of contact meet in the Gergonne point",
      eachRational fun a b c => match intouchTriangle? a b c with
        | some t => (Line.mk a t.a).contains (val (gergonne? a b c)) &&
            (Line.mk b t.b).contains (val (gergonne? a b c))
        | none => false),
    ("centers: cevians to the extouch points meet in the Nagel point",
      eachRational fun a b c => match extouchTriangle? a b c with
        | some t => (Line.mk a t.a).contains (val (nagel? a b c)) &&
            (Line.mk b t.b).contains (val (nagel? a b c))
        | none => false),
    ("centers: the Spieker point is the incenter of the medial triangle",
      eachRational fun a b c => let t := medialTriangle a b c
        spieker? a b c == incenter? t.a t.b t.c),
    ("centers: no incenter over the rationals when a side is not rational",
      incenter? ((0, 0) : QPoint) (1, 0) (0, 1) == none),
    ("polygons: a hexagon over ℚ(√3) has equal sides",
      match regularPolygon? 6 ((0, 0) : QSqrt 3 × QSqrt 3) (1, 0) with
      | some vs => vs.length == 6 && sameLengths ((vs.zip (vs.drop 1)))
      | none => false),
    ("polygons: no hexagon over the rationals",
      (regularPolygon? 6 ((0, 0) : QPoint) (1, 0)).isNone),
    ("polygons: an equilateral triangle over ℚ(√3)",
      match equilateral? ((0, 0) : QSqrt 3 × QSqrt 3) (2, 0) with
      | some p => sameLengths [((0, 0), (2, 0)), ((2, 0), p), (p, (0, 0))]
      | none => false),
    ("conics: five points", let ps : List QPoint := [(0, 0), (4, 0), (5, 2), (2, 4), (-1, 2)]
      let q := Conic.through (0, 0) (4, 0) (5, 2) (2, 4) (-1, 2)
      q.ok && ps.all q.contains && !q.contains (1, 1) &&
        (q.points (0, 0) 5).all fun o => o.all q.contains),
    ("conics: a circle is a conic", (c.around 3).all (Conic.ofCirc c).contains)]

/-! ### Marks that the data do not satisfy -/

/-- The picture with the element `e` has a problem that names `what`. -/
def refused {K : Type} [Scalar K] (e : Elem K) (what : String) : Bool :=
  let p : Picture K := { elems := [e] }
  p.problems.any fun q => ((toString (repr q)).splitOn what).length > 1

/-- The picture with the element `e` has no problem. -/
def accepted {K : Type} [Scalar K] (e : Elem K) : Bool :=
  let p : Picture K := { elems := [e] }
  p.problems.isEmpty

/-- Each mark is accepted on data that have the property, and refused on data that do not. -/
def markChecks (_ : Unit) : List (String × Bool) :=
  let q : Rat → Rat → QPoint := fun x y => (x, y)
  [("marks: equal lengths", accepted (equalLengths [(q 0 0, q 3 4), (q 0 0, q 5 0)]) &&
      refused (equalLengths [(q 0 0, q 3 4), (q 0 0, q 4 0)]) "misused"),
    ("marks: equal angles", accepted (equalAngles [(q 1 0, q 0 0, q 1 1), (q 1 1, q 0 0, q 0 1)]) &&
      refused (equalAngles [(q 1 0, q 0 0, q 1 1), (q 1 1, q 0 0, q (-1) 1)]) "misused"),
    ("marks: an angle and its supplement are not equal",
      !sameAngles [(q 1 0, q 0 0, q 1 1), (q (-1) 0, q 0 0, q 1 1)]),
    ("marks: parallel lines", accepted (parallelMarks [(q 0 0, q 1 2), (q 3 0, q 5 4)]) &&
      refused (parallelMarks [(q 0 0, q 1 2), (q 3 0, q 5 5)]) "misused"),
    ("marks: equal arcs", let c : Circ Rat := ⟨(0, 0), (1, 0)⟩
      accepted (equalArcs [(q 0 0, q 1 0, c.at_ (1 / 2)),
          (q 0 0, c.at_ (1 / 2), q (-7 / 25) (24 / 25))]) &&
        refused (equalArcs [(q 0 0, q 1 0, q 0 1), (q 0 0, q 1 0, c.at_ (1 / 2))]) "misused"),
    ("marks: a sector with two radii", accepted (sector (q 0 0) (q 5 0) (q 3 4)) &&
      refused (sector (q 0 0) (q 5 0) (q 3 3)) "misused"),
    ("marks: a right angle of the core on a constructed foot",
      accepted (rightAngle (.pt (q 0 0)) (.pt ((Line.mk (q 0 0) (q 4 1)).foot (q 1 5)))
          (.pt (q 1 5))) &&
        !accepted (rightAngle at(0, 0) at(1, 0) at(2, 2) : Elem Rat)),
    ("marks: a right angle with a dot", accepted (rightAngleDot (q 2 1) (q 0 0) (q (-1) 2)) &&
      accepted (rightAngleDot (q (-1) 2) (q 0 0) (q 2 1)) &&
      refused (rightAngleDot (q 2 1) (q 0 0) (q 0 3)) "misused"),
    ("marks: angles with strokes",
      accepted (tickedAngles [(q 5 0, q 0 0, q 4 3), (q 4 3, q 0 0, q 7 24)]) &&
        refused (tickedAngles [(q 5 0, q 0 0, q 4 3), (q 4 3, q 0 0, q 0 1)]) "misused" &&
        refused (tickedAngles [(q 1 0, q 0 0, q 1 1)]) "misused"),
    ("traces: the arcs of the four constructions",
      let same := fun (x y : Elem Rat) => toString (repr x) == toString (repr y)
      same (perpBisectorTrace (q 0 0) (q 4 0) (1 / 2)) (scope [compass (q 0 0) (q 2 2),
        compass (q 4 0) (q 2 2), compass (q 0 0) (q 2 (-2)), compass (q 4 0) (q 2 (-2))]) &&
      same (perpendicularTrace (q 1 2) (q 0 0) (q 4 0)) (scope [compass (q 1 2) (q 0 0),
        compass (q 1 2) (q 2 0), compass (q 0 0) (q 1 (-2)), compass (q 2 0) (q 1 (-2))]) &&
      same (bisectorTrace (q 5 0) (q 0 0) (q 3 4) (2 / 5)) (scope [compass (q 0 0) (q 2 0),
        compass (q 0 0) (q (6 / 5) (8 / 5)), compass (q 2 0) (q (16 / 5) (8 / 5)),
        compass (q (6 / 5) (8 / 5)) (q (16 / 5) (8 / 5))]) &&
      same (parallelTrace (q 1 3) (q 1 0) (q 4 0)) (scope [compass (q 1 3) (q 4 3),
        compass (q 4 0) (q 4 3)])),
    ("traces: a point of a line has no perpendicular trace",
      accepted (perpendicularTrace (q 1 1) (q 0 0) (q 1 0)) &&
        refused (perpendicularTrace (q 1 0) (q 0 0) (q 2 0)) "misused"),
    ("traces: the two arcs of a bisector meet on it",
      accepted (bisectorTrace (q 5 0) (q 0 0) (q 3 4)) &&
        refused (bisectorTrace (q 1 0) (q 0 0) (q 1 1)) "misused"),
    ("drawing: a line through one point", refused (Line.mk (q 1 1) (q 1 1)).draw "misused"),
    ("drawing: the circle through three points of a line",
      refused (circumcircle (q 0 0) (q 1 1) (q 2 2)).draw "misused"),
    ("drawing: an incircle that is not in the field",
      refused (incircle (q 0 0) (q 1 0) (q 0 1)).draw "misused"),
    ("drawing: the same incircle over ℚ(√2)",
      accepted (incircle (K := QSqrt 2) (0, 0) (1, 0) (0, 1)).draw),
    ("drawing: a construction without a result", refused (given (none : Option QPoint)
      fun p => [dot (.pt p)]) "misused"),
    ("drawing: a locus says that its curve is not exact",
      ({ elems := [locusOn ⟨q 0 0, q 1 0⟩ id] } : Picture Rat).inexact.length == 1)]

/-! ### Computational geometry -/

/-- The orientation of a list of points turned the other way. -/
def flip (vs : List Pt) : List Pt := vs.reverse

/-- The checks of the algorithms on all sets of points, and of the certificates on wrong data. -/
def certificateChecks (_ : Unit) : List (String × Bool) :=
  let box : Pt × Pt := ((-10, -10), (40, 40))
  let sq : List Pt := [(0, 0), (2, 0), (2, 2), (0, 2)]
  let kite : List Pt := [(0, 0), (4, 0), (5, 3), (1, 3)]
  let sum := fun (l : List Rat) => l.foldl (· + ·) 0
  [("hull: the certificate holds on every set",
      pointSets.all fun ps => decide (IsHull ps (hull ps))),
    ("hull: a missing vertex is refused",
      pointSets.all fun ps => !decide (IsHull ps ((hull ps).drop 1))),
    ("hull: a clockwise polygon is refused",
      pointSets.all fun ps => !decide (IsHull ps (flip (hull ps)))),
    ("hull: a vertex that is not a point of the set is refused",
      !decide (IsHull sq [(0, 0), (3, 0), (2, 2), (0, 2)])),
    ("hull: a point in the middle of a side is refused",
      !decide (IsHull ((1, 0) :: sq) [(0, 0), (1, 0), (2, 0), (2, 2), (0, 2)])),
    ("hull: a star polygon is refused",
      let c : Circ Rat := ⟨(0, 0), (5, 0)⟩
      let ps := [c.at_ 0, c.at_ (1 / 2), c.at_ 2, c.at_ (-2), c.at_ (-1 / 2)]
      decide (IsHull ps (hull ps)) &&
        !decide (IsHull ps [ps[0]!, ps[2]!, ps[4]!, ps[1]!, ps[3]!])),
    ("Minkowski: the certificate holds, and the mixed areas are not negative",
      ((pointSets.take 8).zip ((pointSets.take 8).drop 1)).all fun (ps, qs) =>
        let s := minkowski ps qs
        decide (IsHull (sums ps qs) s) &&
          polygonArea2 (hull ps) + polygonArea2 (hull qs) ≤ polygonArea2 s),
    ("Minkowski: twice a polygon is the polygon scaled by two", pointSets.all fun ps =>
      minkowski ps ps == (hull ps).map fun p => (2 * p.1, 2 * p.2)),
    ("Delaunay: the certificate holds on every set",
      pointSets.all fun ps => decide (IsDelaunay ps (delaunay ps))),
    ("Delaunay: the triangles cover the hull", pointSets.all fun ps =>
      sum ((delaunay ps).map Triangle.area) == polygonArea2 (hull ps)),
    ("Delaunay: the number of triangles", pointSets.all fun ps =>
      -- 2 n - 2 - b, where b counts the points on the boundary
      let onSide := fun p => (edges (hull ps)).any fun (v, w) => area2 v w p == 0
      (delaunay ps).length + 2 + (ps.filter onSide).length == 2 * ps.length),
    ("Delaunay: the other diagonal is refused",
      decide (IsDelaunay kite (delaunay kite)) &&
        (([[⟨(0, 0), (4, 0), (5, 3)⟩, ⟨(0, 0), (5, 3), (1, 3)⟩],
          [⟨(0, 0), (4, 0), (1, 3)⟩, ⟨(4, 0), (5, 3), (1, 3)⟩]] : List (List Triangle)).filter
            fun ts => decide (IsDelaunay kite ts)).length == 1),
    ("Delaunay: a missing triangle is refused",
      pointSets.all fun ps => !decide (IsDelaunay ps ((delaunay ps).drop 1))),
    ("Delaunay: a triangle twice is refused",
      pointSets.all fun ps => !decide (IsDelaunay ps ((delaunay ps).take 1 ++ delaunay ps))),
    ("Voronoi: the certificate holds on every set", (pointSets.drop 4).all fun ps =>
      decide (IsVoronoi box.1 box.2 ps (voronoi box.1 box.2 ps))),
    ("Voronoi: the cells cover the box", pointSets.all fun ps =>
      sum ((voronoi box.1 box.2 ps).map fun c => polygonArea2 c.2) == 2 * 50 * 50),
    ("Voronoi: the corners in the box are the centers of the empty circles",
      (pointSets.take 12).all fun ps =>
        let centers := (delaunay ps).map fun t => circumcenter t.a t.b t.c
        let inside := fun (p : Pt) => -10 < p.1 && p.1 < 40 && -10 < p.2 && p.2 < 40
        let corners := (voronoi box.1 box.2 ps).flatMap Prod.snd |>.filter inside
        (centers.filter inside).all corners.contains && corners.all centers.contains),
    ("Voronoi: two cells exchanged are refused",
      let ps := scatter 3 7
      match voronoi box.1 box.2 ps with
      | (p, v) :: (q, w) :: rest => !decide (IsVoronoi box.1 box.2 ps ((p, w) :: (q, v) :: rest))
      | _ => false),
    ("Voronoi: a missing cell is refused",
      let ps := scatter 3 7
      !decide (IsVoronoi box.1 box.2 ps ((voronoi box.1 box.2 ps).drop 1)))]

/-- The exponents of the product of two polynomials in two variables, with positive coefficients. -/
def productExponents (p q : List (Nat × Nat)) : List (Nat × Nat) :=
  (p.flatMap fun a => q.map fun b => (a.1 + b.1, a.2 + b.2)).eraseDups

/-- The coefficients of the product of two polynomials, from the constant term. -/
def mulPoly (p q : List Rat) : List Rat :=
  (List.range (p.length + q.length - 1)).map fun k =>
    (List.range (k + 1)).foldl (fun s i => s + p.getD i 0 * q.getD (k - i) 0) 0

/-- The checks of Newton polytopes and polygons. -/
def newtonChecks (_ : Unit) : List (String × Bool) :=
  let p : List (Nat × Nat) := [(0, 0), (3, 0), (1, 1), (0, 2)]
  let q : List (Nat × Nat) := [(1, 0), (0, 1), (2, 3), (1, 1)]
  -- polynomials from their roots, so the valuations of the roots are known
  let roots : List (List Rat) := [[2, 4, 3, 1 / 2], [8, 8, 1, 6], [1 / 4, 1 / 4, 3], [5, 7, 16]]
  let ofRoots := fun (rs : List Rat) => rs.foldl (fun f r => mulPoly f [-r, 1]) [1]
  [("Newton: the polytope of a product is the sum of the polytopes",
      newtonPolytope (productExponents p q) == minkowski (newtonPolytope p) (newtonPolytope q)),
    ("Newton: valuations", valuation 2 12 == 2 && valuation 2 (3 / 8) == -3 &&
      valuation 3 18 == 2 && valuation 5 7 == 0),
    ("Newton: the lower hull is certified", roots.all fun rs => [2, 3, 5].all fun ℓ =>
      let pts := newtonPoints ℓ (ofRoots rs)
      decide (IsLowerHull pts (newtonPolygon ℓ (ofRoots rs)))),
    ("Newton: the slopes are the valuations of the roots with the other sign",
      roots.all fun rs => [2, 3, 5].all fun ℓ =>
        (slopes (newtonPolygon ℓ (ofRoots rs))).all fun (m, len) =>
          ((rs.filter fun r => (valuation ℓ r : Rat) == -m).length : Rat) == len),
    ("Newton: a hull above a point is refused",
      !decide (IsLowerHull [(0, 2), (1, 0), (2, 2)] [(0, 2), (2, 2)])),
    ("Newton: a hull that ends early is refused",
      !decide (IsLowerHull [(0, 2), (1, 0), (2, 2)] [(0, 2), (1, 0)]))]

/-! ### The hyperbolic plane -/

/-- The checks of the two models and of the modular group. -/
def hyperbolicChecks (_ : Unit) : List (String × Bool) :=
  let zs : List QPoint := [(0, 1), (3, 2), (-1 / 2, 5), (4, 1 / 3), (0, 7)]
  let pairs := zs.flatMap fun z => (zs.filter (· != z)).map fun w => (z, w)
  let ms := Modular.translates 4
  let m : Mob Rat := ⟨2, 1, 3, 2⟩
  let r : Rat → Rat → QSqrt 3 × QSqrt 3 := fun x y => (Scalar.ofRat x, Scalar.ofRat y)
  [("half-plane: a geodesic has its two points, and a map takes it to the geodesic of the images",
      pairs.all fun (z, w) => let g := UHP.Geodesic.through z w
        g.contains z && g.contains w && (g.act m).contains (m.act z) &&
          (g.act m).contains (m.act w)),
    ("half-plane: a map keeps distances",
      pairs.all fun (z, w) => UHP.cosh (m.act z) (m.act w) == UHP.cosh z w),
    ("half-plane: a circle has points at one distance",
      pairs.all fun (z, w) => ((UHP.circleOf z w).around 2).all fun x =>
        UHP.cosh z x == UHP.cosh z w),
    ("disk: there and back", zs.all fun z => Disk.toUHP (Disk.toDisk z) == z),
    ("disk: the map keeps distances, geodesics and circles", pairs.all fun (z, w) =>
      Disk.cosh (Disk.toDisk z) (Disk.toDisk w) == UHP.cosh z w &&
        ((UHP.circleOf z w).around 2).all fun x =>
          (Disk.circleOf (Disk.toDisk z) (Disk.toDisk w)).contains (Disk.toDisk x)),
    ("modular: words", Modular.ofWord "TS" == Modular.mul Modular.T Modular.S &&
      Modular.normalize (Modular.ofWord "SS") == Modular.I &&
      Modular.normalize (Modular.ofWord "STSTST") == Modular.I),
    ("modular: the translates are different and have the determinant 1",
      ms.all (fun m => Modular.det m == 1) && ms.eraseDups.length == ms.length),
    ("modular: a tile of a matrix with another determinant is refused",
      refused (Modular.drawTile ⟨2, 0, 0, 1⟩) "misused"),
    ("Farey: neighbors and not neighbors", accepted (Modular.farey (K := Rat) (1 / 3) (1 / 2)) &&
      refused (Modular.farey (K := Rat) (1 / 3) (2 / 3)) "misused"),
    ("half-plane: a point below the axis is refused",
      refused (UHP.segment ((0, 1) : QPoint) (1, -1)) "misused" &&
        accepted (UHP.segment ((0, 1) : QPoint) (1, 0)) &&
        refused (UHP.circle ((0, 1) : QPoint) (1, 0)) "misused" &&
        accepted (UHP.segment ((0, 1) : QPoint) (1, 1))),
    ("half-plane: a vertex of a polygon can be on the axis, not below it",
      accepted (UHP.polygon [((0, 0) : QPoint), (1, 0), (3, 0)]) &&
        accepted (UHP.cusp [((0, 0) : QPoint), (1, 0)]) &&
        refused (UHP.polygon [((0, 0) : QPoint), (1, -1), (3, 0)]) "misused"),
    ("disk: a point outside the circle is refused",
      refused (Disk.segment (r 0 0) (r 1 1)) "misused" &&
        refused (Disk.polygon [r 0 0, r 1 0, r 1 1]) "misused" &&
        accepted (Disk.segment (r (1 / 2) 0) (r 0 (1 / 2))))]

/-! ### All checks -/

/-- The checks of this file and of the sample pictures: no picture has a problem or an error in its
drawing. -/
def checks (_ : Unit) : List (String × Bool) :=
  constructionChecks () ++ markChecks () ++ certificateChecks () ++ newtonChecks () ++
    hyperbolicChecks () ++
    GeometrySamples.rational.map (fun (n, p) => (s!"geometry {n}: drawn without an error",
      (p.drawing {}).errors.isEmpty)) ++
    [("geometry golden: drawn without an error",
        (GeometrySamples.golden.drawing {}).errors.isEmpty),
      ("geometry times-table: drawn without an error",
        (GeometrySamples.timesTable.drawing {}).errors.isEmpty)] ++
    GeometrySamples.rootThree.map (fun (n, p) => (s!"geometry {n}: drawn without an error",
      (p.drawing {}).errors.isEmpty))

/-- The golden files of the sample pictures: the SVG, PDF and PNG files of each in the light and in
the dark theme, in `examples/`. `update` writes them. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r := #[]
  for (file, bytes) in GeometrySamples.files () do
    let path : System.FilePath := "examples" / file
    if update then
      IO.FS.writeBinFile path bytes
      IO.println s!"wrote {path}"
    else
      let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
      r := r.push (s!"geometry golden {path}: same", !bytes.isEmpty && old.data == bytes.data)
  return r

/-- Writes the files of the sample pictures to `dir`, to look at them. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (file, bytes) in GeometrySamples.files () do
    IO.FS.writeBinFile (dir / file) bytes

end PILeanTest.GeometryChecks
