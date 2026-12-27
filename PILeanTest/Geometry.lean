/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.GeometrySamples

/-!
# Checks of the constructions, of computational geometry and of the hyperbolic plane

The checks run the definitions of `PILean.Euclid`, `PILean.CompGeom` and `PILean.Hyperbolic` on many
data and compare the results with a second way to the same answer. For each test of an answer and
for each mark that the data must satisfy, a check gives wrong data and holds when they are refused.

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

/-- The parabola with the focus `(1, 1)` and the directrix `x + y = 0`: its axis is not one of the
directions of `Conic.points`. -/
def tilted : Conic Rat := Conic.ofFocus (1, 1) ⟨(1, -1), (-1, 1)⟩ 1

/-- The number of runs of points between the `none`s. -/
def runs (ps : List (Option QPoint)) : Nat :=
  (ps.foldl (fun (n, last) o => (if o.isSome && !last then n + 1 else n, o.isSome))
    ((0 : Nat), false)).1

/-- The points of a path between two moves, from its segments. -/
def polylinesOf (ss : List (Seg (Coord Rat))) : List (List QPoint) :=
  (ss.foldl (fun acc s => match s, acc with
    | .move (.pt p), acc => [p] :: acc
    | .line (.pt p), q :: acc => (p :: q) :: acc
    | _, acc => acc) []).map List.reverse |>.reverse

/-- The segments of the first path of the element. -/
def segsOf : Elem Rat → List (Seg (Coord Rat))
  | .leaf (.path _ (.segs ss) _ _) => ss
  | .scope _ (.leaf (.path _ (.segs ss) _ _) :: _) => ss
  | _ => []

/-- The polylines of an element that is one path. -/
def polylines (e : Elem Rat) : List (List QPoint) := polylinesOf (segsOf e)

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
        (GeometrySamples.ninePoints a b c).all (ninePointCircle a b c).contains),
    ("circles: four circles touch the three sides", eachRational fun a b c =>
      let l := GeometrySamples.sides a b c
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
    ("circles: the polar goes through the points of contact, and through no other point",
      let (s, t) := tangents c (14, 2)
      (polar c (14, 2)).contains s.q && (polar c (14, 2)).contains t.q &&
        (c.around 3).all fun x =>
          (polar c (14, 2)).contains x == (tangentAt c x).contains (14, 2)),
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
    ("inversion: a circle and a line with numerals, without their types",
      let k : Circ Rat := ⟨(0, 0), (6, 0)⟩
      Circ.invert k (Circ.mk (2, 0) (0, 0)) == .line ⟨(9, 0), (9, 2)⟩ &&
        Line.invert k (Line.mk (1, -1) (1, 1)) == .circle (circleOnDiameter (0, 0) (36, 0)) &&
        k.invert (Circ.mk (3, 1) (5, 1)) == Cline.invert k (.circle ⟨(3, 1), (5, 1)⟩)),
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
    ("conics: a tilted parabola is broken where it goes through infinity",
      [1, 2, 7, 24, 96].all fun n => runs (tilted.points (1 / 2, 1 / 2) n) == 2 &&
        (tilted.points (1 / 2, 1 / 2) n).all fun o => o.all tilted.contains),
    ("conics: a hyperbola with its two infinite directions between two samples is broken",
      -- the infinite directions are near `(1, 1)`, between two samples for a small `n`
      let q : Conic Rat := ⟨99 / 100, -2, 1, 1, 0, 0⟩
      0 < q.disc && q.contains (0, 0) && runs (q.points (0, 0) 4) == 2 &&
        runs (q.points (0, 0) 96) == 3),
    ("conics: an ellipse is not broken",
      let q := Conic.through ((0, 0) : QPoint) (4, 0) (5, 2) (2, 4) (-1, 2)
      [2, 3, 24].all fun n => runs (q.points (0, 0) n) == 1),
    ("conics: in a box the ends are on its sides, and no point is outside",
      let lo : QPoint := (-9, -5)
      let hi : QPoint := (6, 5)
      let inside := fun (x : QPoint) => lo.1 ≤ x.1 && x.1 ≤ hi.1 && lo.2 ≤ x.2 && x.2 ≤ hi.2
      let onSide := fun (x : QPoint) =>
        inside x && (x.1 == lo.1 || x.1 == hi.1 || x.2 == lo.2 || x.2 == hi.2)
      let l : Line Rat := ⟨(-3, 0), (-3, 1)⟩
      -- the parabola has two ends, the hyperbola four; the path starts at a vertex
      [((1 : Rat), ((-3 / 2, 0) : QPoint), 2), (2, (-2, 0), 4)].all fun (ecc, p, ends) =>
        [24, 96].all fun n =>
          let ps := polylines ((Conic.ofFocus (0, 0) l ecc).draw p (some (lo, hi)) n)
          let tips := ps.flatMap fun q => q.head?.toList ++ q.getLast?.toList
          ps.all (·.all inside) &&
            (tips.filter fun x => !onSide x).all (· == p) && (tips.filter onSide).length == ends),
    ("conics: from each start point, every branch of a hyperbola goes to the sides of the box",
      let box : Option (QPoint × QPoint) := some ((-10, -10), (10, 10))
      let onSide := fun (x : QPoint) => x.1 == -10 || x.1 == 10 || x.2 == -10 || x.2 == 10
      -- the equation, points of it, and the two ends of each of the two branches are four
      [((⟨1, 0, -2, 0, 0, -1⟩ : Conic Rat), ([(1, 0), (3, 2), (-3, 2), (17, 12), (577, 408)] :
          List QPoint)),
        (⟨0, 1, 0, 0, 0, -1⟩, [(1, 1), (5, 1 / 5), (2, 1 / 2), (-1 / 7, -7), (1000, 1 / 1000)]),
        (⟨1, 0, -1, 0, 0, -1⟩, [(1, 0), (5 / 3, 4 / 3), (-13 / 5, 12 / 5)])].all fun (q, ps) =>
        ps.all fun p => [24, 96].all fun n =>
          let e := q.draw p box n
          let tips := (polylines e).flatMap fun l => l.head?.toList ++ l.getLast?.toList
          -- the curve can start and end at one point inside the box
          let inner := tips.filter fun x => !onSide x
          ({ elems := [e] } : Picture Rat).problems.isEmpty &&
            (tips.filter onSide).length == 4 && inner.eraseDups.length ≤ 1),
    ("conics: a part that goes a little way into the box is drawn",
      -- the left branch of `x² - y² = 1` goes `d` into the box
      let q : Conic Rat := ⟨1, 0, -1, 0, 0, -1⟩
      [(1 / 20 : Rat), 1 / 500, 1 / 1000000].all fun d => [2, 24, 96].all fun n =>
        let e := q.draw (13 / 5, 12 / 5) (some ((-1 - d, -3), (3, 3))) n
        ({ elems := [e] } : Picture Rat).problems.isEmpty &&
          (polylines e).any fun l => l.all fun x => x.1 < 0),
    ("conics: a side or a corner of the box can touch the curve",
      let drawn := fun (q : Conic Rat) (p lo hi : QPoint) => [24, 96].all fun n =>
        ({ elems := [q.draw p (some (lo, hi)) n] } : Picture Rat).problems.isEmpty
      let circle : Conic Rat := ⟨1, 0, 1, 0, 0, -25⟩
      drawn ⟨1, 0, -1, 0, 0, -1⟩ (13 / 5, 12 / 5) (-1, -3) (3, 3) &&
        drawn ⟨0, 1, 0, 0, 0, -1⟩ (-1 / 2, -2) (-5, -5) (1, 1) &&
        drawn circle (5, 0) (-3, -4) (3, 5) && drawn circle (3, 4) (-5, -5) (5, 5) &&
        drawn circle (3, 4) (-6, 0) (5, 7)),
    ("conics: a parabola from a far point is as near to its points as from its vertex",
      let q : Conic Rat := ⟨1, 0, 0, 0, -1, 0⟩
      [(0 : Rat), 10, 400, 1000, 1000000].all fun t =>
        let ls := polylines (q.draw (t, t * t) (some ((-10, -10), (10, 10))))
        -- `y - x²` is the vertical distance from the curve, and the curve is at most 7 times steep
        !ls.isEmpty && ls.all fun l => (l.zip (l.drop 1)).all fun (a, b) =>
          let m := midpoint a b
          let h := m.2 - m.1 * m.1
          0 ≤ h && h ≤ 1 / 3),
    ("conics: thin ellipses reach their two ends, also with few lines",
      -- the ellipse with the half axes `r` and 1, from its point for the parameter `s`
      [(30 : Rat), 100, 300].all fun r => [(0 : Rat), 1 / 10, 1 / 2, 1, 3].all fun s =>
        [24, 48, 96].all fun n =>
          let p : QPoint := (r * (1 - s * s) / (1 + s * s), 2 * s / (1 + s * s))
          let xs := (polylines ((⟨1, 0, r * r, 0, 0, -(r * r)⟩ : Conic Rat).draw p none n)).flatten
          let near := 1 - 40 / ((n * n : Nat) : Rat)
          (xs.any fun x => near * r ≤ x.1) && xs.any fun x => x.1 ≤ -(near * r)),
    ("conics: a thin ellipse from the end of its long axis is round at its other end",
      let q : Conic Rat := ⟨1, 0, 100, 0, 0, -100⟩
      let far := fun (ps : List QPoint) => (ps.filter fun x => x.1 < -9).length
      -- lines at equal steps have one point there, and the curve would have a corner
      far ((q.points (10, 0) 96).filterMap id) == 1 &&
        3 ≤ far (polylines (q.draw (10, 0))).flatten),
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
    ("marks: the halves of a bisected angle have strokes, and separate angles have none",
      let strokes := fun (e : Elem Rat) =>
        ((toString (repr e)).splitOn "Marking.tick").length - 1
      let halves := [(q 3 0, q 2 0, q 3 1), (q 3 1, q 2 0, q 2 1)]
      strokes (equalAngles halves) == 2 && strokes (equalAngles halves 2) == 4 &&
        -- the common side can be given by two points of its ray
        strokes (equalAngles [(q 3 0, q 2 0, q 3 1), (q 2 1, q 2 0, q 4 2)]) == 2 &&
        strokes (equalAngles [(q 1 0, q 0 0, q 1 1), (q 3 0, q 2 0, q 3 1)]) == 0 &&
        -- opposite angles have no ray in common
        strokes (equalAngles [(q 1 0, q 0 0, q 1 1), (q (-1) 0, q 0 0, q (-1) (-1))]) == 0),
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
    ("drawing: a parabola and a hyperbola need a box, and an ellipse does not",
      let l : Line Rat := ⟨(-3, 0), (-3, 1)⟩
      let box := some (q (-9) (-5), q 6 5)
      let far := some (q 100 (-5), q 101 5)
      let o := q 0 0
      refused ((Conic.ofFocus o l 1).draw (q (-3 / 2) 0)) "without a box" &&
        refused ((Conic.ofFocus o l 2).draw (q (-2) 0)) "without a box" &&
        refused (tilted.draw (q (1 / 2) (1 / 2)) none 24) "without a box" &&
        refused ((Conic.ofFocus o l 1).draw (q (-3 / 2) 0) far) "go through its box" &&
        refused ((Conic.ofFocus o l 1).draw (q 0 0) box) "not on it" &&
        refused ((⟨1, 0, -1, 0, 0, 0⟩ : Conic Rat).draw (q 1 1) box) "two lines" &&
        refused ((⟨1, 0, -1, 0, 0, 0⟩ : Conic Rat).draw (q 0 0) box) "two lines" &&
        refused ((⟨1, 0, 1, 0, 0, 0⟩ : Conic Rat).draw (q 0 0)) "one point" &&
        accepted ((Conic.ofFocus o l 1).draw (q (-3 / 2) 0) box) &&
        accepted ((Conic.ofFocus o l 2).draw (q (-2) 0) box) &&
        accepted ((Conic.ofFocus o l (1 / 2)).draw (q (-1) 0))),
    ("drawing: a locus with a pole is broken there, and all its points are on it",
      let f := fun (t : Rat) => if t = 0 then none else some (1 / t, 1 / (t * t))
      let ps := polylines (locusPartial f (-1) 1 8)
      ps.length == 2 && (ps.flatMap id).length == 8 && (ps.flatMap id).all fun x =>
        x.2 == x.1 * x.1 && x.1 != 0),
    ("drawing: a locus without a point is refused",
      refused (locusPartial (K := Rat) (fun _ => none) 0 1) "misused"),
    ("drawing: a locus says that its curve is not exact",
      ({ elems := [locusOn ⟨q 0 0, q 1 0⟩ id] } : Picture Rat).inexact.length == 1)]

/-! ### Computational geometry -/

/-- The orientation of a list of points turned the other way. -/
def flip (vs : List Pt) : List Pt := vs.reverse

/-- The checks of the algorithms on all sets of points, and of their tests on wrong data. -/
def algorithmChecks (_ : Unit) : List (String × Bool) :=
  let box : Pt × Pt := ((-10, -10), (40, 40))
  let sq : List Pt := [(0, 0), (2, 0), (2, 2), (0, 2)]
  let kite : List Pt := [(0, 0), (4, 0), (5, 3), (1, 3)]
  let sum := fun (l : List Rat) => l.foldl (· + ·) 0
  [("hull: the test holds on every set",
      pointSets.all fun ps => decide (IsHull ps (hull ps))),
    ("hull: a missing vertex is refused",
      pointSets.all fun ps => !decide (IsHull ps ((hull ps).drop 1))),
    ("hull: a clockwise polygon is refused",
      pointSets.all fun ps => !decide (IsHull ps (flip (hull ps)))),
    ("hull: a vertex that is not a point of the set is refused",
      !decide (IsHull sq [(0, 0), (3, 0), (2, 2), (0, 2)])),
    ("hull: a point in the middle of a side is refused",
      !decide (IsHull ((1, 0) :: sq) [(0, 0), (1, 0), (2, 0), (2, 2), (0, 2)])),
    ("hull: the corners in an order whose sides cross are refused, with the same convex hull",
      let bowtie : List Pt := [(0, 0), (1, 1), (1, 0), (0, 1)]
      decide (IsHull bowtie [(0, 0), (1, 0), (1, 1), (0, 1)]) && !decide (IsHull bowtie bowtie) &&
        !decide (IsConvex bowtie)),
    ("conics: four points on one line give an equation that is zero everywhere",
      !(Conic.through ((0, 0) : QPoint) (1, 0) (2, 0) (3, 0) (0, 1)).ok &&
        (Conic.through ((0, 0) : QPoint) (1, 0) (2, 1) (0, 1) (3, 4)).ok),
    ("hull: a star polygon is refused",
      let c : Circ Rat := ⟨(0, 0), (5, 0)⟩
      let ps := [c.at_ 0, c.at_ (1 / 2), c.at_ 2, c.at_ (-2), c.at_ (-1 / 2)]
      decide (IsHull ps (hull ps)) &&
        !decide (IsHull ps [ps[0]!, ps[2]!, ps[4]!, ps[1]!, ps[3]!])),
    ("Minkowski: the test holds, and the mixed areas are not negative",
      ((pointSets.take 8).zip ((pointSets.take 8).drop 1)).all fun (ps, qs) =>
        let s := minkowski ps qs
        decide (IsHull (sums ps qs) s) &&
          polygonArea2 (hull ps) + polygonArea2 (hull qs) ≤ polygonArea2 s),
    ("Minkowski: twice a polygon is the polygon scaled by two", pointSets.all fun ps =>
      minkowski ps ps == (hull ps).map fun p => (2 * p.1, 2 * p.2)),
    ("Delaunay: the test holds on every set",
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
    ("Delaunay: points on one line are a problem of the picture",
      let line : List Pt := [(0, 0), (1, 1), (3, 3)]
      refused (drawDelaunay line) "no triangle" && refused (drawEmptyCircles line) "no triangle" &&
        accepted (drawDelaunay kite) && accepted (drawEmptyCircles kite)),
    ("Voronoi: the test holds on every set", (pointSets.drop 4).all fun ps =>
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
  [("Newton: the test for a prime number", (List.range 200).all fun n =>
      isPrime n == ((List.range (n + 1)).filter fun d => d != 0 && n % d == 0).length.beq 2),
    ("Newton: a polygon at a number that is not prime is refused",
      [0, 1, 4, 6, 9].all (fun n => refused (drawNewtonPolygon n [8, 2, 1]) "not prime") &&
        [2, 3, 5].all (fun n => accepted (drawNewtonPolygon n [8, 2, 1])) &&
        refused (drawNewtonPolygon 2 [0, 0]) "certificate"),
    ("Newton: the polytope of a product is the sum of the polytopes",
      newtonPolytope (productExponents p q) == minkowski (newtonPolytope p) (newtonPolytope q)),
    ("Newton: valuations", valuation 2 12 == 2 && valuation 2 (3 / 8) == -3 &&
      valuation 3 18 == 2 && valuation 5 7 == 0),
    ("Newton: the lower hull passes its test", roots.all fun rs => [2, 3, 5].all fun ℓ =>
      let pts := newtonPoints ℓ (ofRoots rs)
      decide (IsLowerHull pts (newtonPolygon ℓ (ofRoots rs)))),
    ("Newton: the slopes are the valuations of the roots with the other sign",
      roots.all fun rs => [2, 3, 5].all fun ℓ =>
        (slopes (newtonPolygon ℓ (ofRoots rs))).all fun (m, len) =>
          ((rs.filter fun r => (valuation ℓ r : Rat) == -m).length : Rat) == len),
    ("Newton: a hull above a point is refused",
      !decide (IsLowerHull [(0, 2), (1, 0), (2, 2)] [(0, 2), (2, 2)])),
    ("Newton: a hull that ends early is refused",
      !decide (IsLowerHull [(0, 2), (1, 0), (2, 2)] [(0, 2), (1, 0)])),
    ("Newton: a chain that turns back is refused",
      !decide (IsLowerHull [(0, 0), (1, 0), (0, 1)] [(0, 0), (1, 0), (0, 1)]))]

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
    ("Farey: the sequence is increasing, and has the right number of terms",
      [(1, 2), (2, 3), (3, 5), (4, 7), (5, 11), (6, 13), (7, 19)].all fun (n, count) =>
        let xs := Modular.fareySequence n
        xs.length == count && (xs.zip (xs.drop 1)).all fun (x, y) => x < y),
    ("Farey: the sides are all pairs of neighbors", (List.range 8).all fun n =>
      let xs := Modular.fareySequence n
      let all := xs.flatMap fun x => xs.filterMap fun y =>
        if x < y && accepted (Modular.farey (K := Rat) x y) then some (x, y) else none
      Modular.fareySides n == all && (xs.zip (xs.drop 1)).all all.contains),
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
    ("half-plane: the cut is above every point of the figure",
      -- vertices above the default height, and an arc that is higher than its ends
      [[((0, 4) : QPoint), (2, 4)], [(0, 1), (10, 1)], [(0, 0), (10, 0)], [(3, 5), (0, 1)],
          [(0, 1), (1, 1)]].all fun vs =>
        let ss := segsOf (UHP.cusp vs)
        let sides := vs.zip (vs.drop 1)
        let cut := UHP.cutHeight 3 sides
        3 ≤ cut && sides.all (fun s => UHP.below cut s.1 s.2) && accepted (UHP.cusp vs) &&
          ss.head? == (vs.head?.map fun p => .move (.pt (p.1, cut))) &&
          ss.getLast? == (vs.getLast?.map fun p => .line (.pt (p.1, cut)))),
    ("half-plane: the height is kept when it is above the figure",
      UHP.cutHeight 3 [(((0, 1) : QPoint), ((1, 1) : QPoint))] == 3 &&
        -- the half circle through the two points has the radius 5
        UHP.below 6 ((-3, 4) : QPoint) (3, 4) && !UHP.below 5 ((-3, 4) : QPoint) (3, 4)),
    ("half-plane: the cut of a polygon with a vertex at infinity is not a line",
      !(segsOf (UHP.cusp [((0, 1) : QPoint), (2, 1)])).contains .close &&
        (segsOf (UHP.polygon [((0, 1) : QPoint), (2, 1), (1, 3)])).contains .close),
    ("half-plane: infinity can be any vertex, and only one",
      segsOf (UHP.polygonOf [.at_ ((2, 1) : QPoint), .infinity, .at_ (0, 1)]) ==
          segsOf (UHP.cusp [((0, 1) : QPoint), (2, 1)]) &&
        refused (UHP.polygonOf [.at_ ((2, 1) : QPoint), .infinity, .at_ (0, 1), .infinity])
          "two vertices at infinity"),
    ("half-plane: a vertical geodesic goes above its two points",
      polylines (UHP.line ((4, 4) : QPoint) (4, 5)) == [[(4, 0), (4, 25 / 4)]] &&
        polylines (UHP.line ((4, 1) : QPoint) (4, 2)) == [[(4, 0), (4, 3)]] &&
        refused (UHP.geodesic (.through ((4, 1) : QPoint) (4, 2)) (-1)) "above the axis"),
    ("modular: a tile whose cut is given too low is drawn above its vertices",
      let r := Modular.drawTile Modular.I (1 / 2)
      accepted r && match r with
        | .leaf (.path _ (.segs (.move (.pt p) :: _)) _ _) => Vec.klt Vec.one p.2
        | _ => false),
    ("disk: a point outside the circle is refused",
      refused (Disk.segment (r 0 0) (r 1 1)) "misused" &&
        refused (Disk.polygon [r 0 0, r 1 0, r 1 1]) "misused" &&
        accepted (Disk.segment (r (1 / 2) 0) (r 0 (1 / 2))))]

/-! ### All checks -/

/-- The checks of this file and of the sample pictures: no picture has a problem or an error in its
drawing. -/
def checks (_ : Unit) : List (String × Bool) :=
  constructionChecks () ++ markChecks () ++ algorithmChecks () ++ newtonChecks () ++
    hyperbolicChecks () ++
    (GeometrySamples.dataChecks ()).map (fun (n, b) => ("geometry " ++ n, b)) ++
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
