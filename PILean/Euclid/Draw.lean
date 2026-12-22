/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Triangle
import PILean.Euclid.Conic
import PILean.Picture.Build

/-!
# Drawing a construction

A line, a circle or a triangle of a construction draws itself: `(perpBisector A B).draw` is an
element of a picture, and every modifier of the picture core applies to it.

```
[ polygon [A, B, C],
  (incircle A B C).draw |>.accent 0,
  (bisector A B C).draw |>.faint,
  equalLengths [(A, M), (M, B)],
  equalAngles [(A, B, I), (I, B, C)] ]
```

## What a picture refuses

No element here is drawn with a wrong meaning. Each of these is a problem of the picture
(`Picture.problems`), and a picture with a problem has no output:

* a mark of equal lengths, equal angles, equal arcs or parallel lines, when the exact data do not
  have the property;
* a line or a circle of a construction without a result;
* a sector whose two radii differ.

The element is then marked as one to which the mark does not apply (`Leaf.misused`). The mark of a
right angle, `rightAngle`, is of the picture core and is checked there.

## What is exact, and what is an illustration

The points, the circles, the arcs and the ends of the lines are exact in the field. The size of a
mark and its place along a segment are choices of drawing. The curve between two samples of a locus,
or of a conic that its equation gives, is an illustration: the element says so, and
`Picture.inexact` lists it.

## Main definitions

* `Geo.Line.draw`, `Geo.Line.drawIn`, `Geo.Circ.draw`, `Geo.Circ.path`, `Geo.Cline.drawIn`,
  `Geo.Tri.draw`, `Geo.Conic.draw`.
* `sameLengths`, `equalLengths`; `sameAngles`, `equalAngles`; `sameArcs`, `equalArcs`;
  `allParallel`, `parallelMarks`.
* `rightAngleDot`, `tickedAngles`; `perpBisectorTrace`, `perpendicularTrace`, `bisectorTrace`,
  `parallelTrace`.
* `sector`, `semicircle`, `fillAngle`, `angleLabel`, `dimension`, `compass`.
* `locus`, `locusOn`, `given`.
-/

namespace PILean.Picture

open Vec Geo

variable {K : Type} [Scalar K]

/-- The elements that `f` gives for the result of a construction. A construction without a result is
a problem of the picture. Use it where the kernel cannot decide that there is a result, as over
`Float`:

`given (incenter? A B C) fun I => [dot I |>.label "$I$"]`. -/
def given {α : Type} (o : Option α) (f : α → List (Elem K)) : Elem K :=
  match o with
  | some x => .scope {} (f x)
  | none => .leaf (.misused "a construction without a result (its data are degenerate, \
      or the field does not hold a square root that it needs)" (.coord "" (.pt origin)))

/-- The path `p`, drawn; when `ok` is false, the problem that `what` does not apply to it. -/
def Impl.checked (ok : Bool) (what : String) (p : Path (Coord K)) (style : StyleDelta := {}) :
    Elem K :=
  if ok then .leaf (.path "" p style) else .leaf (.misused what (.path "" p style))

namespace Geo

/-- The words of the problem of a line without two different points. -/
def Impl.noLine : String := "a line without a result (its data are degenerate, \
  or the field does not hold a square root that it needs)"

/-- The words of the problem of a circle of radius zero. -/
def Impl.noCircle : String := "a circle without a result (its data are degenerate, \
  or the field does not hold a square root that it needs)"

/-- The line drawn from its first point to its second, and past them by the fractions `before` and
`after` of their distance. -/
def Line.draw (l : Line K) (before after : Rat := 0) : Elem K :=
  Picture.Impl.checked l.ok Impl.noLine
    (.segment (.pt (l.at_ (Scalar.ofRat (-before)))) (.pt (l.at_ (Scalar.ofRat (1 + after)))))

/-- The part of the line in the box with the corners `lo` and `hi`. A line that misses the box is a
problem of the picture. -/
def Line.drawIn (l : Line K) (lo hi : K × K) : Elem K :=
  match l.within? lo hi with
  | some m => m.draw
  | none => Picture.Impl.checked false
      (if l.ok then "a line that does not go through its box" else Impl.noLine)
      (.segment (.pt l.p) (.pt l.q))

/-- The circle as a path, for a region (`fill (c.path ∩ d.path)`) or a clip. -/
def Circ.path (c : Circ K) : Path (Coord K) := .circle (.pt c.center) (.pt c.through)

/-- The circle, drawn. -/
def Circ.draw (c : Circ K) : Elem K := Picture.Impl.checked c.ok Impl.noCircle c.path

/-- The circle, or the part of the line in the box with the corners `lo` and `hi`. -/
def Cline.drawIn (x : Cline K) (lo hi : K × K) : Elem K :=
  match x with
  | .circle c => c.draw
  | .line l => l.drawIn lo hi

/-- The triangle, drawn. Three points on one line are a problem of the picture. -/
def Tri.draw (t : Tri K) : Elem K :=
  Picture.Impl.checked t.ok "a triangle whose vertices are on one line"
    (.polygon (t.toList.map .pt))

/-- The polylines through the runs of points between the `none`s, as one path. -/
def Impl.runs (ps : List (Option (K × K))) : Path (Coord K) :=
  .segs (go false ps)
where
  /-- The segments of the points; `inside` is true after a point of the same run. -/
  go : Bool → List (Option (K × K)) → List (Seg (Coord K))
    | _, [] => []
    | _, none :: ps => go false ps
    | true, some p :: ps => .line (.pt p) :: go true ps
    | false, some p :: some q :: ps => .move (.pt p) :: go true (some q :: ps)
    | false, some _ :: ps => go false ps

/-- The conic drawn through exact points of it: the other points on `n` lines through its point `p`
(`Conic.points`). With a box, only the points in it are used. The points are exact and the curve
between them is an illustration. A point that is not on the conic is a problem of the picture. -/
def Conic.draw (q : Conic K) (p : K × K) (box : Option ((K × K) × (K × K)) := none)
    (n : Nat := 96) : Elem K :=
  let inBox := fun (x : K × K) => match box with
    | none => true
    | some (lo, hi) => !klt x.1 lo.1 && !klt hi.1 x.1 && !klt x.2 lo.2 && !klt hi.2 x.2
  let ps := (q.points p n).map fun x => x.bind fun x => if inBox x then some x else none
  (Picture.Impl.checked (q.ok && q.contains p) "a conic drawn from a point that is not on it"
    (Impl.runs ps)).illustration "the curve between the exact points of the conic"

end Geo

/-! ### Marks that the data must satisfy -/

/-- True if the segments have one length: the squares of the lengths are equal, and not zero. -/
def sameLengths : List ((K × K) × (K × K)) → Bool
  | [] => true
  | s :: ss => !Scalar.isZero (radiusSq s.1 s.2) &&
      ss.all fun t => keq (radiusSq t.1 t.2) (radiusSq s.1 s.2)

/-- The segments, each with `ticks` short strokes across its middle: the mark of equal lengths. The
picture has a problem when the exact lengths are not equal. `gap` is the distance of two strokes, as
a fraction of the segment. -/
def equalLengths (segs : List ((K × K) × (K × K))) (ticks : Nat := 1) (gap : Rat := 1 / 32) :
    Elem K :=
  let n := max ticks 1
  let marks := (List.range n).map fun (i : Nat) =>
    ((1 / 2 + ((i : Rat) - ((n : Rat) - 1) / 2) * gap, .tick 7) : Rat × Marking)
  .scope {} (segs.map fun s =>
    Impl.checked (sameLengths segs) "a mark of equal lengths (the lengths are not equal)"
      (.segment (.pt s.1) (.pt s.2)) { decoration := some { kind := .markings marks } })

/-- The square of the cosine of the angle at `v`, as a fraction with its denominator, with the sign
of the cosine: the angle is a right angle for the sign zero. The two numbers determine the angle
between the rays (from zero to a half turn), and no square root is needed. -/
def cosineSq (a v b : K × K) : K × K :=
  let x := vsub a v
  let y := vsub b v
  let d := vdot x y
  (if Scalar.pos d then d * d else -(d * d), vnormSq x * vnormSq y)

/-- True if the angles between the rays are equal: no side is a point, and the cosines have one sign
and one square. The direction of an angle does not count. -/
def sameAngles : List ((K × K) × (K × K) × (K × K)) → Bool
  | [] => true
  | s :: ss =>
    let c := cosineSq s.1 s.2.1 s.2.2
    !Scalar.isZero c.2 && ss.all fun t =>
      let e := cosineSq t.1 t.2.1 t.2.2
      !Scalar.isZero e.2 && keq (c.1 * e.2) (e.1 * c.2)

/-- The mark of the angle at `v` between the rays to `a` and to `b` that is at most a half turn. -/
def innerAngle (a v b : K × K) (arcs : Nat := 1) : Elem K :=
  if Scalar.pos (vcross (vsub b v) (vsub a v)) then angleMark (.pt b) (.pt v) (.pt a) arcs
  else angleMark (.pt a) (.pt v) (.pt b) arcs

/-- The marks of equal angles: `arcs` arcs at the vertex of each angle, which is the middle one of
its three points. The picture has a problem when the exact angles are not equal. -/
def equalAngles (angles : List ((K × K) × (K × K) × (K × K))) (arcs : Nat := 1) : Elem K :=
  .scope {} (angles.map fun s =>
    match innerAngle s.1 s.2.1 s.2.2 arcs with
    | .leaf l => if sameAngles angles then .leaf l
        else .leaf (.misused "a mark of equal angles (the angles are not equal)" l)
    | e => e)

/-- True if the arcs are equal: each triple is a center and the two ends of an arc that goes
counterclockwise and is not longer than a half circle; the radii are equal, and so are the
angles. -/
def sameArcs (arcs : List ((K × K) × (K × K) × (K × K))) : Bool :=
  sameLengths (arcs.flatMap fun s => [(s.1, s.2.1), (s.1, s.2.2)]) &&
    sameAngles (arcs.map fun s => (s.2.1, s.1, s.2.2)) &&
    arcs.all fun s => !Scalar.pos (vcross (vsub s.2.2 s.1) (vsub s.2.1 s.1))

/-- The arcs, each with `ticks` short strokes across its middle: the mark of equal arcs. A triple is
the center, the start and the end of an arc, counterclockwise. The picture has a problem when the
exact arcs are not equal (`sameArcs`). The place of a stroke on an arc is calculated from the length
of the arc in floating point, and `Picture.inexact` lists it. -/
def equalArcs (arcs : List ((K × K) × (K × K) × (K × K))) (ticks : Nat := 1)
    (gap : Rat := 1 / 24) : Elem K :=
  let n := max ticks 1
  let marks := (List.range n).map fun (i : Nat) =>
    ((1 / 2 + ((i : Rat) - ((n : Rat) - 1) / 2) * gap, .tick 7) : Rat × Marking)
  .scope {} (arcs.map fun s =>
    Impl.checked (sameArcs arcs) "a mark of equal arcs (the arcs are not equal)"
      (.segs [.move (.pt s.2.1), .arc (.pt s.1) (.pt s.2.2)])
      { decoration := some { kind := .markings marks } })

/-- True if the segments are parallel: the cross products of their directions are zero, and no
segment is a point. -/
def allParallel : List ((K × K) × (K × K)) → Bool
  | [] => true
  | s :: ss => (⟨s.1, s.2⟩ : Line K).ok && ss.all fun t =>
      (⟨t.1, t.2⟩ : Line K).ok && (⟨s.1, s.2⟩ : Line K).parallel ⟨t.1, t.2⟩

/-- The segments, each with `count` arrow tips at its middle: the mark of parallel lines. The tips
point in the direction of the first segment. The picture has a problem when the exact segments are
not parallel. -/
def parallelMarks (segs : List ((K × K) × (K × K))) (count : Nat := 1) (gap : Rat := 1 / 24) :
    Elem K :=
  let n := max count 1
  let marks := (List.range n).map fun (i : Nat) =>
    ((1 / 2 + ((i : Rat) - ((n : Rat) - 1) / 2) * gap, .tip {}) : Rat × Marking)
  let first := (segs.head?.map fun s => vsub s.2 s.1).getD origin
  .scope {} (segs.map fun s =>
    let s := if Scalar.pos (-vdot first (vsub s.2 s.1)) then (s.2, s.1) else s
    Impl.checked (allParallel segs) "a mark of parallel lines (the lines are not parallel)"
      (.segment (.pt s.1) (.pt s.2)) { decoration := some { kind := .markings marks } })

/-! ### Other elements of a construction -/

/-- The sector of the circle about `o` from `a` counterclockwise to `b`, as a closed path. The
picture has a problem when `a` and `b` are at different distances from `o`. -/
def sector (o a b : K × K) : Elem K :=
  Impl.checked (keq (radiusSq o a) (radiusSq o b) && !Scalar.isZero (radiusSq o a))
    "a sector whose radii are not equal"
    (.segs [.move (.pt o), .line (.pt a), .arc (.pt o) (.pt b), .close])

/-- The angle at `v` between the rays to `a` and to `b`, as a filled sector whose radius is the
fraction `t` of the distance from `v` to `a`. The picture has a problem when the field does not hold
the product of the lengths of the sides; then use `angleMark`. -/
def fillAngle (a v b : K × K) (t : Rat := 1 / 4) (i : Ink := .accent 0) : Elem K :=
  let x := vsub a v
  let y := vsub b v
  let left := !Scalar.pos (vcross y x)
  match lengthProduct? x y with
  | none => .leaf (.misused "a filled angle (the field does not hold the product of its sides)"
      (.coord "" (.pt v)))
  | some xy =>
    let p := vlerp v a t
    let q := vadd v (vsmul (Scalar.ofRat t * xy / vnormSq y) y)
    .leaf (.path "" (.segs [.move (.pt v), .line (.pt p), .arc (.pt v) (.pt q) left, .close])
      { fill := some (.flat i), stroked := some false })

/-- The half circle with the diameter from `a` to `b`, on the right of the direction from `a` to
`b`: the arc from `a` counterclockwise to `b`. -/
def semicircle (a b : K × K) : Elem K :=
  let m := Geo.midpoint a b
  Impl.checked (!veq a b) Geo.Impl.noCircle (.segs [.move (.pt a), .arc (.pt m) (.pt b)])

/-- The text `text` inside the angle at `v`, at the fraction `t` of the way from `v` to the segment
from `a` to `b`: on the bisector when the field holds it, else toward the middle of the segment. -/
def angleLabel (a v b : K × K) (text : String) (t : Rat := 1 / 3) : Elem K :=
  let l := bisector a v b
  let x := if l.ok then l.q else midpoint a b
  .leaf (.node "" (.pt (vlerp v x t)) text)

/-- A dimension line beside the segment from `a` to `b`, with the text `text` at its middle: a line
with two tips, moved to the left by the fraction `off` of the segment (to the right for a negative
fraction), and two thin lines from the ends of the segment. -/
def dimension (a b : K × K) (text : String) (off : Rat := 1 / 8) : Elem K :=
  let h := vsmul (Scalar.ofRat off) (vperp (vsub b a))
  let far := vsmul (Scalar.ofRat (9 / 8)) h
  let thin : StyleDelta := { stroke := some .faint, width := some (2 / 5) }
  .scope {}
    [ .leaf (.path "" (.segment (.pt a) (.pt (vadd a far))) thin),
      .leaf (.path "" (.segment (.pt b) (.pt (vadd b far))) thin),
      .leaf (.path "" (.segment (.pt (vadd a h)) (.pt (vadd b h)))
        { width := some (1 / 2), tips := some { tail := [{ kind := .stealth }],
                                                head := [{ kind := .stealth }] } }
        [{ text, side := if off < 0 then .right else .left }]) ]

/-- The trace of a compass: a short arc of the circle about `o` through `x`, with `x` at its middle.
`t` is the tangent of a quarter of its angle. Its ends are in the field. -/
def compass (o x : K × K) (t : Rat := 1 / 12) : Elem K :=
  let c : Circ K := ⟨o, x⟩
  Impl.checked c.ok Geo.Impl.noCircle
    (.segs [.move (.pt (c.at_ (Scalar.ofRat (-t)))), .arc (.pt o) (.pt (c.at_ (Scalar.ofRat t)))])

/-- The mark of a right angle as a quarter of a circle with a dot in it. Its radius is the fraction
`t` of the segment from `v` to `a`. The picture has a problem when the exact angle at `v` is not a
right angle. -/
def rightAngleDot (a v b : K × K) (t : Rat := 1 / 5) : Elem K :=
  let x := vsmul (Scalar.ofRat t) (vsub a v)
  let left := Scalar.pos (vcross x (vsub b v))
  let y := if left then vperp x else vsmul (-one) (vperp x)
  let ok := Scalar.isZero (vdot x (vsub b v)) && !veq a v && !veq b v
  .scope {}
    [ Impl.checked ok "a mark of a right angle (the angle is not a right angle)"
        (.segs [.move (.pt (vadd v x)), .arc (.pt v) (.pt (vadd v y)) left]),
      dot (.pt (vadd v (vsmul (Scalar.ofRat (2 / 5)) (vadd x y)))) ]

/-- The marks of equal angles as arcs with `ticks` short strokes across the middle. The radius of an
arc is the fraction `t` of the first side of its angle. The picture has a problem when the exact
angles are not equal, and when the field does not hold the product of the lengths of the two sides;
then use `equalAngles`. The place of a stroke on an arc is calculated in floating point, and
`Picture.inexact` lists it. -/
def tickedAngles (angles : List ((K × K) × (K × K) × (K × K))) (ticks : Nat := 1)
    (t : Rat := 1 / 5) : Elem K :=
  let n := max ticks 1
  let marks := (List.range n).map fun (i : Nat) =>
    ((1 / 2 + ((i : Rat) - ((n : Rat) - 1) / 2) / 8, .tick 7) : Rat × Marking)
  .scope {} (angles.map fun s =>
    let v := s.2.1
    let x := vsub s.1 v
    let y := vsub s.2.2 v
    let p := vadd v (vsmul (Scalar.ofRat t) x)
    let q := match lengthProduct? x y with
      | some xy => vadd v (vsmul (Scalar.ofRat t * xy / vnormSq y) y)
      | none => v
    Impl.checked (sameAngles angles && !veq q v)
      "a mark of equal angles (the angles are not equal, or the field does not hold the arc)"
      (.segs [.move (.pt p), .arc (.pt v) (.pt q) (!Scalar.pos (vcross y x))])
      { decoration := some { kind := .markings marks } })

/-! ### The traces of a construction with a compass -/

/-- The compass traces of the perpendicular bisector of the segment from `a` to `b`: four arcs of
one radius about the two ends, which meet in two points of the bisector. The points are at the
fraction `k` of the length of the segment from its middle, so they are in every field. -/
def perpBisectorTrace (a b : K × K) (k : Rat := 2 / 3) : Elem K :=
  let m := midpoint a b
  let h := vsmul (Scalar.ofRat k) (vperp (vsub b a))
  .scope {} ([vadd m h, vsub m h].flatMap fun x => [compass a x, compass b x])

/-- The compass traces of the perpendicular from `x` to the line through `a` and `b`: an arc about
`x` cuts the line in two points, and arcs of one radius about these points meet in the reflection of
`x`. The two points are at the fraction `k` of the distance from `x` to the line from the foot. A
point `x` of the line is a problem of the picture. -/
def perpendicularTrace (x a b : K × K) (k : Rat := 1 / 2) : Elem K :=
  let f := Geo.foot x a b
  let w := vsmul (Scalar.ofRat k) (vperp (vsub x f))
  let p := vadd f w
  let q := vsub f w
  let x' := reflectLine x a b
  .scope {} [compass x p, compass x q, compass p x', compass q x']

/-- The compass traces of the bisector of the angle at `v` between the rays to `a` and to `b`: an
arc about `v` cuts the two rays in two points, and arcs of the same radius about these points meet
in a point of the bisector. The radius is the fraction `t` of the segment from `v` to `a`. The
picture has a problem when the field does not hold the product of the lengths of the sides. -/
def bisectorTrace (a v b : K × K) (t : Rat := 1 / 2) : Elem K :=
  let x := vsub a v
  let y := vsub b v
  match lengthProduct? x y with
  | none => .leaf (.misused "the traces of a bisector (the field does not hold the product of the \
      sides)" (.coord "" (.pt v)))
  | some xy =>
    let p := vadd v (vsmul (Scalar.ofRat t) x)
    let q := vadd v (vsmul (Scalar.ofRat t * xy / vnormSq y) y)
    let r := vadd p (vsub q v)
    .scope {} [compass v p, compass v q, compass p r, compass q r]

/-- The compass traces of the parallel through `x` to the line through `a` and `b`: the arc about
`x` with the length of the segment as its radius, and the arc about `b` with the distance from `a`
to `x`. They meet in a point of the parallel. -/
def parallelTrace (x a b : K × K) : Elem K :=
  let y := vadd x (vsub b a)
  .scope {} [compass x y, compass b y]

/-- The locus of the point `f t` for `t` from `lo` to `hi`: the polyline through the exact points at
`n` equal steps. The points are exact, and the curve between them is an illustration. -/
def locus (f : K → K × K) (lo hi : Rat) (n : Nat := 96) : Elem K :=
  (polyline ((samples lo hi n).map fun t => .pt (f (Scalar.ofRat t)))).illustration
    "the curve between the exact points of the locus"

/-- The locus of the point `f x` for `x` once around the circle `c`: the closed polyline through the
exact points for `4 n` points of the circle (`Circ.around`). The curve between them is an
illustration. -/
def locusOn (c : Circ K) (f : K × K → K × K) (n : Nat := 32) : Elem K :=
  (Impl.checked c.ok Geo.Impl.noCircle
    (.polygon ((c.around n).map fun x => .pt (f x)))).illustration
    "the curve between the exact points of the locus"

/-- The closed polygon with the vertices `ps`. The vertices are points, as the constructions give
them. -/
def polygonOf (ps : List (K × K)) : Elem K := polygon (ps.map .pt)

end PILean.Picture
