/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Circle

/-!
# Triangles and polygons of a construction

The centers of a triangle, its circles, the triangles that come from it, and polygons on a segment.

Two kinds of centers are different here. The centroid, the circumcenter, the orthocenter, the center
of the nine-point circle and the symmedian point are in every field that holds the vertices. The
others, first the incenter, use the lengths of the sides. Only the ratios of the lengths matter, so
the field must hold the roots of `a² b²` and `a² c²` only (`sideRatios?`). Those centers have the
two forms `name?`, which gives an `Option`, and `name`, which takes a proof that the kernel finds by
evaluation. Over `ℚ` a triangle whose sides have rational ratios has them all. For another triangle,
use a field `QSqrt d`, or a picture over `Float`, of which every part is floating.

A circle that does not exist, or that the field does not hold, has the radius zero (`Circ.ok`), and
a picture that draws it has a problem.

## Main definitions

* `Tri`: three points. `Tri.mapSides`, `Tri.ok`.
* `sideRatios?`, `ofRatios?`: the lengths up to a common factor, and a point from them.
* `incenter`, `excenter`, `gergonne`, `nagel`, `spieker`, `mittenpunkt`, `feuerbach`, with their
  forms `incenter?`, …; `symmedianPoint`, `symmedian`, `ninePointCenter`, `ninePointCenter?`.
* `incircle`, `excircle`, `ninePointCircle`, `spiekerCircle`.
* `medialTriangle`, `orthicTriangle`, `eulerTriangle`, `tangentialTriangle?`, `symmedialTriangle`,
  `cevianTriangle`, `incentralTriangle?`, `intouchTriangle?`, `extouchTriangle?`,
  `excentralTriangle?`, `feuerbachTriangle?`.
* `squareOn`, `rectangleOn`, `parallelogram`, `regularPolygon?`, `regularPolygonOn?`,
  `equilateral?`, `halfEquilateral?`, `isoscelesRight`, `rightTriangle`, `triangleOn?`,
  `goldenRectangle?`.
-/

namespace PILean.Picture.Geo

open Vec

variable {K : Type} [Scalar K]

/-- The three vertices of a triangle. -/
structure Tri (K : Type) where
  /-- The first vertex. -/
  a : K × K
  /-- The second vertex. -/
  b : K × K
  /-- The third vertex. -/
  c : K × K
  deriving DecidableEq, Repr, Inhabited

namespace Tri

/-- True if the three vertices are not on one line. -/
def ok (t : Tri K) : Bool := !collinear t.a t.b t.c

/-- The vertices in order. -/
def toList (t : Tri K) : List (K × K) := [t.a, t.b, t.c]

/-- The triangle with its vertices mapped. -/
def map (f : K × K → K × K) (t : Tri K) : Tri K := ⟨f t.a, f t.b, f t.c⟩

end Tri

/-! ### Centers in every field -/

/-- The center of the nine-point circle: the middle of the circumcenter and the orthocenter. Like
these two it is for three points that are not on one line (`ninePointCenter?` tests this). The
circle itself, `ninePointCircle`, is a problem of the picture for three points of one line. -/
def ninePointCenter (a b c : K × K) : K × K := midpoint (circumcenter a b c) (orthocenter a b c)

/-- The center of the nine-point circle; `none` when the three points are on one line. -/
def ninePointCenter? (a b c : K × K) : Option (K × K) :=
  if collinear a b c then none else some (ninePointCenter a b c)

/-- The symmedian point (the point of Lemoine): the weights of the vertices are the squares of the
lengths of the opposite sides. -/
def symmedianPoint (a b c : K × K) : K × K :=
  barycentric a b c (radiusSq b c) (radiusSq c a) (radiusSq a b)

/-- The symmedian from the vertex `a` of a triangle: the median reflected in the bisector. It goes
to the point of the opposite side that divides it in the ratio of the squares of the adjacent
sides. -/
def symmedian (a b c : K × K) : Line K :=
  ⟨a, barycentric a b c zero (radiusSq c a) (radiusSq a b)⟩

/-! ### Centers that use the lengths of the sides -/

/-- Three positive numbers in the ratio of the lengths of the sides opposite to `a`, `b` and `c`,
when the field holds the ratios. `none` when the points are on one line. -/
def sideRatios? (a b c : K × K) : Option (K × K × K) := do
  if collinear a b c then none
  else
    let qa := radiusSq b c
    let ab ← Scalar.sqrt? (qa * radiusSq c a)
    let ac ← Scalar.sqrt? (qa * radiusSq a b)
    return (qa, ab, ac)

/-- The point with the weights that `f` gives from the ratios of the sides; `none` when the field
does not hold the ratios, or when the weights have the sum zero. -/
def ofRatios? (f : K → K → K → K × K × K) (a b c : K × K) : Option (K × K) := do
  let (x, y, z) ← sideRatios? a b c
  let (u, v, w) := f x y z
  if Scalar.isZero (u + v + w) then none else return barycentric a b c u v w

/-- The center of the circle inside the triangle that touches its three sides. -/
def incenter? (a b c : K × K) : Option (K × K) := ofRatios? (fun x y z => (x, y, z)) a b c

/-- The center of the circle that touches the side from `b` to `c` from the outside, and the lines
of the two other sides. -/
def excenter? (a b c : K × K) : Option (K × K) := ofRatios? (fun x y z => (-x, y, z)) a b c

/-- The point of Gergonne: the lines from the vertices to the points where the incircle touches the
opposite sides meet there. -/
def gergonne? (a b c : K × K) : Option (K × K) :=
  ofRatios? (fun x y z =>
    let (p, q, r) := (y + z - x, z + x - y, x + y - z)
    (q * r, r * p, p * q)) a b c

/-- The point of Nagel: the lines from the vertices to the points where the excircles touch the
opposite sides meet there. -/
def nagel? (a b c : K × K) : Option (K × K) :=
  ofRatios? (fun x y z => (y + z - x, z + x - y, x + y - z)) a b c

/-- The center of Spieker: the incenter of the medial triangle. -/
def spieker? (a b c : K × K) : Option (K × K) :=
  ofRatios? (fun x y z => (y + z, z + x, x + y)) a b c

/-- The mittenpunkt: the symmedian point of the triangle of the excenters. -/
def mittenpunkt? (a b c : K × K) : Option (K × K) :=
  ofRatios? (fun x y z => (x * (y + z - x), y * (z + x - y), z * (x + y - z))) a b c

/-- The point of Feuerbach: the incircle touches the nine-point circle there. An equilateral
triangle has none. -/
def feuerbach? (a b c : K × K) : Option (K × K) :=
  ofRatios? (fun x y z =>
    ((y + z - x) * ((y - z) * (y - z)), (z + x - y) * ((z - x) * (z - x)),
      (x + y - z) * ((x - y) * (x - y)))) a b c

/-- The incenter (`incenter?`) of a triangle whose field holds it. -/
def incenter (a b c : K × K) (h : (incenter? a b c).isSome = true := by geo_exists) : K × K :=
  (incenter? a b c).get h

/-- The excenter opposite to `a` (`excenter?`) of a triangle whose field holds it. -/
def excenter (a b c : K × K) (h : (excenter? a b c).isSome = true := by geo_exists) : K × K :=
  (excenter? a b c).get h

/-- The point of Gergonne (`gergonne?`) of a triangle whose field holds it. -/
def gergonne (a b c : K × K) (h : (gergonne? a b c).isSome = true := by geo_exists) : K × K :=
  (gergonne? a b c).get h

/-- The point of Nagel (`nagel?`) of a triangle whose field holds it. -/
def nagel (a b c : K × K) (h : (nagel? a b c).isSome = true := by geo_exists) : K × K :=
  (nagel? a b c).get h

/-- The center of Spieker (`spieker?`) of a triangle whose field holds it. -/
def spieker (a b c : K × K) (h : (spieker? a b c).isSome = true := by geo_exists) : K × K :=
  (spieker? a b c).get h

/-- The mittenpunkt (`mittenpunkt?`) of a triangle whose field holds it. -/
def mittenpunkt (a b c : K × K) (h : (mittenpunkt? a b c).isSome = true := by geo_exists) :
    K × K := (mittenpunkt? a b c).get h

/-- The point of Feuerbach (`feuerbach?`) of a triangle whose field holds it. -/
def feuerbach (a b c : K × K) (h : (feuerbach? a b c).isSome = true := by geo_exists) : K × K :=
  (feuerbach? a b c).get h

/-! ### Circles -/

/-- The circle about the point `o`, if there is one, that touches the line through `b` and `c`. -/
def Impl.touching (o : Option (K × K)) (b c : K × K) : Circ K :=
  match o with
  | some o => ⟨o, foot o b c⟩
  | none => ⟨b, b⟩

/-- The circle inside the triangle that touches its three sides. Its point `through` is the point
where it touches the side from `b` to `c`. -/
def incircle (a b c : K × K) : Circ K := Impl.touching (incenter? a b c) b c

/-- The circle that touches the side from `b` to `c` from the outside, and the lines of the two
other sides. Its point `through` is the point where it touches that side. -/
def excircle (a b c : K × K) : Circ K := Impl.touching (excenter? a b c) b c

/-- The nine-point circle: it goes through the middles of the sides, the feet of the altitudes, and
the middles between the vertices and the orthocenter. -/
def ninePointCircle (a b c : K × K) : Circ K :=
  circumcircle (midpoint b c) (midpoint c a) (midpoint a b)

/-- The circle of Spieker: the incircle of the medial triangle. -/
def spiekerCircle (a b c : K × K) : Circ K :=
  incircle (midpoint b c) (midpoint c a) (midpoint a b)

/-! ### Triangles from a triangle -/

/-- The triangle of the middles of the sides, each opposite to its vertex. -/
def medialTriangle (a b c : K × K) : Tri K := ⟨midpoint b c, midpoint c a, midpoint a b⟩

/-- The triangle of the feet of the altitudes. Three points of one line have none: the result is
then one point three times, for which `Tri.ok` is false. -/
def orthicTriangle (a b c : K × K) : Tri K :=
  if collinear a b c then ⟨a, a, a⟩ else ⟨foot a b c, foot b c a, foot c a b⟩

/-- The triangle of the middles between the vertices and the orthocenter. Three points of one line
have none: the result is then one point three times, for which `Tri.ok` is false. -/
def eulerTriangle (a b c : K × K) : Tri K :=
  match orthocenter? a b c with
  | none => ⟨a, a, a⟩
  | some h => (⟨a, b, c⟩ : Tri K).map (midpoint · h)

/-- The triangle of the tangents of the circumcircle at the vertices; `none` for a right triangle,
which has two parallel tangents. -/
def tangentialTriangle? (a b c : K × K) : Option (Tri K) := do
  let k := circumcircle a b c
  let (s, t, u) := (tangentAt k a, tangentAt k b, tangentAt k c)
  return ⟨← t.meet? u, ← u.meet? s, ← s.meet? t⟩

/-- The feet on the sides of the lines from the vertices through the point with the weights `u`, `v`
and `w`. No sum of two weights is zero. -/
def cevianTriangle (a b c : K × K) (u v w : K) : Tri K :=
  let z : K := zero
  ⟨barycentric a b c z v w, barycentric a b c u z w, barycentric a b c u v z⟩

/-- The feet of the symmedians: the lines from the vertices through the symmedian point. -/
def symmedialTriangle (a b c : K × K) : Tri K :=
  cevianTriangle a b c (radiusSq b c) (radiusSq c a) (radiusSq a b)

/-- The feet of the bisectors of the angles. -/
def incentralTriangle? (a b c : K × K) : Option (Tri K) :=
  (sideRatios? a b c).map fun (x, y, z) => cevianTriangle a b c x y z

/-- The points where the incircle touches the sides. -/
def intouchTriangle? (a b c : K × K) : Option (Tri K) :=
  (incenter? a b c).map fun i => ⟨foot i b c, foot i c a, foot i a b⟩

/-- The three excenters, each opposite to its vertex. -/
def excentralTriangle? (a b c : K × K) : Option (Tri K) := do
  return ⟨← excenter? a b c, ← excenter? b c a, ← excenter? c a b⟩

/-- The points where the excircles touch the sides. -/
def extouchTriangle? (a b c : K × K) : Option (Tri K) := do
  return ⟨foot (← excenter? a b c) b c, foot (← excenter? b c a) c a, foot (← excenter? c a b) a b⟩

/-- The points where the excircles touch the nine-point circle. -/
def feuerbachTriangle? (a b c : K × K) : Option (Tri K) :=
  let touch := fun (x y z : K) =>
    (-((x + y + z) * ((y - z) * (y - z))), (x + y - z) * ((z + x) * (z + x)),
      (x + z - y) * ((x + y) * (x + y)))
  return ⟨← ofRatios? touch a b c, ← ofRatios? touch b c a, ← ofRatios? touch c a b⟩

/-! ### Polygons on a segment -/

/-- The square on the left of the segment from `a` to `b`: its vertices from `a`,
counterclockwise. -/
def squareOn (a b : K × K) : List (K × K) :=
  let h := vperp (vsub b a)
  [a, b, vadd b h, vadd a h]

/-- The rectangle on the left of the segment from `a` to `b` whose height is `k` times the
segment. -/
def rectangleOn (a b : K × K) (k : K) : List (K × K) :=
  let h := vsmul k (vperp (vsub b a))
  [a, b, vadd b h, vadd a h]

/-- The parallelogram with the consecutive vertices `a`, `b` and `c`. -/
def parallelogram (a b c : K × K) : List (K × K) := [a, b, c, vadd a (vsub c b)]

/-- The golden rectangle on the left of the segment from `a` to `b`, its longer side, when the field
holds the square root of 5. -/
def goldenRectangle? (a b : K × K) : Option (List (K × K)) :=
  (Scalar.sqrt? (Scalar.ofRat 5 : K)).map fun s =>
    rectangleOn a b (Scalar.ofRat (1 / 2) * (s - one))

/-- The regular polygon with `n` vertices about `o` whose first vertex is `v`, counterclockwise,
when the field holds the turns: 4 vertices in every field, 8 over `ℚ(√2)`, and 3, 6 and 12 over
`ℚ(√3)`. -/
def regularPolygon? (n : Nat) (o v : K × K) : Option (List (K × K)) :=
  if n < 3 then none
  else (List.range n).mapM fun (k : Nat) => rotate? ((k : Rat) / n) o v

/-- The regular polygon with `n` vertices on the left of the segment from `a` to `b`, its first
side, when the field holds the direction of its turns. -/
def regularPolygonOn? (n : Nat) (a b : K × K) : Option (List (K × K)) :=
  if n < 3 then none
  else do
    let u ← Scalar.unit? (K := K) (1 / n)
    let next := fun (p q : K × K) => rotateBy u q (vadd q (vsub q p))
    let go := (List.range (n - 2)).foldl (fun (acc, p, q) _ =>
      let r := next p q
      (r :: acc, q, r)) ([b, a], a, b)
    return go.1.reverse

/-- The third vertex of the equilateral triangle on the left of the segment from `a` to `b`, when
the field holds the square root of 3. -/
def equilateral? (a b : K × K) : Option (K × K) := rotate? (1 / 6) a b

/-- The third vertex of the triangle on the left of the segment from `a` to `b` with a right angle
at `b`, whose side from `b` is `k` times the segment. For `k = 3 / 4` the sides are in the ratio 3,
4, 5. -/
def rightTriangle (a b : K × K) (k : K) : K × K := vadd b (vsmul k (vperp (vsub b a)))

/-- The third vertex of the triangle on the left of the segment from `a` to `b` with a right angle
at `b` and an angle of a sixth of a turn at `a`: half of an equilateral triangle, when the field
holds the square root of 3. -/
def halfEquilateral? (a b : K × K) : Option (K × K) :=
  (Scalar.sqrt? (Scalar.ofRat 3 : K)).map fun s => rightTriangle a b s

/-- The third vertex of the triangle on the left of the segment from `a` to `b`, its longest side,
with a right angle there and two equal sides. -/
def isoscelesRight (a b : K × K) : K × K :=
  let m := midpoint a b
  vadd m (vperp (vsub b m))

/-- The third vertex of the triangle on the left of the segment from `a` to `b` with the angle `s`
at `a` and the angle `t` at `b`, when the field holds the two directions. `none` for angles with
which the sides do not meet on the left. -/
def triangleOn? (a b : K × K) (s t : Turn) : Option (K × K) := do
  if s ≤ 0 || t ≤ 0 || 1 / 2 ≤ s + t then none
  else
    let x ← rotate? s a b
    let y ← rotate? (-t) b a
    lineMeet? a x b y

end PILean.Picture.Geo
