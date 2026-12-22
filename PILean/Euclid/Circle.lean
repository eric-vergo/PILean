/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Line

/-!
# Circles of a construction

A `Geo.Circ K` is a circle given by its center and a point of it. Then its center, its point and the
square of its radius are in the field `K` of the picture, also when its radius is not. The
constructions that give a circle, or a line of a circle, are here: the circle through three points,
the circle on a diameter, the circle of Apollonius, the circle orthogonal to a circle, tangents, the
polar of a point, the radical axis, the radical center, centers of similitude, and inversion.

Inversion takes a circle or a line to a circle or a line. `Geo.Cline K` is one of the two.

A construction that has no result gives a circle of radius zero (`Circ.ok` is false) or a line
through one point (`Line.ok` is false): a circle through three points of a line, a tangent from a
point inside the circle, a tangent whose square root is not in the field. A picture that draws one
has a problem (`PILean.Euclid.Draw`).

## Order

Tangents come in the order of `tangentPoints?`: the first touches on the left of the direction from
the center to the point. The first common tangent of two circles touches on the left of the
direction from the first center to the second.

## Main definitions

* `Geo.Circ`, `Circ.sq`, `Circ.ok`, `Circ.contains`, `Circ.power`, `Circ.at_`, `Circ.around`.
* `circumcircle`, `circleOnDiameter`, `apollonius`, `orthogonalCircle`.
* `tangentAt`, `tangents`, `outerTangents`, `innerTangents`, `polar`, `pole?`.
* `radicalAxis`, `radicalCenter?`, `outerSimilitude?`, `innerSimilitude?`, `midArc?`.
* `Line.meets?`, `Circ.meets?`, `Circ.touches`, `Circ.orthogonal`.
* `invert`, `Cline`, `Cline.invert`, `Circ.invert`, `Line.invert`.
-/

namespace PILean.Picture.Geo

open Vec

variable {K : Type} [Scalar K]

/-- A circle, given by its center and a point of it. -/
structure Circ (K : Type) where
  /-- The center. -/
  center : K × K
  /-- A point of the circle. -/
  through : K × K
  deriving DecidableEq, Repr, Inhabited

namespace Circ

/-- The square of the radius. -/
def sq (c : Circ K) : K := radiusSq c.center c.through

/-- True if the radius is not zero. A construction without a result gives a circle for which this is
false. -/
def ok (c : Circ K) : Bool := !Scalar.isZero c.sq

/-- True if the point `x` is on the circle. -/
def contains (c : Circ K) (x : K × K) : Bool := onCircle x c.center c.sq

/-- The power of the point `x`: the square of its distance from the center, less the square of the
radius. It is zero on the circle and negative inside. -/
def power (c : Circ K) (x : K × K) : K := radiusSq c.center x - c.sq

/-- The point of the circle at the parameter `t`: the point `through` turned counterclockwise by the
angle whose half has the tangent `t`. The point is in the field for every `t` of the field. -/
def at_ (c : Circ K) (t : K) : K × K :=
  let n := one + t * t
  rotateBy ((one - t * t) / n, (Scalar.ofRat 2 * t) / n) c.center c.through

/-- Exact points once around the circle, counterclockwise from the point `through`: `n` points in
each quarter, at equal steps of the parameter of `Circ.at_`. -/
def around (c : Circ K) (n : Nat) : List (K × K) :=
  let quarter := (List.range n).map fun (k : Nat) => c.at_ (Scalar.ofRat ((k : Rat) / n))
  (List.range 4).flatMap fun q =>
    quarter.map fun x => (List.range q).foldl (fun x _ => vadd c.center (vperp (vsub x c.center))) x

/-- The circle with its center and its point mapped. For a similarity of the plane it is the image
of the circle. -/
def map (f : K × K → K × K) (c : Circ K) : Circ K := ⟨f c.center, f c.through⟩

/-- True if the two circles meet at right angles. -/
def orthogonal (c d : Circ K) : Bool := keq (radiusSq c.center d.center) (c.sq + d.sq)

/-- True if the two circles touch, from the outside or from the inside: they have exactly one common
point. The test needs no square root. -/
def touches (c d : Circ K) : Bool :=
  let v := radiusSq c.center d.center
  let s := v - c.sq - d.sq
  !Scalar.isZero v && Scalar.isZero (s * s - Scalar.ofRat 4 * c.sq * d.sq)

/-- The two points of two circles, first the point on the left of the direction from the center of
`c` to the center of `d`; one point two times when the circles touch. `none` when they do not meet,
or when the field does not hold the square root. -/
def meets? (c d : Circ K) : Option ((K × K) × (K × K)) :=
  match circleCircle? c.center c.sq d.center d.sq with
  | some [x] => some (x, x)
  | some [x, y] => some (x, y)
  | _ => none

/-- The two points of two circles that meet (`Circ.meets?`). -/
def meets (c d : Circ K) (h : (c.meets? d).isSome = true := by geo_exists) :
    (K × K) × (K × K) := (c.meets? d).get h

end Circ

/-- The two points of a line and a circle, in the direction of the line; one point two times for a
tangent. `none` when they do not meet, or when the field does not hold the square root. -/
def Line.meets? (l : Line K) (c : Circ K) : Option ((K × K) × (K × K)) :=
  match lineCircle? l.p l.q c.center c.sq with
  | some [x] => some (x, x)
  | some [x, y] => some (x, y)
  | _ => none

/-- The two points of a line and a circle that meet (`Line.meets?`). -/
def Line.meets (l : Line K) (c : Circ K) (h : (l.meets? c).isSome = true := by geo_exists) :
    (K × K) × (K × K) := (l.meets? c).get h

/-- True if the line touches the circle: the square of the distance from the center is the square of
the radius. -/
def Line.touches (l : Line K) (c : Circ K) : Bool :=
  let s := l.side c.center
  l.ok && keq (s * s) (c.sq * vnormSq l.dir)

/-! ### Constructions that give a circle -/

/-- The circle through three points. Three points of one line have no circle. -/
def circumcircle (a b c : K × K) : Circ K :=
  if collinear a b c then ⟨a, a⟩ else ⟨circumcenter a b c, a⟩

/-- The circle with the diameter from `a` to `b`. -/
def circleOnDiameter (a b : K × K) : Circ K := ⟨midpoint a b, a⟩

/-- The circle of Apollonius: the points whose distance from `a` is `k` times their distance from
`b`. For `k = 1` the locus is the perpendicular bisector, and there is no circle. -/
def apollonius (a b : K × K) (k : K) : Circ K :=
  let outer := one - k
  if Scalar.isZero outer || Scalar.isZero (one + k) then ⟨a, a⟩
  else
    let x := vsmul (one / (one + k)) (vadd a (vsmul k b))
    let y := vsmul (one / outer) (vsub a (vsmul k b))
    ⟨midpoint x y, x⟩

/-- The circle through `x` and `y` that is orthogonal to the circle `c`. There is none when the
center of `c` is on the line through `x` and `y`. -/
def orthogonalCircle (c : Circ K) (x y : K × K) : Circ K :=
  let u := vsub x c.center
  let v := vsub y c.center
  let d := Scalar.ofRat 2 * vcross u v
  if Scalar.isZero d then ⟨x, x⟩
  else
    let a := vnormSq u + c.sq
    let b := vnormSq v + c.sq
    ⟨vadd c.center ((a * v.2 - b * u.2) / d, (b * u.1 - a * v.1) / d), x⟩

/-! ### Tangents, polars and the radical axis -/

/-- The tangent of the circle at its point `x`. -/
def tangentAt (c : Circ K) (x : K × K) : Line K := ⟨x, vadd x (vperp (vsub x c.center))⟩

/-- The tangents of the circle from the point `x`: each line goes from `x` to the point where it
touches the circle. For a point of the circle the two are the tangent at `x`. There are none for a
point inside the circle, and none when the field does not hold the square root. -/
def tangents (c : Circ K) (x : K × K) : Line K × Line K :=
  match tangentPoints? x c.center c.sq with
  | some [_] => (tangentAt c x, tangentAt c x)
  | some [s, t] => (⟨x, s⟩, ⟨x, t⟩)
  | _ => (⟨x, x⟩, ⟨x, x⟩)

/-- The common tangents of two circles that touch them at the ends of parallel radii (`sign = 1`) or
of opposite radii (`sign = -1`), from the point on `c` to the point on `d`. -/
def Impl.commonTangents (sign : K) (c d : Circ K) : Line K × Line K :=
  let none' : Line K × Line K := (⟨c.center, c.center⟩, ⟨c.center, c.center⟩)
  let v := vsub d.center c.center
  let n := vnormSq v
  if Scalar.isZero n || Scalar.isZero c.sq then none'
  else match Scalar.sqrt? (c.sq * d.sq) with
    | none => none'
    | some m =>
      -- the radius of `c` to the point has the product `c.sq - sign m` with `v`
      let m := sign * m
      let a := c.sq - m
      match Scalar.sqrt? (c.sq * n - a * a) with
      | none => none'
      | some h =>
        let radius := fun (h : K) => vsmul (one / n) (vadd (vsmul a v) (vsmul h (vperp v)))
        let line := fun (r : K × K) =>
          (⟨vadd c.center r, vadd d.center (vsmul (m / c.sq) r)⟩ : Line K)
        (line (radius h), line (radius (-h)))

/-- The outer common tangents of two circles, each from its point on `c` to its point on `d`. There
are none for a circle inside the other, or when the field does not hold a square root. -/
def outerTangents (c d : Circ K) : Line K × Line K := Impl.commonTangents one c d

/-- The inner common tangents of two circles, which cross between them, each from its point on `c`
to its point on `d`. There are none for two circles that meet, or when the field does not hold a
square root. -/
def innerTangents (c d : Circ K) : Line K × Line K := Impl.commonTangents (-one) c d

/-- The polar of the point `x` for the circle: the line through the points of contact of the
tangents from `x`. It is in the field also when the points of contact are not. The center has no
polar. -/
def polar (c : Circ K) (x : K × K) : Line K :=
  let v := vsub x c.center
  let n := vnormSq v
  if Scalar.isZero n then ⟨x, x⟩
  else
    let m := vadd c.center (vsmul (c.sq / n) v)
    ⟨m, vadd m (vperp v)⟩

/-- The pole of the line for the circle: the point whose polar is the line. `none` for a line
through the center. -/
def pole? (c : Circ K) (l : Line K) : Option (K × K) :=
  let f := l.foot c.center
  let v := vsub f c.center
  let n := vnormSq v
  if Scalar.isZero n || !l.ok then none else some (vadd c.center (vsmul (c.sq / n) v))

/-- The radical axis of two circles: the points with one power for the two circles. For circles that
meet, it is the line through the points where they meet, also when the field does not hold those
points. Circles with one center have none. -/
def radicalAxis (c d : Circ K) : Line K :=
  let v := vsub d.center c.center
  let n := vnormSq v
  if Scalar.isZero n then ⟨c.center, c.center⟩
  else
    let t := (n + c.sq - d.sq) / (Scalar.ofRat 2 * n)
    let m := vadd c.center (vsmul t v)
    let h := vsmul (Scalar.ofRat (1 / 2)) (vperp v)
    ⟨vsub m h, vadd m h⟩

/-- The radical center of three circles: the point with one power for the three circles. `none` when
the centers are on one line. -/
def radicalCenter? (c d e : Circ K) : Option (K × K) := (radicalAxis c d).meet? (radicalAxis c e)

/-- The radical center of three circles whose centers are not on one line. -/
def radicalCenter (c d e : Circ K) (h : (radicalCenter? c d e).isSome = true := by geo_exists) :
    K × K := (radicalCenter? c d e).get h

/-- The outer center of similitude of two circles: the outer common tangents go through it. `none`
for circles of one radius, or when the field does not hold the ratio of the radii. -/
def outerSimilitude? (c d : Circ K) : Option (K × K) := do
  let m ← Scalar.sqrt? (c.sq * d.sq)
  let s := c.sq - m
  if Scalar.isZero s then none
  else return vsmul (one / s) (vsub (vsmul c.sq d.center) (vsmul m c.center))

/-- The inner center of similitude of two circles: the inner common tangents go through it. `none`
when the field does not hold the ratio of the radii. -/
def innerSimilitude? (c d : Circ K) : Option (K × K) := do
  let m ← Scalar.sqrt? (c.sq * d.sq)
  let s := c.sq + m
  if Scalar.isZero s then none
  else return vsmul (one / s) (vadd (vsmul c.sq d.center) (vsmul m c.center))

/-- The middle of the shorter arc from `a` to `b` of the circle about `o` through `a`, when the
field holds it. `none` for the ends of a diameter. -/
def midArc? (o a b : K × K) : Option (K × K) :=
  let s := vadd (vsub a o) (vsub b o)
  let n := vnormSq s
  if Scalar.isZero n then none
  else (Scalar.sqrt? (radiusSq o a / n)).map fun k => vadd o (vsmul k s)

/-! ### Inversion -/

/-- The image of `x` under the inversion in the circle `c`: the point of the ray from the center to
`x` whose distance from the center, times that of `x`, is the square of the radius. The center has
no image, and the function gives the center for it. -/
def invert (c : Circ K) (x : K × K) : K × K :=
  let v := vsub x c.center
  vadd c.center (vsmul (c.sq / vnormSq v) v)

/-- A circle or a line. -/
inductive Cline (K : Type) where
  /-- A circle. -/
  | circle (c : Circ K)
  /-- A line. -/
  | line (l : Line K)
  deriving DecidableEq, Repr, Inhabited

instance {K : Type} : Coe (Circ K) (Cline K) := ⟨.circle⟩
instance {K : Type} : Coe (Line K) (Cline K) := ⟨.line⟩

namespace Cline

/-- True if the circle or the line is one (`Circ.ok`, `Line.ok`). -/
def ok : Cline K → Bool
  | .circle c => c.ok
  | .line l => l.ok

/-- True if the point `x` is on the circle or the line. -/
def contains : Cline K → K × K → Bool
  | .circle c, x => c.contains x
  | .line l, x => l.contains x

/-- The image of a circle or a line under the inversion in the circle `c`. A line through the center
is its own image; another line goes to a circle through the center; a circle through the center goes
to a line; another circle goes to a circle. -/
def invert (c : Circ K) : Cline K → Cline K
  | .line l =>
    if l.contains c.center then .line l
    else .circle (circleOnDiameter c.center (Geo.invert c (l.foot c.center)))
  | .circle d =>
    let w := vsub d.center c.center
    let p := d.power c.center
    if Scalar.isZero p then
      -- the image is perpendicular to the line of the centers, through the image of the far point
      let m := Geo.invert c (vadd d.center w)
      .line ⟨m, vadd m (vperp w)⟩
    else
      let k := c.sq / p
      .circle ⟨vadd c.center (vsmul k w),
        vadd c.center (vsmul k (vsub d.through c.center))⟩

end Cline

/-- The image of the circle `d` under the inversion in the circle `c`: a circle, or a line when `d`
goes through the center of `c` (`Cline.invert`). -/
def Circ.invert (c d : Circ K) : Cline K := Cline.invert c (.circle d)

/-- The image of the line `l` under the inversion in the circle `c`: a circle through the center of
`c`, or `l` when it goes through that center (`Cline.invert`). -/
def Line.invert (c : Circ K) (l : Line K) : Cline K := Cline.invert c (.line l)

end PILean.Picture.Geo
