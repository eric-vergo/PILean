/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Basic

/-!
# Exact geometry in the field of a picture

Constructions on world points `K × K` over any field of numbers `K` with a `Scalar` instance. A
construction that needs only the operations of a field is a total function (`midpoint`, `foot`,
`circumcenter`, `reflectLine`, …). A construction that can fail to exist, or that needs a square
root or a direction that the field may not hold, gives an `Option`:

* `lineMeet?` is `none` for parallel lines.
* `rotate?` is `none` for a turn whose direction the field does not hold (`Scalar.unit?`).
* `lineCircle?`, `circleCircle?` and `tangentPoints?` give `none` when the meeting points need a
  square root that the field does not hold (`Scalar.sqrt?`), and `some` list of the points
  otherwise: no point, one point of tangency, or two points.

A circle is given by its center and the square of its radius, which is in the field for every
circle through a point of the field (`radiusSq`).

## The order of meeting points

* `lineCircle? a b o q`: in the direction from `a` to `b`.
* `circleCircle? o₁ q₁ o₂ q₂`: first the point on the left of the direction from `o₁` to `o₂`.
* `tangentPoints? p o q`: first the point on the left of the direction from `o` to `p`.

## Main definitions

* `midpoint`, `between`, `foot`, `perpThrough`, `parallelThrough`, `lineMeet?`.
* `reflectPoint`, `reflectLine`, `homothety`, `quarterTurn`, `rotate?`.
* `centroid`, `circumcenter`, `orthocenter`.
* `foot?`, `reflectLine?`, `circumcenter?`, `orthocenter?`: the same, with `none` when there is
  no result.
* `radiusSq`, `lineCircle?`, `circleCircle?`, `tangentPoints?`.
* `isRightAngle`, `collinear`, `onCircle`.
* `sameLengths`, `sameAngles`, `Claim.holds`: the properties that a mark of geometry states.
-/

namespace PILean.Picture

open Vec

namespace Geo

variable {K : Type} [Scalar K]

/-! ### Points and lines -/

/-- The middle of two points. -/
def midpoint (p q : K × K) : K × K := vlerp p q (1 / 2)

/-- The point `t` of the way from `p` to `q`, for `t` in the field. -/
def between (p q : K × K) (t : K) : K × K := (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))

/-- The foot of the perpendicular from `p` to the line through `a` and `b`, which are two different
points (`foot?` tests this). -/
def foot (p a b : K × K) : K × K :=
  let d := vsub b a
  let t := vdot (vsub p a) d / vdot d d
  (a.1 + t * d.1, a.2 + t * d.2)

/-- A second point of the perpendicular through `p` to the line through `a` and `b`: `p` moved by
`b - a` turned a quarter turn counterclockwise. -/
def perpThrough (p a b : K × K) : K × K := vadd p (vperp (vsub b a))

/-- A second point of the parallel through `p` to the line through `a` and `b`. -/
def parallelThrough (p a b : K × K) : K × K := vadd p (vsub b a)

/-- The point where the line through `a` and `b` meets the line through `c` and `d`; `none` when
the lines are parallel or one of them is not a line. -/
def lineMeet? (a b c d : K × K) : Option (K × K) :=
  let u := vsub b a
  let v := vsub d c
  let den := vcross u v
  if Scalar.isZero den then none
  else
    let t := vcross (vsub c a) v / den
    some (a.1 + t * u.1, a.2 + t * u.2)

/-- The parameters `(t, s)` of the point where the line `a + t (b - a)` meets the line
`c + s (d - c)`; `none` when the lines are parallel. -/
def lineMeetParams? (a b c d : K × K) : Option (K × K) :=
  let u := vsub b a
  let v := vsub d c
  let den := vcross u v
  if Scalar.isZero den then none
  else some (vcross (vsub c a) v / den, vcross (vsub c a) u / den)

/-- The point at the parameter `t` of the quadratic Bézier curve from `a` to `b` with the control
point `c`, by the construction of de Casteljau: exact in the field. -/
def quadPoint (a c b : K × K) (t : K) : K × K :=
  between (between a c t) (between c b t) t

/-- The point at the parameter `t` of the cubic Bézier curve from `a` to `b` with the control
points `c₁` and `c₂`, by the construction of de Casteljau: exact in the field. -/
def cubicPoint (a c₁ c₂ b : K × K) (t : K) : K × K :=
  between (quadPoint a c₁ c₂ t) (quadPoint c₁ c₂ b t) t

/-! ### Transformations of a point -/

/-- The point `p` reflected in the point `o`. -/
def reflectPoint (p o : K × K) : K × K := (o.1 + o.1 - p.1, o.2 + o.2 - p.2)

/-- The point `p` reflected in the line through `a` and `b`, which are two different points
(`reflectLine?` tests this). -/
def reflectLine (p a b : K × K) : K × K := reflectPoint p (foot p a b)

/-- The point `p` under the homothety of the center `o` and the ratio `k`. -/
def homothety (o : K × K) (k : K) (p : K × K) : K × K :=
  (o.1 + k * (p.1 - o.1), o.2 + k * (p.2 - o.2))

/-- The point `p` turned about `o` so that the direction `(1, 0)` goes to the unit vector `u`. -/
def rotateBy (u : K × K) (o p : K × K) : K × K :=
  let v := vsub p o
  (o.1 + (u.1 * v.1 - u.2 * v.2), o.2 + (u.2 * v.1 + u.1 * v.2))

/-- The point `p` turned `n` quarter turns counterclockwise about `o`: exact in every field. -/
def quarterTurn (n : Int) (o p : K × K) : K × K :=
  let v := vsub p o
  match n % 4 with
  | 0 => p
  | 1 => vadd o (vperp v)
  | 2 => vsub o v
  | _ => vsub o (vperp v)

/-- The point `p` turned by the turn `t` about `o`, when the field holds the direction of `t`. -/
def rotate? (t : Turn) (o p : K × K) : Option (K × K) :=
  (Scalar.unit? (K := K) t).map fun u => rotateBy u o p

/-! ### Centers of a triangle -/

/-- The centroid of a triangle. -/
def centroid (a b c : K × K) : K × K :=
  let third : K := Scalar.ofRat (1 / 3)
  (third * (a.1 + b.1 + c.1), third * (a.2 + b.2 + c.2))

/-- The center of the circle through three points that are not on one line (`circumcenter?` tests
this). -/
def circumcenter (a b c : K × K) : K × K :=
  let two : K := Scalar.ofRat 2
  let d := two * (a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2))
  let (na, nb, nc) := (vdot a a, vdot b b, vdot c c)
  ((na * (b.2 - c.2) + nb * (c.2 - a.2) + nc * (a.2 - b.2)) / d,
   (na * (c.1 - b.1) + nb * (a.1 - c.1) + nc * (b.1 - a.1)) / d)

/-- The point where the altitudes of a triangle meet. Its vertices are not on one line
(`orthocenter?` tests this). -/
def orthocenter (a b c : K × K) : K × K :=
  let o := circumcenter a b c
  let two : K := Scalar.ofRat 2
  (a.1 + b.1 + c.1 - two * o.1, a.2 + b.2 + c.2 - two * o.2)

/-! ### Tests -/

/-- True if the rays from `v` to `a` and to `b` make a right angle. A side that is a point makes no
angle. -/
def isRightAngle (a v b : K × K) : Bool :=
  Scalar.isZero (vdot (vsub a v) (vsub b v)) && !veq a v && !veq b v

/-- True if the three points are on one line. -/
def collinear (a b c : K × K) : Bool := Scalar.isZero (vcross (vsub b a) (vsub c a))

/-- The square of the radius of the circle about `o` through `p`. -/
def radiusSq (o p : K × K) : K := vnormSq (vsub p o)

/-- True if `p` is on the circle about `o` with the square radius `q`. -/
def onCircle (p o : K × K) (q : K) : Bool := keq (radiusSq o p) q

/-! ### Constructions that can have no result

`foot`, `reflectLine`, `circumcenter` and `orthocenter` are total: for points that give no result
(a line through one point, three points on one line) they divide by zero, which is zero in the
fields of the core, and give a point without a meaning. The variants here give `none` then. -/

/-- The foot of the perpendicular from `p` to the line through `a` and `b`; `none` when `a` and
`b` are one point. -/
def foot? (p a b : K × K) : Option (K × K) :=
  if Scalar.isZero (vnormSq (vsub b a)) then none else some (foot p a b)

/-- The point `p` reflected in the line through `a` and `b`; `none` when `a` and `b` are one
point. -/
def reflectLine? (p a b : K × K) : Option (K × K) :=
  if Scalar.isZero (vnormSq (vsub b a)) then none else some (reflectLine p a b)

/-- The center of the circle through three points; `none` when they are on one line. -/
def circumcenter? (a b c : K × K) : Option (K × K) :=
  if collinear a b c then none else some (circumcenter a b c)

/-- The point where the altitudes of a triangle meet; `none` when its vertices are on one line. -/
def orthocenter? (a b c : K × K) : Option (K × K) :=
  if collinear a b c then none else some (orthocenter a b c)

/-! ### Circles -/

/-- The points where the line through `a` and `b` meets the circle about `o` with the square
radius `q`, in the direction from `a` to `b`. `none` when the points need a square root that the
field does not hold. -/
def lineCircle? (a b o : K × K) (q : K) : Option (List (K × K)) :=
  let v := vsub b a
  let w := vsub a o
  let A := vdot v v
  let B := vdot v w
  let C := vdot w w - q
  let disc := B * B - A * C
  if Scalar.isZero A then some []
  else if Scalar.isZero disc then some [between a b (-B / A)]
  else if Scalar.pos disc then
    (Scalar.sqrt? disc).map fun s => [between a b ((-B - s) / A), between a b ((-B + s) / A)]
  else some []

/-- The parameters along the line from `a` to `b` of the points of `lineCircle?`, in order. -/
def lineCircleParams? (a b o : K × K) (q : K) : Option (List K) :=
  let v := vsub b a
  let w := vsub a o
  let A := vdot v v
  let B := vdot v w
  let C := vdot w w - q
  let disc := B * B - A * C
  if Scalar.isZero A then some []
  else if Scalar.isZero disc then some [-B / A]
  else if Scalar.pos disc then (Scalar.sqrt? disc).map fun s => [(-B - s) / A, (-B + s) / A]
  else some []

/-- The points where the circle about `o₁` with the square radius `q₁` meets the circle about `o₂`
with the square radius `q₂`: first the point on the left of the direction from `o₁` to `o₂`.
`none` when the points need a square root that the field does not hold. Two circles with one
center have no meeting point here. -/
def circleCircle? (o₁ : K × K) (q₁ : K) (o₂ : K × K) (q₂ : K) : Option (List (K × K)) :=
  let v := vsub o₂ o₁
  let d2 := vdot v v
  if Scalar.isZero d2 then some []
  else
    let two : K := Scalar.ofRat 2
    let a := (q₁ - q₂ + d2) / (two * d2)
    let h2 := q₁ / d2 - a * a
    let m := (o₁.1 + a * v.1, o₁.2 + a * v.2)
    let n := vperp v
    if Scalar.isZero h2 then some [m]
    else if Scalar.pos h2 then
      (Scalar.sqrt? h2).map fun h =>
        [(m.1 + h * n.1, m.2 + h * n.2), (m.1 - h * n.1, m.2 - h * n.2)]
    else some []

/-- The points where the tangents from `p` touch the circle about `o` with the square radius `q`:
first the point on the left of the direction from `o` to `p`. There is no point when `p` is
inside the circle, and the point `p` when it is on the circle. `none` when the points need a
square root that the field does not hold. -/
def tangentPoints? (p o : K × K) (q : K) : Option (List (K × K)) :=
  let m := midpoint o p
  circleCircle? o q m (radiusSq m o)

end Geo

open Geo

variable {K : Type} [Scalar K]

/-! ### Properties that a mark states -/

/-- True if the segments have one length: the squares of the lengths are equal, and not zero. -/
def sameLengths : List ((K × K) × (K × K)) → Bool
  | [] => true
  | s :: ss => !Scalar.isZero (radiusSq s.1 s.2) &&
      ss.all fun t => keq (radiusSq t.1 t.2) (radiusSq s.1 s.2)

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

/-- True if the points have the property. -/
def Claim.holds : Claim (K × K) → Bool
  | .equalLengths segs => sameLengths segs
  | .equalAngles angles => sameAngles angles
  | .equalArcs arcs => sameLengths (arcs.flatMap fun s => [(s.1, s.2.1), (s.1, s.2.2)]) &&
      sameAngles (arcs.map fun s => (s.2.1, s.1, s.2.2))
  | .rightAngle a v b => isRightAngle a v b

/-- The property in words, as the object of "marks". -/
def Claim.what {P : Type} : Claim P → String
  | .equalLengths _ => "equal lengths"
  | .equalAngles _ => "equal angles"
  | .equalArcs _ => "equal arcs"
  | .rightAngle .. => "a right angle"

end PILean.Picture
