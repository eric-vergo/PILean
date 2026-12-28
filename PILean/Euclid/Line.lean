/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Geometry

/-!
# Lines of a construction

A `Geo.Line K` is a line given by two different points of it, in the field `K` of a picture. The
constructions of Euclid that give a line are here: the perpendicular and the parallel through a
point, the perpendicular bisector, the two bisectors of an angle, and the altitude, the median and
the Euler line of a triangle.

A construction that has no result gives a line through one point (`Line.ok` is false): the
perpendicular bisector of a point and itself, or a bisector whose square root is not in the field. A
picture that draws such a line has a problem, so nothing wrong is drawn (`PILean.Euclid.Draw`).

A construction that gives a point and can fail has two forms: `name?` gives an `Option`, and `name`
takes a proof that the point exists, which the kernel finds by evaluation (`geo_exists`). So
`Line.meet l m` does not compile for two parallel lines.

The bisectors of an angle with the sides `a` and `b` need the square root of `a² b²` only, not the
two lengths, so they are in the field more often than the lengths are.

## Main definitions

* `Geo.Line`, `Line.ok`, `Line.contains`, `Line.parallel`, `Line.perpendicular`.
* `Line.meet?`, `Line.meet`, `Line.foot`, `Line.reflect`, `Line.within?`.
* `perpendicular`, `parallel`, `perpBisector`, `bisector`, `outerBisector`.
* `altitude`, `median`, `eulerLine`.
* `harmonicConjugate?`, `atDistance?`, `goldenPoint?`.
-/

namespace PILean.Picture

/-- Proves by evaluation in the kernel that a construction has a result. It is the default proof of
the constructions `name` that have a form `name?`. -/
macro "geo_exists" : tactic => `(tactic| first
  | decide +kernel
  | decide +kernel +revert
  | fail "the construction has no result here: the data are degenerate, the field of the picture \
      does not hold a square root that it needs, or the data are not closed terms (then use the \
      form of the construction that gives an Option)")

namespace Geo

open Vec

variable {K : Type} [Scalar K]

/-- A line, given by two points of it. -/
structure Line (K : Type) where
  /-- The first point. -/
  p : K × K
  /-- The second point. -/
  q : K × K
  deriving DecidableEq, Repr, Inhabited

namespace Line

/-- The direction of the line, from its first point to its second. -/
def dir (l : Line K) : K × K := vsub l.q l.p

/-- True if the two points of the line are different. A construction without a result gives a line
for which this is false. -/
def ok (l : Line K) : Bool := !Scalar.isZero (vnormSq l.dir)

/-- True if the point `x` is on the line. -/
def contains (l : Line K) (x : K × K) : Bool := collinear l.p l.q x

/-- The value of the line at `x`: zero on the line, positive on its left. It is an affine function
of `x`. -/
def side (l : Line K) (x : K × K) : K := vcross l.dir (vsub x l.p)

/-- The square of the distance from `x` to the line. -/
def distSq (l : Line K) (x : K × K) : K := l.side x * l.side x / vnormSq l.dir

/-- True if the two lines have one direction. -/
def parallel (l m : Line K) : Bool := Scalar.isZero (vcross l.dir m.dir)

/-- True if the two lines are perpendicular. -/
def perpendicular (l m : Line K) : Bool := Scalar.isZero (vdot l.dir m.dir)

/-- The point `t` of the way from the first point of the line to the second. -/
def at_ (l : Line K) (t : K) : K × K := between l.p l.q t

/-- The point of two lines; `none` for parallel lines. -/
def meet? (l m : Line K) : Option (K × K) := lineMeet? l.p l.q m.p m.q

/-- The point of two lines that are not parallel. -/
def meet (l m : Line K) (h : (l.meet? m).isSome = true := by geo_exists) : K × K :=
  (l.meet? m).get h

/-- The foot of the perpendicular from `x` to the line. -/
def foot (l : Line K) (x : K × K) : K × K := Geo.foot x l.p l.q

/-- The point `x` reflected in the line. -/
def reflect (l : Line K) (x : K × K) : K × K := reflectLine x l.p l.q

/-- The line with each of its two points mapped. -/
def map (f : K × K → K × K) (l : Line K) : Line K := ⟨f l.p, f l.q⟩

/-- The part of the parameter interval `[t.1, t.2]` in which `a + t b` is not negative. -/
def cutParam (a b : K) (t : K × K) : Option (K × K) :=
  if Scalar.isZero b then if Scalar.pos (-a) then none else some t
  else
    let r := -a / b
    if Scalar.pos b then
      let lo := if klt t.1 r then r else t.1
      if klt lo t.2 then some (lo, t.2) else none
    else
      let hi := if klt r t.2 then r else t.2
      if klt t.1 hi then some (t.1, hi) else none

/-- The part of the parameter interval `[t.1, t.2]` of the line that is in the box with the corners
`lo` and `hi`. -/
def cutBox (l : Line K) (lo hi : K × K) (t : K × K) : Option (K × K) := do
  let d := l.dir
  let t ← cutParam (l.p.1 - lo.1) d.1 t
  let t ← cutParam (hi.1 - l.p.1) (-d.1) t
  let t ← cutParam (l.p.2 - lo.2) d.2 t
  cutParam (hi.2 - l.p.2) (-d.2) t

/-- The part of the line in the box with the corners `lo` and `hi`, as a line from its one end to
its other end; `none` when the line does not go through the inside of the box. The ends are exact:
each is on the line and on a side of the box. -/
def within? (l : Line K) (lo hi : K × K) : Option (Line K) := do
  let d := l.dir
  -- an interval of parameters that holds the box: the box is in the disk about `l.p` through its
  -- farthest corner, and `|t| |d| ≤ r` follows from `t² |d|² ≤ r²`, so `|t| ≤ 1 + r² / |d|²`
  if !l.ok then none
  else
    let far := fun (x : K × K) => vnormSq (vsub x l.p)
    let r := (far lo + far hi + far (lo.1, hi.2) + far (hi.1, lo.2)) / vnormSq d + one
    let t ← l.cutBox lo hi (-r, r)
    return ⟨l.at_ t.1, l.at_ t.2⟩

end Line

/-! ### Constructions that give a line -/

/-- The perpendicular through `x` to the line through `a` and `b`. -/
def perpendicular (x a b : K × K) : Line K := ⟨x, perpThrough x a b⟩

/-- The parallel through `x` to the line through `a` and `b`. -/
def parallel (x a b : K × K) : Line K := ⟨x, parallelThrough x a b⟩

/-- The perpendicular bisector of the segment from `a` to `b`: the points at equal distances from
`a` and from `b`. Its two points are the vertices, other than `a` and `b`, of the square with the
diagonal from `a` to `b`. -/
def perpBisector (a b : K × K) : Line K :=
  let m := midpoint a b
  let h := vsmul (Scalar.ofRat (1 / 2)) (vperp (vsub b a))
  ⟨vsub m h, vadd m h⟩

/-- The product of the lengths of two vectors, when the field holds it: the root of the product of
the squares. -/
def lengthProduct? (u v : K × K) : Option K :=
  let q := vnormSq u * vnormSq v
  if Scalar.isZero q then none else Scalar.sqrt? q

/-- The bisector of the angle at `v` from the ray to `a` to the ray to `b`: from `v` to the point
where it meets the segment from `a` to `b`. For opposite rays it is the perpendicular. When a side
is a point, or when the field does not hold the product of the lengths of the sides, there is no
result. -/
def bisector (a v b : K × K) : Line K :=
  let x := vsub a v
  let y := vsub b v
  match lengthProduct? x y with
  | none => ⟨v, v⟩
  | some ab =>
    -- `(|y| x + |x| y) / (|x| + |y|)`, with the numerator and the denominator times `|x|`
    let k := vnormSq x
    let s := ab + k
    let w := vsmul (one / s) (vadd (vsmul ab x) (vsmul k y))
    if Scalar.isZero s then ⟨v, v⟩
    else if veq w origin then ⟨v, vadd v (vperp x)⟩ else ⟨v, vadd v w⟩

/-- The bisector of the outer angle at `v`: the perpendicular through `v` to `bisector a v b`. -/
def outerBisector (a v b : K × K) : Line K :=
  let l := bisector a v b
  ⟨v, vadd v (vperp l.dir)⟩

/-- The altitude from the vertex `a` of a triangle to the line through `b` and `c`. There is no
result when `b` and `c` are one point. -/
def altitude (a b c : K × K) : Line K :=
  match foot? a b c with
  | none => ⟨a, a⟩
  | some f => if veq f a then perpendicular a b c else ⟨a, f⟩

/-- The median from the vertex `a` of a triangle to the middle of `b` and `c`. -/
def median (a b c : K × K) : Line K := ⟨a, midpoint b c⟩

/-- The Euler line of a triangle, from its circumcenter to its orthocenter. An equilateral triangle,
and three points on a line, have no Euler line. -/
def eulerLine (a b c : K × K) : Line K :=
  if collinear a b c then ⟨a, a⟩ else ⟨circumcenter a b c, orthocenter a b c⟩

/-! ### Points on a line -/

/-- The harmonic conjugate of `x` for `a` and `b`: the point of the line that divides the segment
from the outside in the ratio in which `x` divides it from the inside. `none` when the three points
are not on one line or when `x` is the middle of `a` and `b`. -/
def harmonicConjugate? (a b x : K × K) : Option (K × K) :=
  let d := vsub b a
  let n := vnormSq d
  if !collinear a b x || Scalar.isZero n then none
  else
    let t := vdot (vsub x a) d / n
    let den := Scalar.ofRat 2 * t - one
    if Scalar.isZero den then none else some (between a b (t / den))

/-- The point at the distance `r` from `p` toward `q`, when the field holds the length from `p` to
`q`. A negative `r` gives the point on the other side of `p`. -/
def atDistance? (p q : K × K) (r : K) : Option (K × K) :=
  let n := vnormSq (vsub q p)
  if Scalar.isZero n then none else (Scalar.sqrt? n).map fun s => between p q (r / s)

/-- The point that divides the segment from `a` to `b` in the golden ratio, the longer part first,
when the field holds the square root of 5. -/
def goldenPoint? (a b : K × K) : Option (K × K) :=
  (Scalar.sqrt? (Scalar.ofRat 5 : K)).map fun s =>
    between a b (Scalar.ofRat (1 / 2) * (s - one))

/-- The point with the weights `u`, `v` and `w` (barycentric coordinates) in the triangle `a`, `b`,
`c`. The weights need not have the sum one, but their sum is not zero. -/
def barycentric (a b c : K × K) (u v w : K) : K × K :=
  let s := u + v + w
  ((u * a.1 + v * b.1 + w * c.1) / s, (u * a.2 + v * b.2 + w * c.2) / s)

end Geo

end PILean.Picture
