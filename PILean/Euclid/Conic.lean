/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Circle
import PILean.Picture.Basic

/-!
# Conics and loci

A `Geo.Conic K` is the equation `a x² + b x y + c y² + d x + e y + f = 0` with its coefficients in
the field of the picture. The equation of the conic through five points, and of the conic with a
focus, a directrix and an eccentricity, is exact in every field, and so is the test that a point is
on it.

Two conics have an exact curve too. The parabola with a focus and a directrix is one quadratic
Bézier curve. A branch of a hyperbola with rational parameters is one conic segment. The ellipse is
`PILean.Picture.ellipse`, from two conjugate radii.

For a conic that is given by its equation, `Conic.points` gives exact points of the conic: the lines
through a point of the conic meet it in one more point, which is in the field. The curve between two
such points is an illustration, and so is the curve of a locus between its samples
(`PILean.Euclid.Draw`). A picture has more lines where the curve bends or leaves the box
(`Conic.drawnDirections`).

## Main definitions

* `Geo.Conic`, `Conic.eval`, `Conic.contains`, `Conic.tangent`, `Conic.center?`, `Conic.disc`.
* `Conic.through`, `Conic.ofFocus`, `Conic.ofCirc`.
* `Conic.second?`, `Conic.joined`, `Conic.pointsOn`, `Conic.points`.
* `Conic.drawnDirections`: the lines through a point of the conic that a picture uses;
  `Conic.complete`: the test that the picture shows each part of the conic inside the box.
* `Conic.flat`, `Conic.outside`: tests that an arc is near to its segment, or outside the box.
* `parabolaPath`, `hyperbolaPath`: exact arcs; `quadAt`: the points of a quadratic arc.
* `samples`: numbers at equal steps.
-/

namespace PILean.Picture

namespace Geo

open Vec

variable {K : Type} [Scalar K]

/-- The equation `a x² + b x y + c y² + d x + e y + f = 0`. -/
structure Conic (K : Type) where
  /-- The coefficient of `x²`. -/
  a : K
  /-- The coefficient of `x y`. -/
  b : K
  /-- The coefficient of `y²`. -/
  c : K
  /-- The coefficient of `x`. -/
  d : K
  /-- The coefficient of `y`. -/
  e : K
  /-- The constant. -/
  f : K
  deriving DecidableEq, Repr, Inhabited

namespace Conic

/-- The value of the left side of the equation at the point `p`. -/
def eval (q : Conic K) (p : K × K) : K :=
  q.a * (p.1 * p.1) + q.b * (p.1 * p.2) + q.c * (p.2 * p.2) + q.d * p.1 + q.e * p.2 + q.f

/-- True if the point `p` is on the conic. -/
def contains (q : Conic K) (p : K × K) : Bool := Scalar.isZero (q.eval p)

/-- The combination `s q + t r` of two equations. -/
def combine (s : K) (q : Conic K) (t : K) (r : Conic K) : Conic K :=
  ⟨s * q.a + t * r.a, s * q.b + t * r.b, s * q.c + t * r.c, s * q.d + t * r.d, s * q.e + t * r.e,
    s * q.f + t * r.f⟩

/-- The product of the equations of two lines: the pair of lines. -/
def ofLines (l m : Line K) : Conic K :=
  -- the equation of a line is `u x + v y + w = 0`
  let coeffs := fun (l : Line K) => (-l.dir.2, l.dir.1, l.dir.2 * l.p.1 - l.dir.1 * l.p.2)
  let (u, v, w) := coeffs l
  let (r, s, t) := coeffs m
  ⟨u * r, u * s + v * r, v * s, u * t + w * r, v * t + w * s, w * t⟩

/-- The conic through five points. It is a combination of two pairs of lines through the first four
points. When four of the points are on one line, the equation is zero everywhere or has no meaning
(`Conic.ok`). -/
def through (p₁ p₂ p₃ p₄ p₅ : K × K) : Conic K :=
  let q := ofLines ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  let r := ofLines ⟨p₁, p₃⟩ ⟨p₂, p₄⟩
  combine (r.eval p₅) q (-q.eval p₅) r

/-- The conic with the focus `o`, the directrix `l` and the eccentricity `ecc`: the points whose
distance from `o` is `ecc` times their distance from `l`. -/
def ofFocus (o : K × K) (l : Line K) (ecc : K) : Conic K :=
  let n := vnormSq l.dir
  let two : K := Scalar.ofRat 2
  let focal : Conic K := ⟨one, zero, one, -(two * o.1), -(two * o.2), vnormSq o⟩
  combine n focal (-(ecc * ecc)) (ofLines l l)

/-- The equation of a circle. -/
def ofCirc (c : Circ K) : Conic K :=
  let two : K := Scalar.ofRat 2
  ⟨one, zero, one, -(two * c.center.1), -(two * c.center.2), vnormSq c.center - c.sq⟩

/-- True if some coefficient of the equation is not zero. -/
def ok (q : Conic K) : Bool := [q.a, q.b, q.c, q.d, q.e, q.f].any fun x => !Scalar.isZero x

/-- The discriminant `b² - 4 a c`: negative for an ellipse, zero for a parabola, positive for a
hyperbola. -/
def disc (q : Conic K) : K := q.b * q.b - Scalar.ofRat 4 * q.a * q.c

/-- The gradient of the equation at the point `p`. -/
def gradient (q : Conic K) (p : K × K) : K × K :=
  let two : K := Scalar.ofRat 2
  (two * q.a * p.1 + q.b * p.2 + q.d, q.b * p.1 + two * q.c * p.2 + q.e)

/-- The tangent of the conic at its point `p`. A double point has none. -/
def tangent (q : Conic K) (p : K × K) : Line K := ⟨p, vadd p (vperp (q.gradient p))⟩

/-- The center of an ellipse or a hyperbola; `none` for a parabola. -/
def center? (q : Conic K) : Option (K × K) :=
  if Scalar.isZero q.disc then none
  else
    let two : K := Scalar.ofRat 2
    some ((two * q.c * q.d - q.b * q.e) / q.disc, (two * q.a * q.e - q.b * q.d) / q.disc)

/-- The other point of the conic on the line through its point `p` in the direction `u`. For the
direction of the tangent it is `p`. `none` for a direction in which the conic goes to infinity. -/
def second? (q : Conic K) (p u : K × K) : Option (K × K) :=
  let k := q.a * (u.1 * u.1) + q.b * (u.1 * u.2) + q.c * (u.2 * u.2)
  if Scalar.isZero k then none
  else some (vadd p (vsmul (-(vdot (q.gradient p) u) / k) u))

/-- The part of the second degree of the equation, as a bilinear form: `leading u u` is
`a u₁² + b u₁ u₂ + c u₂²`, which is zero for the directions in which the conic goes to infinity. -/
def leading (q : Conic K) (u v : K × K) : K :=
  q.a * (u.1 * v.1) + Scalar.ofRat (1 / 2) * q.b * (u.1 * v.2 + u.2 * v.1) + q.c * (u.2 * v.2)

/-- True if the conic does not go to infinity in the direction `u`, in the direction `v` or in a
direction between them. The signs at `u` and at `v` are not enough:
between two directions of one sign a hyperbola can go through infinity two times, and a parabola
one time, where the form is zero and does not change its sign. -/
def joined (q : Conic K) (u v : K × K) : Bool :=
  Scalar.pos (q.leading u u * q.leading v v) &&
    (Scalar.pos (-q.disc) || Scalar.pos (q.leading u u * q.leading u v))

/-- The direction number `k` of the `n + 1` directions of the lines through a point of a conic: the
vector `(1 - t², 2 t)` for `t = 2 k / n - 1`, which goes from -1 to 1 in equal steps. The directions
go over a half turn. -/
def direction (n k : Nat) : K × K :=
  let t : K := Scalar.ofRat ((2 * k : Rat) / n - 1)
  (one - t * t, Scalar.ofRat 2 * t)

/-- The directions `Conic.direction n k` for `k = 0, …, n`. -/
def directions (n : Nat) : List (K × K) := (List.range (n + 1)).map (direction n)

/-- The other points of the conic on the lines through its point `p` in the directions of the list.
There is a `none` where the conic goes to infinity, and where it goes through infinity between two
directions (`Conic.joined`), so the parts of the list are points of arcs of the conic. -/
def pointsOn (q : Conic K) (p : K × K) : List (K × K) → List (Option (K × K))
  | [] => []
  | [u] => [q.second? p u]
  | u :: v :: us =>
    if q.joined u v then q.second? p u :: pointsOn q p (v :: us)
    else q.second? p u :: none :: pointsOn q p (v :: us)

/-- Exact points of the conic, from its point `p`: the other points on `n` lines through `p` whose
directions go once around (`Conic.pointsOn`). -/
def points (q : Conic K) (p : K × K) (n : Nat) : List (Option (K × K)) :=
  q.pointsOn p (directions n)

/-- True if the equation is not that of two lines, of one line or of one point: the determinant of
its matrix, four times, is not zero. -/
def smooth (q : Conic K) : Bool :=
  !Scalar.isZero (Scalar.ofRat 4 * q.a * q.c * q.f + q.b * q.d * q.e - q.a * (q.e * q.e) -
    q.c * (q.d * q.d) - q.f * (q.b * q.b))

/-- The number without its sign. -/
def Impl.size (x : K) : K := if Scalar.pos x then x else -x

/-- A test that shows that the conic has no point in the box with the opposite corners `lo` and `hi`
on the lines through its point `p` in the directions from `u` to `v`.
On a line in a direction in which the conic nearly goes to infinity, the other point is far from
`p`. The test compares its distance with those of the corners of the box. -/
def misses (q : Conic K) (p lo hi u v : K × K) : Bool :=
  let d := vadd u v
  let g := q.gradient p
  let gu := vdot g u
  let gv := vdot g v
  let uv := Impl.size (q.leading u v)
  Scalar.pos (gu * gv) && [vdot u d, vdot v d].all fun m => Scalar.pos m &&
    [lo, hi, (lo.1, hi.2), (hi.1, lo.2)].all fun c =>
      -- a point `p + s u + t v` of the box has `m |s + t| ≤ far` for one of the corners `c`
      let far := Impl.size (vdot (vsub c p) d)
      [(gu, Impl.size (q.leading u u)), (gu, uv), (gv, uv),
        (gv, Impl.size (q.leading v v))].all fun (g, l) => Scalar.pos (m * Impl.size g - far * l)

/-- `Conic.misses` for the box of a picture. Without a box it is false. -/
def missesBox (q : Conic K) (p : K × K) (box : Option ((K × K) × (K × K))) (u v : K × K) : Bool :=
  match box with
  | none => false
  | some (lo, hi) => q.misses p lo hi u v

/-- The square of the size of a picture of the conic: of the diagonal of the box, or without a box
of the diagonal of the rectangle about the ellipse whose sides are along its axes. -/
def sizeSq (q : Conic K) (box : Option ((K × K) × (K × K))) : K :=
  match box with
  | some (lo, hi) => vnormSq (vsub hi lo)
  | none => match q.center? with
    | some c => Scalar.ofRat 16 * (q.a + q.c) * q.eval c / q.disc
    | none => zero

/-- The place of the conic beside a line, as a bilinear form. For the other point `x` of the conic on
the line through `p` in the direction `w`, `beside p c m w w` is `leading w w` times the scalar
product of `x - c` with `m`, whose sign says on which side of the line through `c` perpendicular to
`m` the point is. -/
def beside (q : Conic K) (p c m u v : K × K) : K :=
  vdot (vsub p c) m * q.leading u v - Scalar.ofRat (1 / 2) *
    (vdot (q.gradient p) u * vdot m v + vdot (q.gradient p) v * vdot m u)

/-- True if the arc of the conic between the lines in the directions `u` and `v`, which are joined
(`Conic.joined`), is near to the segment between its ends: each of its points is beside the segment,
and not beyond one of its ends, at a distance whose square is at most `most`. It is
false for an arc of more than the half of an ellipse. -/
def flat (q : Conic K) (p : K × K) (most : K) (u v : K × K) : Bool :=
  match q.second? p u, q.second? p v with
  | some x, some y =>
    -- the greatest distance, times the length of the segment, is `|e / (b + √(a c))|`
    let m := vperp (vsub y x)
    let e := q.beside p x m u v
    let a := q.leading u u
    let b := q.leading u v
    let ac := q.leading u u * q.leading v v
    let far := most * vnormSq m
    let rest := e * e - far * (b * b + ac)
    !Scalar.pos (-(a * q.beside p x (vsub y x) u v)) &&
      !Scalar.pos (-(a * q.beside p y (vsub x y) u v)) &&
      !Scalar.pos (-far) && !Scalar.pos (-(a * b)) && (!Scalar.pos rest ||
        !Scalar.pos (rest * rest - Scalar.ofRat 4 * (far * far) * (b * b * ac)))
  | _, _ => false

/-- True if the inside of the box with the lower left corner `lo` and the upper right corner `hi` is
on one side of the line through `c` perpendicular to the vector `m`, and the arc of the conic
between the lines in the directions `u` and `v`, which are joined, is on the other side or on the
line. -/
def beyond (q : Conic K) (p lo hi u v : K × K) (c m : K × K) : Bool :=
  let a := q.leading u u
  let x := a * q.beside p c m u u
  let y := a * q.beside p c m u v
  let z := a * q.beside p c m v v
  !(Scalar.isZero m.1 && Scalar.isZero m.2) &&
    ([lo, hi, (lo.1, hi.2), (hi.1, lo.2)].all fun d => !Scalar.pos (vdot (vsub d c) m)) &&
    !Scalar.pos (-x) && !Scalar.pos (-z) && (!Scalar.pos (-y) || !Scalar.pos (y * y - x * z))

/-- A test that shows that an arc of the conic between two joined directions has no point inside the
box: a line separates them (`Conic.beyond`). The lines are those of the four sides, and through each
corner the one in the direction of the tangent there. -/
def outside (q : Conic K) (p lo hi u v : K × K) : Bool :=
  [(lo, (-one, zero)), (lo, (zero, -one)), (hi, (one, zero)), (hi, (zero, one))].any
      (fun (c, m) => q.beyond p lo hi u v c m) ||
    [lo, hi, (lo.1, hi.2), (hi.1, lo.2)].any fun c =>
      let g := q.gradient c
      q.beyond p lo hi u v c g || q.beyond p lo hi u v c (vsmul (-one) g)

/-- True if the segment from `x` to `y` goes through the box. Without a box it is true. -/
def meetsBox (box : Option ((K × K) × (K × K))) (x y : K × K) : Bool :=
  match box with
  | none => true
  | some (lo, hi) => ((⟨x, y⟩ : Line K).cutBox lo hi (zero, one)).isSome

/-- True if a picture shows the part of the conic between the neighboring directions `u` and `v`.
When the conic goes to infinity between them, it must have no point in the box there
(`Conic.misses`). Else the segment between the ends of the arc must go through the box and be near
to the arc (`Conic.flat`), or the arc must have no point inside the box (`Conic.outside`). -/
def enough (q : Conic K) (p : K × K) (box : Option ((K × K) × (K × K))) (most : K)
    (u v : K × K) : Bool :=
  if q.joined u v then
    match q.second? p u, q.second? p v with
    | some x, some y =>
      if meetsBox box x y then q.flat p most u v
      else match box with
        | none => false
        | some (lo, hi) => q.outside p lo hi u v
    | _, _ => false
  else q.missesBox p box u v

/-- The square of the greatest distance of an arc from its segment in a picture with `n` lines: of
`16 / n²` of the size of the picture. -/
def tolerance (q : Conic K) (box : Option ((K × K) × (K × K))) (n : Nat) : K :=
  Scalar.ofRat (256 / (n * n * (n * n))) * q.sizeSq box

/-- The directions that a picture has between `u` and `v`: the range is cut in two at
`(u + v) / 2`, and each half again, until the test holds or `fuel` is zero. -/
def split (test : Nat → K × K → K × K → Bool) : (fuel : Nat) → (u v : K × K) → List (K × K)
  | 0, _, _ => []
  | fuel + 1, u, v =>
    if test fuel u v then []
    else split test fuel u (midpoint u v) ++ midpoint u v :: split test fuel (midpoint u v) v

/-- The list with the directions `f u v` between each two neighbors `u` and `v`. -/
def Impl.fill (f : K × K → K × K → List (K × K)) : List (K × K) → List (K × K)
  | u :: v :: us => u :: (f u v ++ fill f (v :: us))
  | us => us

/-- True for a box with its lower left corner first, and for no box. -/
def Impl.boxOk (box : Option ((K × K) × (K × K))) : Bool :=
  match box with
  | none => true
  | some (lo, hi) => Scalar.pos (hi.1 - lo.1) && Scalar.pos (hi.2 - lo.2)

/-- The directions of the lines of a picture: the `n + 1` directions `Conic.direction`, and between
two of them the ones that are necessary (`Conic.enough`). Near to a direction in which the conic
goes to infinity there are more of them, until the conic is outside the box. Where an arc enters the
box, there are more until its segment enters it too. An arc is divided when its distance from its
segment is more than `16 / n²` of the size of the picture, and then until it is at most `8 / n²`. A
range of directions is cut in two at most 64 times. A conic that is not drawn, and a picture with
fewer than two lines, have no more directions. -/
def drawnDirections (q : Conic K) (p : K × K) (box : Option ((K × K) × (K × K))) (n : Nat) :
    List (K × K) :=
  if q.ok && q.contains p && q.smooth && (box.isSome || Scalar.pos (-q.disc)) &&
      Impl.boxOk box && 2 ≤ n then
    let most := q.tolerance box n
    let less := Scalar.ofRat (1 / 4) * most
    -- the first test has the fuel 63
    Impl.fill (split (fun fuel => q.enough p box (if fuel = 63 then most else less)) 64)
      (directions n)
  else directions n

/-- The pairs of neighbors in a list: each member with the one after it. -/
def neighbors {α : Type} : List α → List (α × α)
  | u :: v :: us => (u, v) :: neighbors (v :: us)
  | _ => []

/-- True if a picture with `n` lines that has the directions of the list shows each part of the conic
(`Conic.enough`): each arc that enters the box is near to its segment, which is drawn, and where the
conic goes to infinity it has no point in the box. -/
def complete (q : Conic K) (p : K × K) (box : Option ((K × K) × (K × K))) (n : Nat)
    (us : List (K × K)) : Bool :=
  (neighbors us).all fun e => q.enough p box (q.tolerance box n) e.1 e.2

end Conic

/-! ### Exact arcs -/

/-- The point at `t` of the quadratic Bézier curve from `a` to `b` with the control point `c`, which
a path has as its segment `.quad c b`: `(1 - t)² a + 2 t (1 - t) c + t² b`. -/
def quadAt (a c b : K × K) (t : K) : K × K :=
  let s := one - t
  vadd (vadd (vsmul (s * s) a) (vsmul (Scalar.ofRat 2 * t * s) c)) (vsmul (t * t) b)

/-- The arc of the parabola with the focus `o` and the directrix `l`, about its vertex, to the
points at `2 k` times the focal distance from the axis: one quadratic Bézier curve. It is exact in
the field: each of its points is on the parabola. For `k = 1` its ends are the
ends of the chord through the focus. -/
def parabolaPath (o : K × K) (l : Line K) (k : K := one) : Path (Coord K) :=
  let v := midpoint o (l.foot o)
  let p := vsub o v
  let up := vsmul (k * k) p
  let across := vsmul (Scalar.ofRat 2 * k) (vperp p)
  .segs [.move (.pt (vsub (vadd v up) across)), .quad (.pt (vsub v up))
      (.pt (vadd (vadd v up) across))]

/-- The point with the coordinates `x` and `y` in the conjugate radii to `a` and to `b` from the
center `o`. -/
def inRadii (o a b : K × K) (x y : K) : K × K :=
  vadd o (vadd (vsmul x (vsub a o)) (vsmul y (vsub b o)))

/-- The branch of the hyperbola `x² - y² = 1` in the coordinates of the conjugate radii to `a` and
to `b` from the center `o`, about the point `a`: from the parameter `1 / k` to the parameter `k`,
where the point at `s` has the coordinates `(s + 1 / s) / 2` and `(s - 1 / s) / 2`. It is one conic
segment. It is exact for each rational `k` greater than zero: each of its points is on this branch.
The other branch is the branch about the point opposite to `a`. -/
def hyperbolaPath (o a b : K × K) (k : Rat := 3) : Path (Coord K) :=
  let ch : Rat := (k + 1 / k) / 2
  let sh : Rat := (k - 1 / k) / 2
  let at_ := fun (x y : Rat) => inRadii o a b (Scalar.ofRat x) (Scalar.ofRat y)
  .segs [.move (.pt (at_ ch (-sh))), .conic (.pt (at_ (1 / ch) 0)) (.pt (at_ ch sh)) ch]

/-- The numbers `lo, …, hi` at `n` equal steps: `n + 1` rationals. -/
def samples (lo hi : Rat) (n : Nat) : List Rat :=
  (List.range (n + 1)).map fun (k : Nat) => lo + (hi - lo) * k / (max n 1 : Nat)

end Geo

end PILean.Picture
