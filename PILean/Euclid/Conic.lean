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
(`PILean.Euclid.Draw`).

## Main definitions

* `Geo.Conic`, `Conic.eval`, `Conic.contains`, `Conic.tangent`, `Conic.center?`, `Conic.disc`.
* `Conic.through`, `Conic.ofFocus`, `Conic.ofCirc`.
* `Conic.second?`, `Conic.joined`, `Conic.points`.
* `parabolaPath`, `hyperbolaPath`: exact arcs.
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
direction between them (`Conic.leading_ne_of_joined`). The signs at `u` and at `v` are not enough:
between two directions of one sign a hyperbola can go through infinity two times, and a parabola
one time, where the form is zero and does not change its sign. -/
def joined (q : Conic K) (u v : K × K) : Bool :=
  Scalar.pos (q.leading u u * q.leading v v) &&
    (Scalar.pos (-q.disc) || Scalar.pos (q.leading u u * q.leading u v))

/-- Exact points of the conic, from its point `p`: the other points on `n` lines through `p` whose
directions go once around. The list has `none` where the conic goes to infinity, and where it goes
through infinity between two directions (`Conic.joined`), so its parts are arcs of the conic. -/
def points (q : Conic K) (p : K × K) (n : Nat) : List (Option (K × K)) :=
  -- the directions `(1 - t², 2 t)` for `t` from -1 to 1 go over a half turn
  let dir := fun (k : Nat) =>
    let t : K := Scalar.ofRat ((2 * k : Rat) / n - 1)
    ((one - t * t, Scalar.ofRat 2 * t) : K × K)
  (List.range (n + 1)).flatMap fun k =>
    let u := dir k
    let here := q.second? p u
    if k = 0 || q.joined (dir (k - 1)) u then [here] else [none, here]

end Conic

/-! ### Exact arcs -/

/-- The arc of the parabola with the focus `o` and the directrix `l`, about its vertex, to the
points at `2 k` times the focal distance from the axis: one quadratic Bézier curve, exact in the
field. For `k = 1` its ends are the ends of the chord through the focus. -/
def parabolaPath (o : K × K) (l : Line K) (k : K := one) : Path (Coord K) :=
  let v := midpoint o (l.foot o)
  let p := vsub o v
  let up := vsmul (k * k) p
  let across := vsmul (Scalar.ofRat 2 * k) (vperp p)
  .segs [.move (.pt (vsub (vadd v up) across)), .quad (.pt (vsub v up))
      (.pt (vadd (vadd v up) across))]

/-- The branch of the hyperbola `|x|² - |y|² = 1` in the coordinates of the conjugate radii to `a`
and to `b` from the center `o`, about the point `a`: from the parameter `1 / k` to the parameter
`k`, where the point at `s` has the coordinates `(s + 1 / s) / 2` and `(s - 1 / s) / 2`. It is one
conic segment, exact for a rational `k`. The other branch is the branch about the point opposite to
`a`. -/
def hyperbolaPath (o a b : K × K) (k : Rat := 3) : Path (Coord K) :=
  let ch : Rat := (k + 1 / k) / 2
  let sh : Rat := (k - 1 / k) / 2
  let u := vsub a o
  let v := vsub b o
  let at_ := fun (x y : Rat) =>
    vadd o (vadd (vsmul (Scalar.ofRat x) u) (vsmul (Scalar.ofRat y) v))
  .segs [.move (.pt (at_ ch (-sh))), .conic (.pt (at_ (1 / ch) 0)) (.pt (at_ ch sh)) ch]

/-- The numbers `lo, …, hi` at `n` equal steps: `n + 1` rationals. -/
def samples (lo hi : Rat) (n : Nat) : List Rat :=
  (List.range (n + 1)).map fun (k : Nat) => lo + (hi - lo) * k / (max n 1 : Nat)

end Geo

end PILean.Picture
