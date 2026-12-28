/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Hyperbolic.UHP

/-!
# The hyperbolic plane: the disk

The points of the model are the points inside the unit circle, with coordinates in the field of the
picture. A geodesic is an arc of a circle orthogonal to the unit circle, or a diameter. Both are the
zeros of a form `a (x² + y² + 1) + b x + c y`, so a geodesic through two points of the field has its
coefficients in the field (`Disk.Geodesic`).

The map `toDisk z = (z - i) / (z + i)` goes from the half-plane to the disk, and `toUHP` goes back.
Both have rational coefficients, so a picture in one model is also an exact picture in the other.

## Main definitions

* `Disk.cosh`, `Disk.Geodesic`, `Geodesic.through`, `Geodesic.bisector`, `Geodesic.ends?`.
* `Disk.circleOf`: a hyperbolic circle, as a Euclidean circle.
* `Disk.toDisk`, `Disk.toUHP`, `Disk.vertexToDisk`.
* `Disk.regular?`: a regular polygon about the center.
* `Disk.boundary`, `Disk.segment`, `Disk.geodesic`, `Disk.line`, `Disk.polygon`, `Disk.circle`: the
  elements of a picture.
-/

namespace PILean.Hyperbolic.Disk

open PILean.Picture Vec

variable {K : Type} [Scalar K]

/-- The hyperbolic cosine of the distance of two points of the disk. -/
def cosh (p q : K × K) : K :=
  one + Scalar.ofRat 2 * Geo.radiusSq p q / ((one - vnormSq p) * (one - vnormSq q))

/-! ### Geodesics -/

/-- The geodesic `a (x² + y² + 1) + b x + c y = 0`, a diameter for `a = 0`. -/
structure Geodesic (K : Type) where
  /-- The coefficient of `x² + y² + 1`. -/
  a : K
  /-- The coefficient of `x`. -/
  b : K
  /-- The coefficient of `y`. -/
  c : K
  deriving DecidableEq, Repr, Inhabited

namespace Geodesic

/-- The value of the form at a point. -/
def eval (g : Geodesic K) (z : K × K) : K := g.a * (vnormSq z + one) + g.b * z.1 + g.c * z.2

/-- True if the point `z` is on the geodesic. -/
def contains (g : Geodesic K) (z : K × K) : Bool := Scalar.isZero (g.eval z)

/-- The number `b² + c² - 4 a²`, positive for a geodesic. -/
def disc (g : Geodesic K) : K := g.b * g.b + g.c * g.c - Scalar.ofRat 4 * g.a * g.a

/-- True if the form is that of a geodesic. -/
def ok (g : Geodesic K) : Bool := Scalar.pos g.disc

/-- The geodesic through two different points. A point of the unit circle is allowed. -/
def through (p q : K × K) : Geodesic K :=
  let m := vnormSq p + one
  let n := vnormSq q + one
  ⟨p.1 * q.2 - p.2 * q.1, p.2 * n - m * q.2, m * q.1 - p.1 * n⟩

/-- The perpendicular bisector: the points at equal distances from `p` and `q`. -/
def bisector (p q : K × K) : Geodesic K :=
  let u := one - vnormSq p
  let v := one - vnormSq q
  let two : K := Scalar.ofRat 2
  ⟨v - u, two * (u * q.1 - v * p.1), two * (u * q.2 - v * p.2)⟩

/-- True if the geodesic is a diameter. -/
def diameter (g : Geodesic K) : Bool := Scalar.isZero g.a

/-- The center of the Euclidean circle of a geodesic that is not a diameter. -/
def center (g : Geodesic K) : K × K :=
  vsmul (-one / (Scalar.ofRat 2 * g.a)) (g.b, g.c)

/-- The two ends on the unit circle, when the field holds them. -/
def ends? (g : Geodesic K) : Option ((K × K) × (K × K)) :=
  let v := (g.b, g.c)
  let n := vnormSq v
  if Scalar.isZero n then none
  else (Scalar.sqrt? g.disc).map fun s =>
    let m := vsmul (-(Scalar.ofRat 2 * g.a) / n) v
    let h := vsmul (s / n) (vperp v)
    (vsub m h, vadd m h)

end Geodesic

/-! ### Circles and maps -/

/-- The circle with the hyperbolic center `o` through `p`, as a Euclidean circle: its center is
nearer to the center of the disk. -/
def circleOf (o p : K × K) : Geo.Circ K :=
  ⟨vsmul (one / (one + Geo.radiusSq o p / (one - vnormSq p))) o, p⟩

/-- The point `(z - i) / (z + i)` of the disk, for a point `z` of the half-plane. The point `i` goes
to the center. -/
def toDisk (z : K × K) : K × K :=
  let n := z.1 * z.1 + (z.2 + one) * (z.2 + one)
  ((vnormSq z - one) / n, -(Scalar.ofRat 2 * z.1) / n)

/-- The point `i (1 + w) / (1 - w)` of the half-plane, for a point `w` of the disk. -/
def toUHP (w : K × K) : K × K :=
  let n := (one - w.1) * (one - w.1) + w.2 * w.2
  (-(Scalar.ofRat 2 * w.2) / n, (one - vnormSq w) / n)

/-- The point of the closed disk for a vertex of the half-plane. The point at infinity goes to
`(1, 0)`. -/
def vertexToDisk : UHP.Vertex K → K × K
  | .at_ p => toDisk p
  | .infinity => (one, zero)

/-- The regular polygon with `n` vertices about the center of the disk whose first vertex is `v`,
when the field holds the turns (`Geo.regularPolygon?`). For `v` on the unit circle it is an ideal
polygon. -/
def regular? (n : Nat) (v : K × K) : Option (List (K × K)) := Geo.regularPolygon? n origin v

/-! ### Elements of a picture -/

/-- The words of the problem of a point outside the disk. -/
def Impl.outside : String := "a construction of the disk (a point is outside the unit circle)"

/-- True if the points are in the closed disk. -/
def Impl.closed (ps : List (K × K)) : Bool := ps.all fun p => !Scalar.pos (vnormSq p - one)

/-- The segments of a path from `p` to `q` along a geodesic: one arc, or one straight segment. -/
def segsTo (p q : K × K) : List (Seg (Coord K)) :=
  let g := Geodesic.through p q
  if g.diameter then [.line (.pt q)]
  else
    let c := g.center
    [.arc (.pt c) (.pt q) (Scalar.pos (vcross (vsub p c) (vsub q c)))]

/-- The unit circle, the border of the disk. -/
def boundary : Elem K := .leaf (.path "" (.circle (.pt origin) (.pt (one, zero))))

/-- The segment of the geodesic from `p` to `q`: one exact arc. An end on the unit circle is
allowed. -/
def segment (p q : K × K) : Elem K :=
  Picture.Impl.checked (Impl.closed [p, q] && !veq p q)
    (if veq p q then UHP.Impl.onePoint else Impl.outside) (.segs (.move (.pt p) :: segsTo p q))

/-- The whole geodesic `g`. When the field does not hold its ends, the picture has a problem. -/
def geodesic (g : Geodesic K) : Elem K :=
  match (if g.ok then g.ends? else none) with
  | some (p, q) => segment p q
  | none => Picture.Impl.checked false
      "a whole geodesic (the field does not hold its ends on the unit circle)"
      (.segment (.pt origin) (.pt origin))

/-- The whole geodesic through two points of the closed disk (`Disk.geodesic`). -/
def line (p q : K × K) : Elem K :=
  if veq p q then Picture.Impl.checked false UHP.Impl.onePoint (.segment (.pt p) (.pt q))
  else if !Impl.closed [p, q] then
    Picture.Impl.checked false Impl.outside (.segment (.pt p) (.pt q))
  else geodesic (.through p q)

/-- The closed path through the points along geodesics. -/
def polygonPath : List (K × K) → Picture.Path (Coord K)
  | [] => .segs []
  | p :: rest =>
    let sides := ((p :: rest).zip (rest ++ [p])).flatMap fun (v, w) => segsTo v w
    .segs (Seg.move (.pt p) :: (sides ++ [Seg.close]))

/-- The polygon with the vertices `vs`: its sides are geodesic segments. A vertex can be on the unit
circle. -/
def polygon (vs : List (K × K)) : Elem K :=
  Picture.Impl.checked (Impl.closed vs && !vs.isEmpty)
    (if vs.isEmpty then "a polygon (it has no vertex)" else Impl.outside) (polygonPath vs)

/-- The hyperbolic circle with the center `o` through `p`. -/
def circle (o p : K × K) : Elem K :=
  let c := circleOf o p
  Picture.Impl.checked ([o, p].all (fun p => Scalar.pos (one -
      vnormSq p)) && c.ok) Impl.outside c.path

end PILean.Hyperbolic.Disk
