/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Euclid.Draw

/-!
# The hyperbolic plane: the upper half-plane

The points of the model are the points `(x, y)` with `0 < y`, with coordinates in the field of the
picture. A geodesic is a half circle with its center on the axis `y = 0`, or a vertical half line.
Both are the zeros of a form `a (x² + y²) + b x + c`, so a geodesic through two points of the field
has its coefficients in the field, with no square root (`UHP.Geodesic`). The square root of the
discriminant gives the ends on the axis, and only the drawing of a whole geodesic needs it.

A segment between two points is one exact arc. A circle of the hyperbolic plane is a Euclidean
circle with another center, and its center and a point of it are in the field.

An invertible real matrix with a positive determinant acts on the model by
`z ↦ (a z + b) / (c z + d)` (`Mob.act`). The action takes geodesics to geodesics and circles to
circles, and `PILean.Hyperbolic.Proofs` has the theorems.

## Vertices at infinity

A vertex of a polygon is a point of the model, a point `(x, 0)` of the axis, or the point at
infinity (`UHP.Vertex`). A picture cannot show the point at infinity: a polygon that has it is cut
at the height `top`.

## Main definitions

* `Mob`: a matrix with two rows. `Mob.act`, `Mob.actVertex`, `Mob.mul`, `Mob.ofInt`.
* `UHP.cosh`: the hyperbolic cosine of the distance.
* `UHP.Geodesic`, `Geodesic.through`, `Geodesic.bisector`, `Geodesic.act`, `Geodesic.ends?`.
* `UHP.circleOf`, `UHP.horocycleOf`: circles, as Euclidean circles.
* `UHP.segment`, `UHP.geodesic`, `UHP.line`, `UHP.polygon`, `UHP.cusp`, `UHP.circle`,
  `UHP.horocycle`, `UHP.axis`: the elements of a picture.
-/

namespace PILean.Hyperbolic

open PILean.Picture Vec

variable {K : Type} [Scalar K]

/-! ### Matrices -/

/-- The matrix with the rows `(a, b)` and `(c, d)`, which acts by `z ↦ (a z + b) / (c z + d)`. -/
structure Mob (K : Type) where
  /-- The first entry of the first row. -/
  a : K
  /-- The second entry of the first row. -/
  b : K
  /-- The first entry of the second row. -/
  c : K
  /-- The second entry of the second row. -/
  d : K
  deriving DecidableEq, Repr, Inhabited

namespace Mob

/-- The determinant. -/
def det (m : Mob K) : K := m.a * m.d - m.b * m.c

/-- The product of two matrices: first `n` acts, then `m`. -/
def mul (m n : Mob K) : Mob K :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩

/-- The square of the absolute value of `c z + d`. -/
def denom (m : Mob K) (z : K × K) : K :=
  (m.c * z.1 + m.d) * (m.c * z.1 + m.d) + m.c * z.2 * (m.c * z.2)

/-- The image of the point `z`. The second coordinate is `det m * y / |c z + d|²`. -/
def act (m : Mob K) (z : K × K) : K × K :=
  (((m.a * z.1 + m.b) * (m.c * z.1 + m.d) + m.a * z.2 * (m.c * z.2)) / m.denom z,
    m.det * z.2 / m.denom z)

/-- A matrix of integers. -/
def ofInt (m : Mob Int) : Mob K :=
  ⟨Scalar.ofRat m.a, Scalar.ofRat m.b, Scalar.ofRat m.c, Scalar.ofRat m.d⟩

end Mob

namespace UHP

/-- The hyperbolic cosine of the distance of two points of the half-plane. It is in the field, and
it increases with the distance. -/
def cosh (p q : K × K) : K :=
  one + Geo.radiusSq p q / (Scalar.ofRat 2 * p.2 * q.2)

/-! ### Geodesics -/

/-- The geodesic `a (x² + y²) + b x + c = 0`, a vertical line for `a = 0`. -/
structure Geodesic (K : Type) where
  /-- The coefficient of `x² + y²`. -/
  a : K
  /-- The coefficient of `x`. -/
  b : K
  /-- The constant. -/
  c : K
  deriving DecidableEq, Repr, Inhabited

namespace Geodesic

/-- The value of the form at a point. -/
def eval (g : Geodesic K) (z : K × K) : K := g.a * (z.1 * z.1 + z.2 * z.2) + g.b * z.1 + g.c

/-- True if the point `z` is on the geodesic. -/
def contains (g : Geodesic K) (z : K × K) : Bool := Scalar.isZero (g.eval z)

/-- The discriminant `b² - 4 a c`, positive for a geodesic. -/
def disc (g : Geodesic K) : K := g.b * g.b - Scalar.ofRat 4 * g.a * g.c

/-- True if the form is that of a geodesic: its discriminant is positive. -/
def ok (g : Geodesic K) : Bool := Scalar.pos g.disc

/-- The geodesic through two different points. A point of the axis is allowed. -/
def through (p q : K × K) : Geodesic K :=
  let a := q.1 - p.1
  let n := p.1 * p.1 + p.2 * p.2
  let b := n - (q.1 * q.1 + q.2 * q.2)
  ⟨a, b, -(a * n + b * p.1)⟩

/-- The perpendicular bisector: the points at equal distances from `p` and `q`. -/
def bisector (p q : K × K) : Geodesic K :=
  ⟨q.2 - p.2, Scalar.ofRat 2 * (p.2 * q.1 - q.2 * p.1),
    q.2 * (p.1 * p.1 + p.2 * p.2) - p.2 * (q.1 * q.1 + q.2 * q.2)⟩

/-- The image of the geodesic under the matrix `m`. -/
def act (m : Mob K) (g : Geodesic K) : Geodesic K :=
  let two : K := Scalar.ofRat 2
  ⟨g.a * m.d * m.d - g.b * m.c * m.d + g.c * m.c * m.c,
    g.b * (m.a * m.d + m.b * m.c) - two * g.a * m.b * m.d - two * g.c * m.a * m.c,
    g.a * m.b * m.b - g.b * m.a * m.b + g.c * m.a * m.a⟩

/-- True if the geodesic is a vertical line. -/
def vertical (g : Geodesic K) : Bool := Scalar.isZero g.a

/-- The first coordinate of the center of a half circle, or of a vertical line. -/
def center (g : Geodesic K) : K :=
  if g.vertical then -g.c / g.b else -g.b / (Scalar.ofRat 2 * g.a)

/-- The ends of a half circle on the axis, the left end first, when the field holds them; one end
two times for a vertical line. -/
def ends? (g : Geodesic K) : Option (K × K) :=
  if g.vertical then some (g.center, g.center)
  else
    let two : K := Scalar.ofRat 2
    (Scalar.sqrt? (g.disc / (two * g.a * (two * g.a)))).map fun r => (g.center - r, g.center + r)

end Geodesic

/-! ### Circles -/

/-- The circle with the hyperbolic center `o` through `p`, as a Euclidean circle: its center is
above `o`. -/
def circleOf (o p : K × K) : Geo.Circ K := ⟨(o.1, o.2 * cosh o p), p⟩

/-- The horocycle at the point `(x, 0)` of the axis through `p`: a Euclidean circle that touches the
axis there. -/
def horocycleOf (x : K) (p : K × K) : Geo.Circ K :=
  let u := p.1 - x
  ⟨(x, (u * u + p.2 * p.2) / (Scalar.ofRat 2 * p.2)), p⟩

/-! ### Vertices and polygons -/

/-- A vertex of a polygon: a point of the half-plane or of the axis, or the point at infinity. -/
inductive Vertex (K : Type) where
  /-- A point `(x, y)` with `0 ≤ y`. -/
  | at_ (p : K × K)
  /-- The point at infinity, above every point. -/
  | infinity
  deriving DecidableEq, Repr, Inhabited

instance {K : Type} : Coe (K × K) (Vertex K) := ⟨.at_⟩

/-- The point of the vertex, unless it is at infinity. -/
def Vertex.point? : Vertex K → Option (K × K)
  | .at_ p => some p
  | .infinity => none

/-- True if the vertex is in the closed half-plane: its second coordinate is not negative. -/
def Vertex.ok : Vertex K → Bool
  | .at_ p => !Scalar.pos (-p.2)
  | .infinity => true

end UHP

/-- The image of a vertex under a matrix. A point `x` of the axis with `c x + d = 0` goes to
infinity, and infinity goes to `a / c`. -/
def Mob.actVertex (m : Mob K) : UHP.Vertex K → UHP.Vertex K
  | .at_ p => if Scalar.isZero (m.denom p) then .infinity else .at_ (m.act p)
  | .infinity => if Scalar.isZero m.c then .infinity else .at_ (m.a / m.c, zero)

namespace UHP

/-- The segments of a path from `p` to `q` along a geodesic: one arc, or one straight segment. The
arc is on the half circle whose center is on the axis. -/
def segsTo (p q : K × K) : List (Seg (Coord K)) :=
  let g := Geodesic.through p q
  if g.vertical then [.line (.pt q)]
  else [.arc (.pt (g.center, zero)) (.pt q) (Scalar.pos (p.1 - q.1))]

/-- The segments of a path from the vertex `v` to the vertex `w`. A side to infinity goes up to the
height `top`, and a side from infinity comes down from there. -/
def sideTo (top : K) : Vertex K → Vertex K → List (Seg (Coord K))
  | .at_ p, .at_ q => segsTo p q
  | .at_ p, .infinity => [.line (.pt (p.1, top))]
  | .infinity, .at_ q => [.line (.pt (q.1, top)), .line (.pt q)]
  | .infinity, .infinity => []

/-- The closed path through the vertices along geodesics. A vertex at infinity cuts it at the height
`top`. -/
def polygonPath (vs : List (Vertex K)) (top : K) : Picture.Path (Coord K) :=
  -- the path starts at a vertex that is not at infinity
  let ws : List (Vertex K) := match vs with
    | .infinity :: rest => rest ++ [Vertex.infinity]
    | vs => vs
  match ws with
  | .at_ p :: rest =>
    let sides := (ws.zip (rest ++ [Vertex.at_ p])).flatMap fun (v, w) => sideTo top v w
    .segs (Seg.move (.pt p) :: (sides ++ [Seg.close]))
  | _ => .segs []

/-! ### Elements of a picture -/

/-- The words of the problem of a point that is not above the axis. -/
def Impl.notAbove : String :=
    "a construction of the upper half-plane (a point is not above the axis)"

/-- True if the points are above the axis. -/
def Impl.above (ps : List (K × K)) : Bool := ps.all fun p => Scalar.pos p.2

/-- The segment of the geodesic from `p` to `q`: one exact arc. An end on the axis is allowed. -/
def segment (p q : K × K) : Elem K :=
  Picture.Impl.checked ([p, q].all fun p => !Scalar.pos (-p.2)) Impl.notAbove
    (.segs (.move (.pt p) :: segsTo p q))

/-- The whole geodesic `g`: a half circle, or a vertical line up to the height `top`. When the field
does not hold the ends, the picture has a problem; then use `UHP.segment` or a larger field. -/
def geodesic (g : Geodesic K) (top : K := Scalar.ofRat 3) : Elem K :=
  let nothing : Picture.Path (Coord K) := .segment (.pt origin) (.pt origin)
  if !g.ok then Picture.Impl.checked false "a geodesic (its form is not that of a geodesic)" nothing
  else match g.ends? with
    | none => Picture.Impl.checked false
        "a whole geodesic (the field does not hold its ends on the axis)" nothing
    | some (a, b) =>
      if g.vertical then .leaf (.path "" (.segment (.pt (a, zero)) (.pt (a, top))))
      else .leaf (.path "" (.segs [.move (.pt (a, zero)), .arc (.pt (g.center, zero)) (.pt (b,
          zero)) false]))

/-- The whole geodesic through two points (`UHP.geodesic`). -/
def line (p q : K × K) (top : K := Scalar.ofRat 3) : Elem K := geodesic (.through p q) top

/-- The polygon with the vertices `vs`, of which each can be a point, a point of the axis or
infinity: its sides are geodesic segments. With a vertex at infinity it is cut at the height
`top`. -/
def polygonOf (vs : List (Vertex K)) (top : K := Scalar.ofRat 3) : Elem K :=
  Picture.Impl.checked (vs.all Vertex.ok) Impl.notAbove (polygonPath vs top)

/-- The polygon with the vertices `vs`: its sides are geodesic segments. A vertex `(x, 0)` is on the
axis, so three of them give an ideal triangle. -/
def polygon (vs : List (K × K)) : Elem K := polygonOf (vs.map .at_)

/-- The polygon with the vertices `vs` and one more vertex at infinity, after the last. It is cut at
the height `top`. -/
def cusp (vs : List (K × K)) (top : K := Scalar.ofRat 3) : Elem K :=
  polygonOf (vs.map .at_ ++ [.infinity]) top

/-- The hyperbolic circle with the center `o` through `p`. -/
def circle (o p : K × K) : Elem K :=
  let c := circleOf o p
  Picture.Impl.checked (Impl.above [o, p] && c.ok) Impl.notAbove c.path

/-- The horocycle at the point `(x, 0)` of the axis through `p`. -/
def horocycle (x : K) (p : K × K) : Elem K :=
  Picture.Impl.checked (Impl.above [p]) Impl.notAbove (horocycleOf x p).path

/-- The axis from `lo` to `hi`, the border of the half-plane. -/
def axis (lo hi : K) : Elem K := Picture.segment (.pt (lo, zero)) (.pt (hi, zero))

end UHP

end PILean.Hyperbolic
