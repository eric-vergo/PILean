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
circles.

## Vertices at infinity

A vertex of a polygon is a point of the model, a point `(x, 0)` of the axis, or the point at
infinity (`UHP.Vertex`). A picture cannot show the point at infinity: a polygon that has it is cut
at the height `top`, or higher when a side of the polygon is not below `top` (`UHP.cutHeight`). The
region is filled up to the cut, and the cut has no line, because it is not a side.

## Main definitions

* `Mob`: a matrix with two rows. `Mob.act`, `Mob.actVertex`, `Mob.mul`, `Mob.ofInt`.
* `UHP.cosh`: the hyperbolic cosine of the distance.
* `UHP.Geodesic`, `Geodesic.through`, `Geodesic.bisector`, `Geodesic.act`, `Geodesic.ends?`.
* `UHP.circleOf`, `UHP.horocycleOf`: circles, as Euclidean circles.
* `UHP.cutHeight`: the height at which a polygon with a vertex at infinity is cut.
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

/-- True if the greatest height of the segment from `p` to `q` is between its ends: the center of
its half circle is between the two first coordinates. -/
def Impl.peak (p q : K × K) : Bool :=
  let g := Geodesic.through p q
  !g.vertical && Scalar.pos ((g.center - p.1) * (q.1 - g.center))

/-- True if every point of the segment from `p` to `q` is below the height `top`. The square of the
radius of the half circle decides it, so no square root is needed. -/
def below (top : K) (p q : K × K) : Bool :=
  klt p.2 top && klt q.2 top && (!Impl.peak p q ||
    klt (Geo.radiusSq ((Geodesic.through p q).center, zero) p) (top * top))

/-- A height that no point of the segment from `p` to `q` is above, in the field. -/
def heightBound (p q : K × K) : K :=
  if Impl.peak p q then
    -- the radius is at most the sum of the two coordinates of `p` from the center
    let d := p.1 - (Geodesic.through p q).center
    p.2 + (if Scalar.pos d then d else -d)
  else if klt p.2 q.2 then q.2 else p.2

/-- The height at which a figure with the sides `sides` is cut: `top` when every side is below it,
else a height above every side. -/
def cutHeight (top : K) (sides : List ((K × K) × (K × K))) : K :=
  if sides.all fun s => below top s.1 s.2 then top
  else
    let most := sides.foldl (fun m s =>
      let h := heightBound s.1 s.2
      if klt m h then h else m) zero
    Scalar.ofRat (5 / 4) * most

/-- The path through the vertices along geodesics. Without a vertex at infinity it is closed. With
one, it comes down from the cut to the vertex after infinity and goes up to the cut from the vertex
before it. The cut, at the height `cutHeight top`, is not a side: a fill has it as its border, and a
line does not have it. -/
def polygonPath (vs : List (Vertex K)) (top : K) : Picture.Path (Coord K) :=
  let before := vs.takeWhile (·.point?.isSome)
  let after := vs.drop (before.length + 1)
  let ps := (after ++ before).filterMap Vertex.point?
  let sides := ps.zip (ps.drop 1)
  match ps, ps.getLast? with
  | p :: _, some q =>
    let segs := sides.flatMap fun s => segsTo s.1 s.2
    if before.length = vs.length then
      .segs (.move (.pt p) :: (segs ++ segsTo q p ++ [.close]))
    else
      let cut := cutHeight top ((p, p) :: sides)
      .segs (.move (.pt (p.1, cut)) :: .line (.pt p) :: (segs ++ [.line (.pt (q.1, cut))]))
  | _, _ => .segs []

/-! ### Elements of a picture -/

/-- The words of the problem of a point that is not above the axis. -/
def Impl.notAbove : String :=
    "a construction of the upper half-plane (a point is not above the axis)"

/-- The words of the problem of a geodesic through one point. -/
def Impl.onePoint : String := "a geodesic through two points (the two points are one point)"

/-- True if the points are above the axis or on it. -/
def Impl.closed (ps : List (K × K)) : Bool := ps.all fun p => !Scalar.pos (-p.2)

/-- True if the points are above the axis. -/
def Impl.above (ps : List (K × K)) : Bool := ps.all fun p => Scalar.pos p.2

/-- The segment of the geodesic from `p` to `q`: one exact arc. An end on the axis is allowed. -/
def segment (p q : K × K) : Elem K :=
  Picture.Impl.checked (Impl.closed [p, q] && !veq p q)
    (if veq p q then Impl.onePoint else Impl.notAbove) (.segs (.move (.pt p) :: segsTo p q))

/-- The whole geodesic `g`: a half circle, or a vertical line up to the height `top`. When the field
does not hold the ends, the picture has a problem; then use `UHP.segment` or a larger field. A
vertical line with a `top` that is not above the axis is a problem too. -/
def geodesic (g : Geodesic K) (top : K := Scalar.ofRat 3) : Elem K :=
  let nothing : Picture.Path (Coord K) := .segment (.pt origin) (.pt origin)
  if !g.ok then Picture.Impl.checked false "a geodesic (its form is not that of a geodesic)" nothing
  else if g.vertical && !Scalar.pos top then Picture.Impl.checked false
    "a vertical geodesic (the height of its cut is not above the axis)" nothing
  else match g.ends? with
    | none => Picture.Impl.checked false
        "a whole geodesic (the field does not hold its ends on the axis)" nothing
    | some (a, b) =>
      if g.vertical then .leaf (.path "" (.segment (.pt (a, zero)) (.pt (a, top))))
      else .leaf (.path "" (.segs [.move (.pt (a, zero)), .arc (.pt (g.center, zero)) (.pt (b,
          zero)) false]))

/-- The whole geodesic through two points (`UHP.geodesic`), each above the axis or on it. A vertical
one goes up to the height `top`, or higher when a point is not below `top` (`UHP.cutHeight`), so it
always shows both points. -/
def line (p q : K × K) (top : K := Scalar.ofRat 3) : Elem K :=
  if veq p q then Picture.Impl.checked false Impl.onePoint (.segment (.pt p) (.pt q))
  else if !Impl.closed [p, q] then
    Picture.Impl.checked false Impl.notAbove (.segment (.pt p) (.pt q))
  else geodesic (.through p q) (cutHeight top [(p, p), (q, q)])

/-- The polygon with the vertices `vs`, of which each can be a point, a point of the axis or
infinity: its sides are geodesic segments. With a vertex at infinity it is filled up to the height
`top`, or higher when a side is not below `top` (`UHP.cutHeight`), and the cut has no line. Two
vertices at infinity, and a list without a vertex above the axis or on it, are problems of the
picture. -/
def polygonOf (vs : List (Vertex K)) (top : K := Scalar.ofRat 3) : Elem K :=
  let ideal := (vs.filter (·.point?.isNone)).length
  let empty := vs.length ≤ ideal
  Picture.Impl.checked (vs.all Vertex.ok && ideal ≤ 1 && !empty)
    (if ideal > 1 then "a polygon with two vertices at infinity"
      else if empty then "a polygon (it has no vertex)" else Impl.notAbove)
    (polygonPath vs top)

/-- The polygon with the vertices `vs`: its sides are geodesic segments. A vertex `(x, 0)` is on the
axis, so three of them give an ideal triangle. -/
def polygon (vs : List (K × K)) : Elem K := polygonOf (vs.map .at_)

/-- The polygon with the vertices `vs` and one more vertex at infinity, after the last
(`UHP.polygonOf`). -/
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
