/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Build

/-!
# Exact plane geometry for pictures of topology

The pictures of `PILean.Topology` are computed over the rationals and then drawn in a picture over
any field of numbers. This module has what they share: a rational point as a coordinate, rational
points on the unit circle near any turn, approximate square roots that are rationals, and cubic
pieces of curves.

A regular polygon has irrational corners in general. The pictures use `circlePoint` instead: it is
exactly on the unit circle (`circlePoint_on`) and near the turn. That it is near is tested, not
proved.

The kernel of Lean evaluates a value by need, and does so again for each place where it is used.
`withReduced x f` is `f x`, where the kernel first reduces the numbers in `x` to literals. The
elements of `PILean.Topology` reduce their curves in this way, so that a link of a figure
(`figure_links`) reads each number of the picture without a new evaluation of the whole diagram.

## Main definitions

* `Reduce`, `withReduced`: a value whose numbers are reduced before it is used.
* `pt`: a rational point as a coordinate of a picture over `K`.
* `approxSqrt`: a rational near a square root.
* `circlePoint`: a rational point of the unit circle near a turn.
* `Cubic`: a cubic Bézier curve with rational control points, with its middle and its halves.
* `Cubic.quarter`, `Cubic.half`, `Cubic.path`: arcs of an ellipse, and the path of curves.
* `smooth`: the smooth curve through two points with given directions.

## Main results

* `withReduced_eq`: `withReduced x f` is `f x`.
* `circlePoint_on`: `circlePoint t` is on the unit circle.
* `Cubic.halves_join`: the two halves of a cubic curve meet at its middle and keep its ends.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

/-! ### Reduced data -/

/-- A type of data whose numbers the kernel can reduce before it uses a value. -/
class Reduce (α : Type) where
  /-- `f x`, where the match on `x` makes the kernel reduce `x`. -/
  reduce {β : Type} (x : α) (f : α → β) : β
  /-- The reduction changes no value. -/
  reduce_eq {β : Type} (x : α) (f : α → β) : reduce x f = f x

/-- `f x`, where the kernel reduces the numbers in `x` to literals before it goes on with `f`. -/
def withReduced {α β : Type} [Reduce α] (x : α) (f : α → β) : β := Reduce.reduce x f

/-- The reduction changes no value. -/
@[simp]
theorem withReduced_eq {α β : Type} [Reduce α] (x : α) (f : α → β) : withReduced x f = f x :=
  Reduce.reduce_eq x f

instance : Reduce Nat where
  reduce n f := match n with
    | 0 => f 0
    | k + 1 => f (Nat.succ k)
  reduce_eq n f := by cases n <;> rfl

instance : Reduce Bool where
  reduce b f := match b with
    | true => f true
    | false => f false
  reduce_eq b f := by cases b <;> rfl

instance : Reduce Rat where
  reduce r f := match r with
    | ⟨.ofNat 0, 0, h, h'⟩ => f ⟨.ofNat 0, 0, h, h'⟩
    | ⟨.ofNat 0, d + 1, h, h'⟩ => f ⟨.ofNat 0, Nat.succ d, h, h'⟩
    | ⟨.ofNat (n + 1), 0, h, h'⟩ => f ⟨.ofNat (Nat.succ n), 0, h, h'⟩
    | ⟨.ofNat (n + 1), d + 1, h, h'⟩ => f ⟨.ofNat (Nat.succ n), Nat.succ d, h, h'⟩
    | ⟨.negSucc 0, 0, h, h'⟩ => f ⟨.negSucc 0, 0, h, h'⟩
    | ⟨.negSucc 0, d + 1, h, h'⟩ => f ⟨.negSucc 0, Nat.succ d, h, h'⟩
    | ⟨.negSucc (n + 1), 0, h, h'⟩ => f ⟨.negSucc (Nat.succ n), 0, h, h'⟩
    | ⟨.negSucc (n + 1), d + 1, h, h'⟩ => f ⟨.negSucc (Nat.succ n), Nat.succ d, h, h'⟩
  reduce_eq r f := by
    obtain ⟨n, d, h, h'⟩ := r
    rcases n with (_ | n) | (_ | n) <;> cases d <;> rfl

instance {α β : Type} [Reduce α] [Reduce β] : Reduce (α × β) where
  reduce p f := match p with
    | (a, b) => withReduced a fun a => withReduced b fun b => f (a, b)
  reduce_eq p f := by simp

instance {α : Type} [Reduce α] : Reduce (Option α) where
  reduce o f := match o with
    | none => f none
    | some x => withReduced x fun x => f (some x)
  reduce_eq o f := by cases o <;> simp

/-- The value of `f` at `xs`, where the entries of `xs` are reduced from the first one on. -/
def reduceList {α β : Type} [Reduce α] : (xs : List α) → (List α → β) → β
  | [], f => f []
  | x :: xs, f => withReduced x fun x => reduceList xs fun xs => f (x :: xs)

/-- The reduction of a list changes no value. -/
theorem reduceList_eq {α β : Type} [Reduce α] (xs : List α) (f : List α → β) :
    reduceList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [reduceList, ih]

instance {α : Type} [Reduce α] : Reduce (List α) := ⟨reduceList, reduceList_eq⟩

/-! ### Points -/

/-- The rational point `p` as a coordinate of a picture over `K`. -/
def pt {K : Type} [Scalar K] (p : QPoint) : Coord K := .pt (Scalar.ofRat p.1, Scalar.ofRat p.2)

/-- A rational near the square root of `q`, with a relative error below `1 / 4096`; zero for a
number that is not positive. -/
def approxSqrt (q : Rat) : Rat :=
  if q ≤ 0 then 0 else mkRat (natSqrt (q.num.toNat * q.den * 4 ^ 12)) (q.den * 2 ^ 12)

/-! ### Points of the unit circle -/

/-- The point of the unit circle with the tangent `s` of half its angle. -/
def halfAngle (s : Rat) : QPoint := ((1 - s * s) / (1 + s * s), 2 * s / (1 + s * s))

/-- A rational near the tangent of half of the turn `t`, for `t` between `-1 / 8` and `1 / 8`: the
start of the series of the tangent at `(355 / 113) t`, rounded to a multiple of `1 / 4096`. -/
def halfTan (t : Rat) : Rat :=
  let x := t * (355 / 113)
  let y := x * x
  ((x * (1 + y * (1 / 3 + y * (2 / 15 + y * (17 / 315))))) * 4096 + 1 / 2).floor / 4096

/-- The point `p` turned by `k` quarter turns. -/
def quarterTurns (k : Int) (p : QPoint) : QPoint :=
  if k % 4 = 0 then p
  else if k % 4 = 1 then (-p.2, p.1)
  else if k % 4 = 2 then (-p.1, -p.2)
  else (p.2, -p.1)

/-- A rational point of the unit circle near the turn `t`. It is exact at the quarter turns. -/
def circlePoint (t : Rat) : QPoint :=
  let k := (t * 4 + 1 / 2).floor
  quarterTurns k (halfAngle (halfTan (t - k / 4)))

/-- A point with a rational half-angle tangent is on the unit circle. -/
theorem halfAngle_on (s : Rat) :
    (halfAngle s).1 * (halfAngle s).1 + (halfAngle s).2 * (halfAngle s).2 = 1 := by
  have h0 : 0 ≤ s * s := by
    rcases Rat.le_total (a := 0) (b := s) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -s) (b := -s) (by grind) (by grind)
      grind
  have h : 1 + s * s ≠ 0 := by grind
  simp only [halfAngle]
  grind

/-- `circlePoint t` is on the unit circle. -/
theorem circlePoint_on (t : Rat) :
    (circlePoint t).1 * (circlePoint t).1 + (circlePoint t).2 * (circlePoint t).2 = 1 := by
  simp only [circlePoint, quarterTurns]
  have h := halfAngle_on (halfTan (t - ((t * 4 + 1 / 2).floor : Rat) / 4))
  split
  · exact h
  · split
    · grind
    · split <;> grind

/-! ### Cubic pieces -/

/-- A cubic Bézier curve from `a` to `b` with the control points `c` and `d`. -/
structure Cubic where
  /-- The start. -/
  a : QPoint
  /-- The first control point. -/
  c : QPoint
  /-- The second control point. -/
  d : QPoint
  /-- The end. -/
  b : QPoint
  deriving DecidableEq, Repr, Inhabited

instance : Reduce Cubic where
  reduce z f := match z with
    | ⟨a, c, d, b⟩ => withReduced ((a, c), d, b) fun ((a, c), d, b) => f ⟨a, c, d, b⟩
  reduce_eq z f := by simp

/-- The middle of two points. -/
def midpoint (p q : QPoint) : QPoint := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

namespace Cubic

/-- The two halves of the curve, cut at the parameter `1 / 2` (de Casteljau). -/
def halves (z : Cubic) : Cubic × Cubic :=
  let p := midpoint z.a z.c
  let q := midpoint z.c z.d
  let r := midpoint z.d z.b
  let s := midpoint p q
  let t := midpoint q r
  let m := midpoint s t
  (⟨z.a, p, s, m⟩, ⟨m, t, r, z.b⟩)

/-- The point of the curve at the parameter `1 / 2`. -/
def mid (z : Cubic) : QPoint := z.halves.1.b

/-- The direction of the curve at the parameter `1 / 2`: a positive multiple of its derivative. -/
def midDir (z : Cubic) : QPoint :=
  (z.d.1 + z.b.1 - z.a.1 - z.c.1, z.d.2 + z.b.2 - z.a.2 - z.c.2)

/-- The curve in the opposite direction. -/
def reverse (z : Cubic) : Cubic := ⟨z.b, z.d, z.c, z.a⟩

/-- The two halves keep the ends of the curve and meet at its middle. -/
theorem halves_join (z : Cubic) :
    z.halves.1.a = z.a ∧ z.halves.1.b = z.mid ∧ z.halves.2.a = z.mid ∧ z.halves.2.b = z.b :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The interval of the numbers `a * x + b * y` for the control points `(x, y)`: the shadow of the
curve along a line. The curve is inside it, because a Bézier curve is in the convex hull of its
control points. -/
def shadow (z : Cubic) (a b : Rat) : Rat × Rat :=
  let f := fun (p : QPoint) => a * p.1 + b * p.2
  (min (min (f z.a) (f z.b)) (min (f z.c) (f z.d)), max (max (f z.a) (f z.b)) (max (f z.c) (f z.d)))

/-- True if a line along one of the axes or of the two diagonals separates the control points of the
two curves, so that the curves have no common point. -/
def apart (y z : Cubic) : Bool :=
  [((1 : Rat), (0 : Rat)), (0, 1), (1, 1), (1, -1)].any fun (a, b) =>
    let p := y.shadow a b
    let q := z.shadow a b
    p.2 < q.1 || q.2 < p.1

/-- The quarter of an ellipse from `c + u` to `c + v`, with the middle `c` and the conjugate radii
`u` and `v`, as a cubic curve: the usual approximation, whose greatest error is below a thousandth
of the radius. -/
def quarter (c u v : QPoint) : Cubic :=
  let k : Rat := 69 / 125
  ⟨vadd c u, vadd (vadd c u) (vsmul k v), vadd (vadd c v) (vsmul k u), vadd c v⟩

/-- The half of an ellipse from `c + u` through `c + v` to `c - u`. -/
def half (c u v : QPoint) : List Cubic := [quarter c u v, quarter c v (vneg u)]

/-- The path through consecutive curves, from the start of the first one. -/
def path {K : Type} [Scalar K] (zs : List Cubic) (closed : Bool := false) :
    Picture.Path (Coord K) :=
  withReduced zs fun zs => match zs with
  | [] => .segs []
  | z :: _ => .segs ((.move (pt z.a) :: zs.map fun z => .cubic (pt z.c) (pt z.d) (pt z.b)) ++
      if closed then [.close] else [])

end Cubic

/-- The segment between two points. -/
def line {K : Type} [Scalar K] (p q : QPoint) : Elem K :=
  withReduced (p, q) fun (p, q) => segment (pt p) (pt q)

/-- The dot at a point. -/
def spot {K : Type} [Scalar K] (p : QPoint) : Elem K := withReduced p fun p => dot (pt p)

/-- A ring at a point: a small circle that is filled with the color of the page. -/
def openSpot {K : Type} [Scalar K] (p : QPoint) : Elem K := withReduced p fun p =>
  .leaf (.node "" (pt p) "" .center
    { shape := some .circle, innerSep := some (7 / 4), fill := some (.flat .page true) })

/-- The smooth curve from `p` in the direction `u` to `q` in the direction `v`. The length of a
handle is `2 L / (3 (1 + cos α))` for the distance `L` of the points and the angle `α` between the
direction and the chord, so a curve whose directions are those of a circle follows the circle. The
lengths use `approxSqrt`; the directions of the handles are exact. -/
def smooth (p u q v : QPoint) : Cubic :=
  let w := vsub q p
  let l := approxSqrt (vnormSq w)
  let handle := fun (d : QPoint) =>
    let n := approxSqrt (vnormSq d)
    2 * l * l / (3 * max (l * n + vdot w d) (l * n / 2))
  ⟨p, vadd p (vsmul (handle u) u), vsub q (vsmul (handle v) v), q⟩

/-- The direction at `b` of the circle through `a`, `b` and `c`, from `a` toward `c`; the direction
of the line when the three points are on a line. -/
def circleTangent (a b c : QPoint) : QPoint :=
  let u := vsub b a
  let v := vsub c b
  vadd (vsmul (1 / vnormSq u) u) (vsmul (1 / vnormSq v) v)

/-- The direction at `p` of the circle through `p` and `q` whose direction at `q` is `d`. -/
def mirrorTangent (p q d : QPoint) : QPoint :=
  let w := vsub q p
  vsub (vsmul (2 * vdot w d / vnormSq w) w) d

end PILean.Topology
