/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Diagram.CommDiagram
import PILean.Panel.Basic

/-!
# Routes of the arrows of commutative diagrams

The arithmetic behind the arrows of `PILean.Panel.CommDiagram`. A route is a list of Bézier curves
that follow each other, each a list of two, three or four rational control points. A parameter `u`
of a route of `m` curves goes from 0 to `m`: its whole part is the number of the curve, and the rest
the parameter in it.

Everything is rational arithmetic, so the kernel computes it. The operations are of two sorts:

* **Exact**: the point of a route at a rational parameter (`Route.at_`), the part of a route between
  two parameters (`Route.part`), the parameters where two straight routes meet (`Route.meets`).
* **Rounded**: a direction of length one (`Route.unit`), and the direction of a turn
  (`Route.ofTurn`), which a rational point need not have. They give lengths on the page only (the
  width of a gap, the distance between two shafts) and the control points of a cut curve that is
  given by directions. Where two curves meet is found on polygons with `Route.pieces` sides for each
  curve.

## Main definitions

* `Route`, `Route.at_`, `Route.part`, `Route.dir`, `Route.meets`
* `Route.unit`, `Route.norm`, `Route.lengthTo`, `Route.offsets`: lengths on the page.
* `Route.straight`, `Route.bend`, `Route.outIn`

## Main results

* `Route.at_straight`: the point of a straight route at the parameter `u`.
* `Route.meet?_sound`: the parameters of the meeting point of two segments give one point.
-/

namespace PILean.Diagram

/-- A route: Bézier curves that follow each other, by their control points. -/
abbrev Route := List (List QPoint)

namespace Route

/-! ### Directions and lengths, rounded -/

/-- The scalar product. -/
def dot (v w : QPoint) : Rat := v.1 * w.1 + v.2 * w.2

/-- The cross product: positive when `w` is on the left of `v`. -/
def cross (v w : QPoint) : Rat := v.1 * w.2 - v.2 * w.1

/-- The square root of `q`, rounded down to 20 binary digits. -/
def root (q : Rat) : Rat := ((q * (4 ^ 20 : Nat)).floor.toNat.sqrt : Rat) / (2 ^ 20 : Nat)

/-- The direction of `v` with the length one, rounded; exact along an axis. The zero vector has the
direction `(1, 0)`. -/
def unit (v : QPoint) : QPoint :=
  let w := qdir v
  qscale (1 / root (dot w w)) w

/-- The length of `v`, rounded. -/
def norm (v : QPoint) : Rat :=
  let w := qdir v
  qnorm v * root (dot w w)

/-- The direction of the turn `t`, rounded to 20 binary digits; exact at the quarter turns. -/
def ofTurn (t : Rat) : QPoint :=
  let t := t - t.floor
  let q := (4 * t).floor.toNat
  -- twice π, and the angle past the quarter turn number `q`
  let x := 2 * ((3454217652358 : Rat) / 1099511627776) * (t - (q : Rat) / 4)
  let round (y : Rat) : Rat := ((y * (2 ^ 20 : Nat) + 1 / 2).floor : Rat) / (2 ^ 20 : Nat)
  let x2 := round (x * x)
  let series (k : Nat) : Rat := (List.range 8).reverse.foldl (init := 1) fun acc (i : Nat) =>
    1 - round (x2 * acc / (((2 * i + k + 1) * (2 * i + k + 2) : Nat) : Rat))
  let c := if x = 0 then 1 else round (series 0)
  let s := round (x * series 1)
  match q with
  | 0 => (c, s)
  | 1 => (-s, c)
  | 2 => (-c, -s)
  | _ => (s, -c)

/-! ### Curves -/

/-- The control points of one step of the algorithm of de Casteljau at `t`. -/
def step (t : Rat) : List QPoint → List QPoint
  | a :: b :: cs => qalong a (qsub b a) t :: step t (b :: cs)
  | _ => []

/-- The control points of the part of a curve before `t`; `n` is their number. -/
def before (t : Rat) : Nat → List QPoint → List QPoint
  | 0, _ => []
  | n + 1, cs => cs.headD (0, 0) :: before t n (step t cs)

/-- The control points of the part of a curve after `t`; `n` is their number. -/
def after (t : Rat) : Nat → List QPoint → List QPoint
  | 0, _ => []
  | n + 1, cs => after t n (step t cs) ++ [cs.getLastD (0, 0)]

/-- The control points of the part of a curve between `t` and `u`. -/
def between (t u : Rat) (cs : List QPoint) : List QPoint :=
  let r := if t ≤ 0 then cs else after t cs.length cs
  if u ≥ 1 then r else before ((u - t) / (1 - t)) cs.length r

/-- The number of the curve that has the parameter `u` of a route, and the parameter in it. -/
def locate (r : Route) (u : Rat) : Nat × Rat :=
  let i := min u.floor.toNat (r.length - 1)
  (i, u - (i : Rat))

/-- The point of a route at the parameter `u`. -/
def at_ (r : Route) (u : Rat) : QPoint :=
  let (i, t) := r.locate u
  (before t (r.getD i []).length (r.getD i [])).getLastD (0, 0)

/-- The direction from the first to the last of some points that is not zero, from the start on. -/
def firstLeg : List QPoint → QPoint
  | a :: b :: cs => if a = b then firstLeg (b :: cs) else qsub b a
  | _ => (0, 0)

/-- The direction of a route at the parameter `u`: at a corner, that of the curve after it. -/
def dir (r : Route) (u : Rat) : QPoint :=
  let (i, t) := r.locate u
  let cs := r.getD i []
  if t < 1 then firstLeg (between t 1 cs) else qscale (-1) (firstLeg cs.reverse)

/-- The part of a route between the parameters `u` and `v`. -/
def part (r : Route) (u v : Rat) : Route :=
  r.zipIdx.filterMap fun (cs, (i : Nat)) =>
    let lo := max 0 (u - i)
    let hi := min 1 (v - i)
    if lo < hi then some (between lo hi cs) else none

/-- The points of a route: the first point and the control points after it. -/
def points : Route → List QPoint
  | [] => []
  | cs :: r => cs ++ r.flatMap (·.drop 1)

/-- The route from `a` to `b` in a straight line. -/
def straight (a b : QPoint) : Route := [[a, b]]

/-- The route from `a` to `b` bent to the left by the fraction `t` of its length: the curve of
`Picture.Seg.bend`. -/
def bend (a b : QPoint) (t : Rat) : Route :=
  [[a, qadd (qscale (1 / 2) (qadd a b)) (qscale (2 * t) (qperp (qsub b a))), b]]

/-- The route from `a` to `b` that leaves in the direction of the turn `o` and arrives from the
direction of the turn `i`: the curve of `Picture.Seg.outIn`, with rounded control points. -/
def outIn (a b : QPoint) (o i loose : Rat) : Route :=
  let d := norm (qsub b a) * (783 / 2000) * loose
  [[a, qalong a (ofTurn o) d, qalong b (ofTurn i) d, b]]

/-- The route through the points in straight lines. -/
def through : List QPoint → Route
  | a :: b :: ps => [a, b] :: through (b :: ps)
  | _ => []

/-! ### Where two routes meet -/

/-- The sides of the polygon that stands for a curve when the meeting points are found. -/
def pieces : Nat := 16

/-- The sides of the polygon of a route: the parameters of the ends, and the ends. -/
def sides (r : Route) : List ((Rat × Rat) × QPoint × QPoint) :=
  r.zipIdx.flatMap fun (cs, (i : Nat)) =>
    match cs with
    | [a, b] => [(((i : Rat), (i : Rat) + 1), a, b)]
    | cs =>
      let ps := (List.range (pieces + 1)).map fun (k : Nat) =>
        let t := (k : Rat) / pieces
        ((i : Rat) + t, (before t cs.length cs).getLastD (0, 0))
      (ps.zip ps.tail).map fun (p, q) => ((p.1, q.1), p.2, q.2)

/-- The parameters `(s, t)` with `a + s (b - a) = c + t (d - c)`, both from 0 on and below 1; `none`
for parallel segments and for segments that do not meet. -/
def meet? (a b c d : QPoint) : Option (Rat × Rat) :=
  let v := qsub b a
  let w := qsub d c
  let k := cross v w
  if k = 0 then none
  else
    let s := cross (qsub c a) w / k
    let t := cross (qsub c a) v / k
    if 0 ≤ s ∧ s < 1 ∧ 0 ≤ t ∧ t < 1 then some (s, t) else none

/-- The parameters of the places inside two routes where they meet, on the one and on the other:
exact for straight curves, and on the polygons of `Route.sides` for the others. -/
def meets (r q : Route) : List (Rat × Rat) :=
  let qs := q.sides
  r.sides.flatMap fun ((u, u'), a, b) => qs.filterMap fun ((v, v'), c, d) =>
    match meet? a b c d with
    | some (s, t) =>
      let x := u + s * (u' - u)
      let y := v + t * (v' - v)
      if 0 < x ∧ x < r.length ∧ 0 < y ∧ y < q.length then some (x, y) else none
    | none => none

/-! ### Lengths across a route -/

/-- The length of a route from its start to the parameter `u`, rounded, on the polygons of
`Route.sides`. -/
def lengthTo (r : Route) (u : Rat) : Rat :=
  r.sides.foldl (init := 0) fun l ((v, v'), a, b) =>
    if u ≤ v then l else l + norm (qsub b a) * (min 1 ((u - v) / (v' - v)))

/-- The moves of the points of a polygon that put each of its sides `s` to the left: across the
first and the last side at the ends, and to the meeting point of the two moved sides at a corner. A
corner that turns back takes the move of the side before it. Rounded, in the unit of `s`. -/
def offsets (s : Rat) (ps : List QPoint) : List QPoint :=
  let rec go (last : Option QPoint) : List QPoint → List QPoint
    | [] => []
    | [_] => [(last.map (qscale s)).getD (0, 0)]
    | p :: q :: ps =>
      let n := if p = q then last.getD (0, 0) else qperp (unit (qsub q p))
      (match last with
        | none => qscale s n
        | some m =>
          let k := 1 + dot m n
          if k < 1 / 4 then qscale s m else qscale (s / k) (qadd m n)) :: go (some n) (q :: ps)
  if s = 0 then ps.map fun _ => (0, 0) else go none ps

/-! ### Statements -/

/-- The point of a straight route at a parameter from 0 to 1. -/
theorem at_straight (a b : QPoint) (u : Rat) :
    (straight a b).at_ u = (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2)) := by
  simp [at_, locate, straight, before, step, qalong, qadd, qscale, qsub]
  constructor <;> grind

/-- The parameters that `Route.meet?` gives are those of one point of both lines. -/
theorem meet?_sound {a b c d : QPoint} {s t : Rat} (h : meet? a b c d = some (s, t)) :
    (straight a b).at_ s = (straight c d).at_ t := by
  simp only [meet?] at h
  split at h
  · cases h
  · next hk =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [at_straight, cross, qsub] at hk ⊢
      ext <;> grind
    · cases h

end Route

end PILean.Diagram
