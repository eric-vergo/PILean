/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Meet

/-!
# Boolean operations on paths: the exact cases

A Boolean operation on two paths is data of a picture: `Path.op` keeps the operation and its two
operands, and a mark states them. This module gives the outline of the result as an exact path in
the cases where the picture core computes it in the field:

* two disks, for the union, the intersection, the difference and the exclusion, when the field
  holds the meeting points of the two circles (`Boolean.diskDisk?`);
* the intersection of two convex polygons, by clipping one with each side of the other
  (`Boolean.convexInter`).

For every other case `Path.outline?` is `none`: the operation stays data, and the renderer draws
its result.

## Main definitions

* `Boolean.diskDisk?`: the outline of an operation on two disks.
* `Boolean.clipPairs`, `Boolean.clipSide`, `Boolean.convexInter`: the intersection of convex
  polygons.
* `Path.outline?`: the exact outline of a path of world points, when it has one.
-/

namespace PILean.Picture

open Vec Geo Impl

namespace Boolean

variable {K : Type} [Scalar K]

/-! ### Two disks -/

/-- The outline of the operation `op` on the disk about `o₁` through `s₁` and the disk about `o₂`
through `s₂`. `none` when the two circles meet at points that need a square root that the field
does not hold.

When the circles meet at two points `x` (on the left of the direction from `o₁` to `o₂`) and `y`,
the outline is two arcs between `x` and `y`. When they do not cross, the disks are apart or one
is in the other, and the outline is made of whole circles (with the even-odd rule for a ring). -/
def diskDisk? (op : BoolOp) (o₁ s₁ o₂ s₂ : K × K) : Option (Path (K × K)) :=
  let q₁ := radiusSq o₁ s₁
  let q₂ := radiusSq o₂ s₂
  let c₁ : Seg (K × K) := .circle o₁ s₁
  let c₂ : Seg (K × K) := .circle o₂ s₂
  match circleCircle? o₁ q₁ o₂ q₂ with
  | none => none
  | some [x, y] =>
    some <| match op with
      | .inter => .segs [.move y, .arc o₁ x true, .arc o₂ y true, .close]
      | .union => .segs [.move x, .arc o₁ y true, .arc o₂ x true, .close]
      | .diff => .segs [.move x, .arc o₁ y true, .arc o₂ x false, .close]
      | .xor => .segs [.move x, .arc o₁ y true, .arc o₂ x false, .close,
          .move y, .arc o₂ x true, .arc o₁ y false, .close]
  | some _ =>
    let apart := Scalar.pos (radiusSq o₁ o₂ - q₁ - q₂)
    let secondInFirst := !klt q₁ q₂
    some <|
      if apart then
        match op with
        | .inter => .segs []
        | .diff => .segs [c₁]
        | .union | .xor => .segs [c₁, c₂]
      else if secondInFirst then
        match op with
        | .inter => .segs [c₂]
        | .union => .segs [c₁]
        | .diff | .xor => .segs [c₁, c₂] .evenOdd
      else
        match op with
        | .inter => .segs [c₁]
        | .union => .segs [c₂]
        | .diff => .segs []
        | .xor => .segs [c₁, c₂] .evenOdd

/-! ### Convex polygons -/

/-- True if `p` is on the left of the direction from `a` to `b`, or on the line. -/
def leftOf (a b p : K × K) : Bool := !Scalar.pos (-(vcross (vsub b a) (vsub p a)))

/-- The vertices of the sides `(c, n)` of a polygon, clipped to the left of the line from `a` to
`b`: for each side, the point where it crosses the line, and its end `n` when `n` is on the
left. -/
def clipPairs (a b : K × K) : List ((K × K) × (K × K)) → List (K × K)
  | [] => []
  | (c, n) :: rest =>
    (if leftOf a b n then
      (if leftOf a b c then [n] else (lineMeet? a b c n).toList ++ [n])
    else (if leftOf a b c then (lineMeet? a b c n).toList else [])) ++ clipPairs a b rest

/-- The sides of the polygon with the vertices `poly`, each as its two ends, the side from the
last vertex to the first one first. -/
def sides : List (K × K) → List ((K × K) × (K × K))
  | [] => []
  | p :: ps => ((p :: ps).getLast?.getD p :: p :: ps).zip (p :: ps)

/-- The polygon `poly` clipped to the left of the line from `a` to `b`. -/
def clipSide (a b : K × K) (poly : List (K × K)) : List (K × K) := clipPairs a b (sides poly)

/-- Twice the signed area of a polygon: positive when its vertices go counterclockwise. -/
def area2 (poly : List (K × K)) : K :=
  (sides poly).foldl (fun acc s => acc + vcross s.1 s.2) zero

/-- The vertices without a vertex that repeats the one before it. -/
def dropRepeats : List (K × K) → List (K × K)
  | [] => []
  | [p] => [p]
  | p :: q :: rest => if veq p q then dropRepeats (q :: rest) else p :: dropRepeats (q :: rest)

/-- The intersection of the convex polygons `subject` and `clip`, as the vertices of a convex
polygon: `subject` clipped by each side of `clip` in turn. The empty list when they do not
overlap, and when `subject` or `clip` has no inside (fewer than three vertices, or all on one
line). The vertices of `clip` can go either way round. -/
def convexInter (subject clip : List (K × K)) : List (K × K) :=
  let area := area2 clip
  if Scalar.isZero area || Scalar.isZero (area2 subject) then [] else
  let clip := if Scalar.pos (-area) then clip.reverse else clip
  let out := (sides clip).foldl (fun poly s => clipSide s.1 s.2 poly) subject
  match dropRepeats out with
  | p :: q :: rest => if veq p ((q :: rest).getLast?.getD p) then q :: rest else p :: q :: rest
  | out => out

end Boolean

section Outline

variable {K : Type} [Scalar K]

/-- The center and the starting point of a path that is one circle. -/
def Path.disk? : Path (K × K) → Option ((K × K) × (K × K))
  | .segs [.circle o s _] _ => some (o, s)
  | _ => none

/-- The vertices of the segments of a closed polygon after its first vertex. -/
def polygonGo : List (Seg (K × K)) → List (K × K) → Option (List (K × K))
  | [.close], acc => some acc.reverse
  | .line c :: ss, acc => polygonGo ss (c :: acc)
  | _, _ => none

/-- The vertices of a path that is one closed polygon of straight sides. -/
def Path.polygon? : Path (K × K) → Option (List (K × K))
  | .segs (.move c :: ss) _ => polygonGo ss [c]
  | _ => none

/-- True if no two points of the list are equal. -/
def Impl.allApart : List (K × K) → Bool
  | [] => true
  | p :: ps => !ps.any (veq p) && allApart ps

/-- True if the polygon is convex and goes round once: it has an inside, no two of its vertices are
one point, and every vertex is on the inner side of the line of each side, or on it. A star polygon,
which turns one way at every vertex and goes round more than once, is not convex, and neither is a
polygon whose vertices are on one line. The vertices can go either way round. -/
def isConvex (poly : List (K × K)) : Bool :=
  let area := Boolean.area2 poly
  let round := if Scalar.pos area then poly else poly.reverse
  !Scalar.isZero area && Impl.allApart poly &&
    (Boolean.sides round).all fun s => round.all (Boolean.leftOf s.1 s.2)

/-- The exact outline of a path of world points, when the picture core computes it in the field:
the path itself when it has no operation; the outline of an operation on two disks; the
intersection of two convex polygons. `none` otherwise: the operation stays data, and the renderer
draws its result. -/
def Path.outline? : Path (K × K) → Option (Path (K × K))
  | .segs ss r => some (.segs ss r)
  | .ofName _ => none
  | .op o p q =>
    match p.disk?, q.disk? with
    | some (o₁, s₁), some (o₂, s₂) => Boolean.diskDisk? o o₁ s₁ o₂ s₂
    | _, _ =>
      match o, p.polygon?, q.polygon? with
      | .inter, some a, some b =>
        if isConvex a && isConvex b then
          match Boolean.convexInter a b with
          | [] => some (.segs [])
          | v :: vs => some (.segs (.move v :: vs.map .line ++ [.close]))
        else none
      | _, _, _ => none

end Outline

end PILean.Picture
