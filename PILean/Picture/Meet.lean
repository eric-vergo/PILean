/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Basic
import PILean.Picture.Geometry

/-!
# Exact meeting points of paths

The points where two paths meet, computed in the field of the picture, for paths made of straight
segments, circles and circular arcs whose points are world points. A path with another kind of
segment (a Bézier curve, a conic, an ellipse) has no exact meeting points here: `Path.meets?` is
`none`, and the picture core leaves a coordinate that asks for them to the renderer, as a
floating part. It is `none` also when a meeting point needs a square root that the field does not
hold.

## The order of the meeting points

`Path.meets? p q` gives the points in the order of the path `p`: piece by piece in the order of
its segments, and on one piece from its start to its end (on a circle, from its starting point
in its sense: counterclockwise as authored, clockwise in a mirror image). An arc through a turn
or more (`arcBy`) is its whole circle once, and the path goes on from the end of the arc. A point
that is found twice (at a corner that two pieces share) is given once,
at its first place. Segments that lie on one line, and circles with one center, give no point.
The order does not depend on the platform: every comparison is exact in an exact field.

## Main definitions

* `Piece`: a straight segment, a circle or a circular arc.
* `Path.pieces?`: the pieces of a path of world points.
* `Piece.meets?`, `Path.meets?`: meeting points, in order.
* `Path.traverse`: a path with each coordinate mapped by a function that can fail.

## Main results

* `Path.meets?_segs_nil`: a path without segments meets nothing.
-/

namespace PILean.Picture

open Vec Geo

/-! ### Mapping a path with a function that can fail -/

/-- The segment with each coordinate mapped by `f`, or `none` if `f` fails on one. -/
def Seg.traverse {C D : Type} (f : C → Option D) : Seg C → Option (Seg D)
  | .move c => (f c).map .move
  | .line c => (f c).map .line
  | .hv c => (f c).map .hv
  | .vh c => (f c).map .vh
  | .quad c1 c => (f c1).bind fun a => (f c).map fun b => .quad a b
  | .cubic c1 c2 c => (f c1).bind fun a => (f c2).bind fun b => (f c).map fun d => .cubic a b d
  | .conic c1 c w => (f c1).bind fun a => (f c).map fun b => .conic a b w
  | .bend c t => (f c).map fun a => .bend a t
  | .outIn c o i l => (f c).map fun a => .outIn a o i l
  | .arc o c ccw => (f o).bind fun a => (f c).map fun b => .arc a b ccw
  | .arcBy o s => (f o).map fun a => .arcBy a s
  | .circle o c ccw => (f o).bind fun a => (f c).map fun b => .circle a b ccw
  | .ellipse o a b => (f o).bind fun x => (f a).bind fun y => (f b).map fun z => .ellipse x y z
  | .close => some .close

/-- The list with each element mapped by `f`, or `none` if `f` fails on one. -/
def Impl.traverseList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => (f a).bind fun b => (traverseList f as).map fun bs => b :: bs

open Impl

/-- The path with each coordinate mapped by `f`, or `none` if `f` fails on one. -/
def Path.traverse {C D : Type} (f : C → Option D) : Path C → Option (Path D)
  | .segs ss r => (traverseList (Seg.traverse f) ss).map fun ts => .segs ts r
  | .ofName n => some (.ofName n)
  | .op o p q => (p.traverse f).bind fun a => (q.traverse f).map fun b => .op o a b

section Meet

variable {K : Type} [Scalar K]

/-! ### Angles about a center, compared exactly -/

/-- True if the direction `v` is the direction `u` (the angle zero from `u`). -/
def Impl.sameDir (u v : K × K) : Bool := Scalar.isZero (vcross u v) && Scalar.pos (vdot u v)

/-- True if the angle of `v` from `u`, counterclockwise, is at least a half turn. -/
def Impl.farHalf (u v : K × K) : Bool :=
  let c := vcross u v
  if Scalar.isZero c then !Scalar.pos (vdot u v) else !Scalar.pos c

/-- True if the angle of `x` from `u`, counterclockwise, is less than the angle of `y`. -/
def Impl.ccwLt (u x y : K × K) : Bool :=
  let hx := farHalf u x
  let hy := farHalf u y
  if hx == hy then Scalar.pos (vcross x y) else !hx

/-- True if the angle of `x` from `u` is less than the angle of `y`, counterclockwise when `ccw`
and clockwise otherwise. -/
def Impl.dirLt (ccw : Bool) (u x y : K × K) : Bool :=
  if ccw then ccwLt u x y
  else if sameDir u x then !sameDir u y
  else if sameDir u y then false
  else ccwLt u y x

/-! ### Pieces -/

/-- A piece of a path of world points. -/
inductive Piece (K : Type) where
  /-- The straight segment from `a` to `b`. -/
  | seg (a b : K × K)
  /-- The circle about `o` that starts at `s` and goes counterclockwise when `ccw`. -/
  | circle (o s : K × K) (ccw : Bool := true)
  /-- The arc of the circle about `o` from `a` to the ray toward `toward`, counterclockwise when
  `ccw`. -/
  | arc (o a toward : K × K) (ccw : Bool)
  deriving Repr

/-- True if the point `x` of the line or the circle of the piece is on the piece. -/
def Piece.holds : Piece K → K × K → Bool
  | .seg a b, x =>
    let v := vsub b a
    let t := vdot (vsub x a) v
    !Scalar.pos (-t) && !Scalar.pos (t - vdot v v)
  | .circle .., _ => true
  | .arc o a toward ccw, x => !dirLt ccw (vsub a o) (vsub toward o) (vsub x o)

/-- True if `x` comes before `y` on the piece. -/
def Piece.before : Piece K → K × K → K × K → Bool
  | .seg a b, x, y => let v := vsub b a; klt (vdot (vsub x a) v) (vdot (vsub y a) v)
  | .circle o s ccw, x, y => dirLt ccw (vsub s o) (vsub x o) (vsub y o)
  | .arc o a _ ccw, x, y => dirLt ccw (vsub a o) (vsub x o) (vsub y o)

/-- The points where the lines or circles of two pieces meet, or `none` when they need a square
root that the field does not hold. -/
def Piece.meetsAll? : Piece K → Piece K → Option (List (K × K))
  | .seg a b, .seg c d => some (lineMeet? a b c d).toList
  | .seg a b, .circle o s _ | .circle o s _, .seg a b => lineCircle? a b o (radiusSq o s)
  | .seg a b, .arc o s .. | .arc o s .., .seg a b => lineCircle? a b o (radiusSq o s)
  | .circle o s _, .circle o' s' _ | .circle o s _, .arc o' s' .. | .arc o s .., .circle o' s' _
  | .arc o s .., .arc o' s' .. => circleCircle? o (radiusSq o s) o' (radiusSq o' s')

/-- The list with `x` put before the first element that it comes before. -/
def Impl.insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

/-- The points where two pieces meet, in the order of the first piece. -/
def Piece.meets? (p q : Piece K) : Option (List (K × K)) :=
  (p.meetsAll? q).map fun xs =>
    (xs.filter fun x => p.holds x && q.holds x).foldr (insertBy p.before) []

/-- The pieces of the segments `ss`, from the current point `cur` of a subpath that started at
`start`, put in front of `acc` in reverse order; `none` for a segment that is not straight or
circular, or whose end needs a root or a direction that the field does not hold. -/
def piecesGo : List (Seg (K × K)) → K × K → K × K → List (Piece K) → Option (List (Piece K))
  | [], _, _, acc => some acc
  | .move c :: ss, _, _, acc => piecesGo ss c c acc
  | .line c :: ss, cur, start, acc => piecesGo ss c start (.seg cur c :: acc)
  | .hv c :: ss, cur, start, acc =>
    piecesGo ss c start (.seg (c.1, cur.2) c :: .seg cur (c.1, cur.2) :: acc)
  | .vh c :: ss, cur, start, acc =>
    piecesGo ss c start (.seg (cur.1, c.2) c :: .seg cur (cur.1, c.2) :: acc)
  | .close :: ss, cur, start, acc =>
    piecesGo ss start start (if veq cur start then acc else .seg cur start :: acc)
  | .circle o s ccw :: ss, _, _, acc => piecesGo ss s s (.circle o s ccw :: acc)
  | .arc o to ccw :: ss, cur, start, acc =>
    let r2 := radiusSq o cur
    let t2 := radiusSq o to
    let piece := Piece.arc o cur to ccw
    if keq r2 t2 then piecesGo ss to start (piece :: acc)
    else if Scalar.isZero t2 then none
    else match Scalar.sqrt? (r2 / t2) with
      | some k => piecesGo ss (homothety o k to) start (piece :: acc)
      | none => none
  | .arcBy o sweep :: ss, cur, start, acc =>
    match rotate? sweep o cur with
    | some e =>
      let piece : Piece K :=
        if sweep ≥ 1 ∨ sweep ≤ -1 then .circle o cur (decide (sweep ≥ 0))
        else .arc o cur e (decide (sweep ≥ 0))
      piecesGo ss e start (piece :: acc)
    | none => none
  | _ :: _, _, _, _ => none

/-- The pieces of a path of world points, in order; `none` for a path with a segment that is not
straight or circular, with an operation, or with the outline of another element. -/
def Path.pieces? : Path (K × K) → Option (List (Piece K))
  | .segs ss _ => (piecesGo ss origin origin []).map List.reverse
  | _ => none

/-- The list without the points that come again. -/
def Impl.dedupPoints : List (K × K) → List (K × K) → List (K × K)
  | [], acc => acc.reverse
  | x :: xs, acc => dedupPoints xs (if acc.any (veq x) then acc else x :: acc)

/-- The points where the piece `p` meets the pieces `qs`, in the order of `p`, in front of
`acc`. -/
def meetsOnPiece (p : Piece K) : List (Piece K) → List (K × K) → Option (List (K × K))
  | [], acc => some acc
  | q :: qs, acc =>
    match p.meets? q with
    | some xs => meetsOnPiece p qs (xs.foldr (insertBy p.before) acc)
    | none => none

/-- The points where the pieces `ps` meet the pieces `qs`, in the order of `ps`, after `acc`. -/
def meetsOfPieces (qs : List (Piece K)) : List (Piece K) → List (K × K) → Option (List (K × K))
  | [], acc => some acc
  | p :: ps, acc =>
    match meetsOnPiece p qs [] with
    | some xs => meetsOfPieces qs ps (acc ++ xs)
    | none => none

/-- The points where the path `p` meets the path `q`, in the order of `p`, each point once.
`none` when a path has a segment that is not straight or circular, or when a point needs a square
root that the field does not hold. -/
def Path.meets? (p q : Path (K × K)) : Option (List (K × K)) :=
  match p.pieces?, q.pieces? with
  | some ps, some qs => (meetsOfPieces qs ps []).map fun xs => dedupPoints xs []
  | _, _ => none

/-- A path without segments meets nothing. -/
theorem Path.meets?_segs_nil (r : FillRule) (q : Path (K × K)) (qs : List (Piece K))
    (h : q.pieces? = some qs) : Path.meets? (.segs [] r) q = some [] := by
  unfold Path.meets?
  rw [h]
  rfl

end Meet

end PILean.Picture
