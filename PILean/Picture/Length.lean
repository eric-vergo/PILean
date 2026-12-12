/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Meet

/-!
# Exact lengths of paths and points at a fraction of a length

The length of a path of world points, and the point at a fraction of its length, where they are
exact in the field of the picture. No function here calls the mathematics library of the
platform.

The length of a straight segment is the square root of a number of the field: it is exact when
the field holds the root. The length of an arc of a circle of the radius `r` through the turn `t`
is `2π r t`, which no field of algebraic numbers holds. So a length is kept as two parts
(`PathLength`): the straight part, a number of the field, and the arcs, each a radius and a turn.
A length is `none` for a path with a Bézier curve, a conic, an ellipse, or an arc given by the
point that it ends toward (its turn is not rational in general): those lengths are floating, and
the renderer measures them.

The point at a fraction of the length is exact:

* on one straight segment, in every field;
* on a path of straight segments whose lengths the field holds;
* on one circle, or one arc given by its turn, when the field holds the direction of the turn
  to the point.

## Main definitions

* `PathLength`: a length as a straight part and arcs.
* `Path.subpaths`: the segments of a path, cut where a subpath starts.
* `Path.lengths?`: the length of each subpath.
* `Path.pointAt?`, `Path.subpathPointAt?`: the point at a fraction of the length.

## Main results

* `Path.pointAt?_segment`: on a straight segment, the point at the fraction `t` is the point `t`
  of the way between its ends.
-/

namespace PILean.Picture

open Vec Geo Impl

/-- The length of a path: `straight + 2π · Σ r t` over the arcs `(r, t)`, a radius and a turn. -/
structure PathLength (K : Type) where
  /-- The length of the straight segments. -/
  straight : K
  /-- The arcs: the radius and the turn of each. -/
  arcs : List (K × Turn) := []
  deriving DecidableEq, Repr

/-- The subpaths of segments `ss`: `cur` is the subpath being read, in reverse, and `acc` the
subpaths before it, in reverse. A subpath starts at a `move` and at a circle or an ellipse. -/
def subpathsGo {C : Type} : List (Seg C) → List (Seg C) → List (List (Seg C)) → List (List (Seg C))
  | [], cur, acc => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
  | .move c :: ss, cur, acc =>
    subpathsGo ss [.move c] (if cur.isEmpty then acc else cur.reverse :: acc)
  | .circle o s ccw :: ss, cur, acc =>
    subpathsGo ss [] ([.circle o s ccw] :: (if cur.isEmpty then acc else cur.reverse :: acc))
  | .ellipse o a b :: ss, cur, acc =>
    subpathsGo ss [] ([.ellipse o a b] :: (if cur.isEmpty then acc else cur.reverse :: acc))
  | s :: ss, cur, acc => subpathsGo ss (s :: cur) acc

/-- The subpaths of a path of segments: none for an operation or the outline of another
element. -/
def Path.subpaths {C : Type} : Path C → List (List (Seg C))
  | .segs ss _ => subpathsGo ss [] []
  | _ => []

section Length

variable {K : Type} [Scalar K]

/-- The length of the straight segment from `a` to `b`, when the field holds it. -/
def Impl.dist? (a b : K × K) : Option K := Scalar.sqrt? (vnormSq (vsub b a))

/-- The length of the segments `ss` from the current point `cur` of a subpath that started at
`start`, added to `acc`. -/
def lengthGo : List (Seg (K × K)) → K × K → K × K → PathLength K → Option (PathLength K)
  | [], _, _, acc => some acc
  | .move c :: ss, _, _, acc => lengthGo ss c c acc
  | .line c :: ss, cur, start, acc =>
    (dist? cur c).bind fun l => lengthGo ss c start { acc with straight := acc.straight + l }
  | .hv c :: ss, cur, start, acc =>
    (dist? cur (c.1, cur.2)).bind fun l => (dist? (c.1, cur.2) c).bind fun l' =>
      lengthGo ss c start { acc with straight := acc.straight + l + l' }
  | .vh c :: ss, cur, start, acc =>
    (dist? cur (cur.1, c.2)).bind fun l => (dist? (cur.1, c.2) c).bind fun l' =>
      lengthGo ss c start { acc with straight := acc.straight + l + l' }
  | .close :: ss, cur, start, acc =>
    (dist? cur start).bind fun l =>
      lengthGo ss start start { acc with straight := acc.straight + l }
  | .circle o s _ :: ss, _, _, acc =>
    (dist? o s).bind fun r => lengthGo ss s s { acc with arcs := acc.arcs ++ [(r, 1)] }
  | .arcBy o sweep :: ss, cur, start, acc =>
    (dist? o cur).bind fun r => (rotate? sweep o cur).bind fun e =>
      let turn := if sweep < 0 then -sweep else sweep
      lengthGo ss e start { acc with arcs := acc.arcs ++ [(r, turn)] }
  | _ :: _, _, _, _ => none

/-- The length of each subpath of a path of world points, when it is exact: `none` when a subpath
has a curve whose length is floating, or a straight segment whose length the field does not
hold. -/
def Path.lengths? (p : Path (K × K)) : Option (List (PathLength K)) :=
  traverseList (fun ss => lengthGo ss origin origin ⟨zero, []⟩) p.subpaths

/-- The straight pieces `(a, b, length)` of the pieces `ps`, when all are straight and the field
holds their lengths. -/
def straightPieces : List (Piece K) → Option (List ((K × K) × (K × K) × K))
  | [] => some []
  | .seg a b :: ps =>
    (dist? a b).bind fun l => (straightPieces ps).map fun rest => (a, b, l) :: rest
  | _ :: _ => none

/-- The point at the length `target` along straight pieces, from the length `cum` at their start;
the end of the last piece when `target` is past it. -/
def pointAlong (target : K) : List ((K × K) × (K × K) × K) → K → Option (K × K)
  | [], _ => none
  | [(a, b, l)], cum =>
    some (if Scalar.isZero l then b
      else if klt (cum + l) target then b else between a b ((target - cum) / l))
  | (a, b, l) :: p :: ps, cum =>
    if klt (cum + l) target || Scalar.isZero l then pointAlong target (p :: ps) (cum + l)
    else some (between a b ((target - cum) / l))

/-- The fraction `t` kept between 0 and 1. -/
def Impl.clamp01 (t : Rat) : Rat := if t < 0 then 0 else if 1 < t then 1 else t

/-- The point at the fraction `t` of the length of the segments of one path, when it is exact. -/
def pointAtSegs? (ss : List (Seg (K × K))) (t : Rat) : Option (K × K) :=
  let t := clamp01 t
  match ss with
  | [.move a, .line b] => some (vlerp a b t)
  | [.circle o s ccw] => rotate? (if ccw then t else -t) o s
  | [.move a, .arcBy o sweep] => rotate? (t * sweep) o a
  | ss =>
    ((piecesGo ss origin origin []).map List.reverse).bind fun ps =>
      (straightPieces ps).bind fun qs =>
        let total := qs.foldl (fun acc q => acc + q.2.2) zero
        pointAlong (Scalar.ofRat t * total) qs zero

/-- The point at the fraction `t` of the length of a path of world points, when it is exact: on
one straight segment; on straight segments whose lengths the field holds; on one circle or one
arc given by its turn, when the field holds the direction. `none` otherwise: the position is
floating. A fraction below 0 or above 1 gives the start or the end. -/
def Path.pointAt? (p : Path (K × K)) (t : Rat) : Option (K × K) :=
  match p with
  | .segs ss _ => pointAtSegs? ss t
  | _ => none

/-- The point at the fraction `t` of the length of subpath number `i` of a path, when it is
exact. -/
def Path.subpathPointAt? (p : Path (K × K)) (i : Nat) (t : Rat) : Option (K × K) :=
  p.subpaths[i]?.bind fun ss => pointAtSegs? ss t

/-- On a straight segment, the point at the fraction `t` of the length is the point `t` of the
way between its ends, in every field. -/
theorem Path.pointAt?_segment (a b : K × K) (r : FillRule) (t : Rat) :
    Path.pointAt? (.segs [.move a, .line b] r) t = some (vlerp a b (clamp01 t)) := rfl

end Length

end PILean.Picture
