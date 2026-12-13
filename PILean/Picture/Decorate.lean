/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Tips
import PILean.Picture.Place

/-!
# Decorations

The outlines that a decoration (`Decoration`) draws in place of a path or along it: zigzags, a
saw, a snake, a coil, bumps, a bent line, a brace, ticks, the strokes of a border, waves,
crosses, triangles, shapes, and marks at fractions of the length of the path.

A decoration follows the path by its length on the page: a point of the decoration is the point
of the path at a length from its start, moved to the left of the direction of the path there
(to the right for `Decoration.mirror`). The lengths not decorated at the two ends (`pre`, `post`)
stay the path. A whole number of periods is put on the decorated part, so that the decoration
ends on the path: the length of one period is the nearest to `Decoration.segment` that does so.

What a theorem can state about a decorated path is the data: the path of the mark, which is the
path that is decorated, and the `Decoration` value of its style. The outline of the decoration is
the renderer's, in floating point. A mark at a fraction of the length of the path
(`DecorationKind.markings`) is at an exact point where the picture says so: the mark of the path
has the reason `length` when it is not (`alongWhy`).

## Main definitions

* `Decorate.Result`: the line that is drawn, the pieces, and the texts and small pictures that
  the caller draws.
* `Decorate.decorate`: the decoration of one subpath.
-/

namespace PILean.Picture.Decorate

open PILean PILean.Exact

/-- What a decoration draws for one subpath. -/
structure Result where
  /-- The line that is drawn in place of the path, in the style of the path. -/
  line : Outline := {}
  /-- Pieces drawn after the line: marks along the path. -/
  pieces : Array Tips.Piece := #[]
  /-- Texts along the path: the text, the point of its baseline and its direction. -/
  texts : Array (String × Point × Point) := #[]
  /-- Small pictures along the path: the name, the point and the direction. -/
  pics : Array (String × Point × Point) := #[]
  deriving Inhabited

/-- A smooth curve through the points (Catmull–Rom, as cubic Bézier curves), from the first. -/
def smooth (ps : Array Point) : Array OutlineCmd := Id.run do
  let n := ps.size
  if n < 2 then return #[]
  let at_ := fun (i : Int) =>
    ps[(max 0 (min (n - 1 : Int) i)).toNat]?.getD ⟨0, 0⟩
  let mut out := #[OutlineCmd.move (at_ 0)]
  for i in [0:n - 1] do
    let p0 := at_ (i - 1)
    let p1 := at_ i
    let p2 := at_ (i + 1)
    let p3 := at_ (i + 2)
    out := out.push (.cubic (p1 + ((1 / 6 : Float) * (p2 - p0)))
      (p2 - ((1 / 6 : Float) * (p3 - p1)))
      p2)
  return out

/-- The most periods of a decoration on one subpath. A decoration with more (a period that is
very short for its path) is drawn with this many, longer, periods. -/
def maxPeriods : Nat := 20000

/-- The decoration `d` of the subpath `s`, for a line of the width `w`. -/
def decorate (d : Decoration) (s : Curve.Sub) (w : Float)
    (shapes : List (String × ShapeDef) := []) : Result := Id.run do
  let total := s.length
  let pre := max 0 (toFloat d.pre)
  let post := max 0 (toFloat d.post)
  let span := total - pre - post
  let a := toFloat d.amplitude
  let sign : Float := if d.mirror then -1 else 1
  let raise := toFloat d.raise
  -- the point at the length `l` from the start of the decorated part, `off` to the left
  let at_ := fun (l off : Float) =>
    let (p, dir) := s.pointAt (pre + l)
    p + ((sign * off + raise) * Curve.perp dir)
  let dirAt := fun (l : Float) => (s.pointAt (pre + l)).2
  let whole := Curve.ofSubs #[s]
  if !(span > 0) || !(total > 0) then return { line := whole }
  let seg := max 0.5 (toFloat d.segment)
  let n := min maxPeriods (max 1 ((span / seg).round.toUInt64.toNat))
  let p := span / n.toFloat
  let head := (s.cut 0 pre).cmds
  let tail := (s.cut (total - post) total).cmds
  -- a line through the decorated part, joined to the parts that are not decorated
  let noMove := fun (cs : Array OutlineCmd) => cs.filter fun
    | .move _ => false
    | _ => true
  let through := fun (body : Array OutlineCmd) =>
    ({ line := ⟨head ++ (if head.isEmpty then body else noMove body) ++ noMove tail⟩ } : Result)
  let periods := fun (f : Float → Array OutlineCmd) =>
    (List.range n).foldl (fun acc k => acc ++ f (k.toFloat * p)) #[OutlineCmd.move (at_ 0 0)]
  let stroke := fun (o : Outline) => ({ outline := o, stroke := w } : Tips.Piece)
  let seg2 := fun (x y : Point) => (⟨#[.move x, .line y]⟩ : Outline)
  let steps := (List.range (n + 1)).map fun k => k.toFloat * p
  match d.kind with
  | .zigzag =>
    return through (periods fun l =>
      #[.line (at_ (l + p / 4) a), .line (at_ (l + 3 * p / 4) (-a)), .line (at_ (l + p) 0)])
  | .straightZigzag =>
    return through (periods fun l =>
      #[.line (at_ (l + p / 4) 0), .line (at_ (l + 3 * p / 8) a), .line (at_ (l + 5 * p / 8) (-a)),
        .line (at_ (l + 3 * p / 4) 0), .line (at_ (l + p) 0)])
  | .saw =>
    return through (periods fun l => #[.line (at_ (l + p) a), .line (at_ (l + p) 0)])
  | .snake =>
    let k : Float := 0.5235987755982988
    return through (periods fun l =>
      #[.cubic (at_ (l + p / 12) (k * a)) (at_ (l + p / 6) a) (at_ (l + p / 4) a),
        .cubic (at_ (l + p / 3) a) (at_ (l + 5 * p / 12) (k * a)) (at_ (l + p / 2) 0),
        .cubic (at_ (l + 7 * p / 12) (-k * a)) (at_ (l + 2 * p / 3) (-a))
          (at_ (l + 3 * p / 4) (-a)),
        .cubic (at_ (l + 5 * p / 6) (-a)) (at_ (l + 11 * p / 12) (-k * a)) (at_ (l + p) 0)])
  | .coil =>
    -- a helix seen from the side: twelve points of each turn, joined by a smooth curve
    let asp := toFloat d.aspect
    let pts := (List.range (12 * n + 1)).toArray.map fun (i : Nat) =>
      let u := FloatField.unit ((i : Rat) / 12)
      let l := i.toFloat * p / 12 + asp * a * (1 - u.1)
      at_ (max 0 (min span l)) (a * u.2)
    return through (smooth pts)
  | .bumps =>
    return through (periods fun l =>
      #[.cubic (at_ l (4 * a / 3)) (at_ (l + p) (4 * a / 3)) (at_ (l + p) 0)])
  | .bent =>
    return through #[.move (at_ 0 0),
      .cubic (at_ (span / 3) (4 * a / 3)) (at_ (2 * span / 3) (4 * a / 3)) (at_ span 0)]
  | .brace =>
    -- the brace of PGF: two hooks at the ends and the point at the fraction `aspect`
    let m := toFloat d.aspect * span
    let a' := min a (span / 4)
    let q := fun (x y : Float) => at_ x (y * a)
    let h := a' -- the length of a hook along the path
    return through #[.move (q 0 0),
      .cubic (q (0.15 * h) 0.3) (q (0.5 * h) 0.5) (q h 0.5), .line (q (m - h) 0.5),
      .cubic (q (m - 0.5 * h) 0.5) (q (m - 0.15 * h) 0.7) (q m 1),
      .cubic (q (m + 0.15 * h) 0.7) (q (m + 0.5 * h) 0.5) (q (m + h) 0.5), .line (q (span - h) 0.5),
      .cubic (q (span - 0.5 * h) 0.5) (q (span - 0.15 * h) 0.3) (q span 0)]
  | .ticks =>
    let pieces := steps.toArray.map fun l => stroke (seg2 (at_ l (-a)) (at_ l a))
    return { line := whole, pieces }
  | .border =>
    let u := FloatField.unit d.angle
    let pieces := steps.toArray.map fun l =>
      let v := Curve.turn (u.1, sign * u.2) (dirAt l)
      stroke (seg2 (at_ l 0) (at_ l 0 + (a * v)))
    return { line := whole, pieces }
  | .waves | .expandingWaves =>
    let grow := d.kind == .expandingWaves
    let half : Turn := if d.angle < 0 then 0 else if d.angle > 1 / 4 then 1 / 4 else d.angle
    let pieces := (steps.drop 1).toArray.map fun l =>
      let dir := dirAt l
      let r := if grow then l else max a 0.5
      let c := at_ l 0 - (r * dir)
      let from_ := c + (r * Curve.turn (FloatField.unit (-half)) dir)
      stroke ⟨#[.move from_] ++ Curve.arcBy c from_ (2 * half)⟩
    return { pieces }
  | .crosses =>
    let pieces := steps.toArray.flatMap fun l =>
      let c := at_ l 0
      let dir := dirAt l
      let u := (a / 2) * (dir + Curve.perp dir)
      let v := (a / 2) * (dir - Curve.perp dir)
      #[stroke (seg2 (c - u) (c + u)), stroke (seg2 (c - v) (c + v))]
    return { pieces }
  | .triangles =>
    let pieces : Array Tips.Piece := (steps.dropLast).toArray.map fun l =>
      { outline := Tips.polygon [at_ l a, at_ l (-a), at_ (l + min p (2 * a)) 0], fill := true }
    return { pieces }
  | .shapes sh =>
    let pieces := steps.toArray.map fun l =>
      let nd : NodeGeom := { center := at_ l 0, hw := a, hh := a, shape := sh }
      stroke (nd.outline shapes)
    return { pieces }
  | .text t => return { line := {}, texts := #[(t, at_ 0 0, dirAt 0)] }
  | .markings ms =>
    let mut r : Result := { line := whole }
    for (f, marking) in ms do
      let f := toFloat (if f < 0 then 0 else if f > 1 then 1 else f)
      let (c, dir) := s.pointAt (f * total)
      let left := Curve.perp dir
      match marking with
      | .tip t =>
        -- the tip end is at the point, the tip in the direction of the path
        let g := Tips.shape t w
        let toPage := fun (q : Point) => c + (q.x * dir) + (q.y * left)
        let placed := g.pieces.map fun pc => { pc with outline := Tips.mapPoints toPage pc.outline }
        r := { r with pieces := r.pieces ++ placed }
      | .text t => r := { r with texts := r.texts.push (t, c, dir) }
      | .shape sh size =>
        let h := toFloat size / 2
        let nd : NodeGeom := { center := c, hw := h, hh := h, shape := sh }
        r := { r with pieces := r.pieces.push (stroke (nd.outline shapes)) }
      | .cross size =>
        let u := (toFloat size / 2) * (dir + left)
        let v := (toFloat size / 2) * (dir - left)
        let both := #[stroke (seg2 (c - u) (c + u)), stroke (seg2 (c - v) (c + v))]
        r := { r with pieces := r.pieces ++ both }
      | .tick len =>
        let v := (toFloat len / 2) * left
        r := { r with pieces := r.pieces.push (stroke (seg2 (c - v) (c + v))) }
      | .pic name => r := { r with pics := r.pics.push (name, c, dir) }
    return r

end PILean.Picture.Decorate
