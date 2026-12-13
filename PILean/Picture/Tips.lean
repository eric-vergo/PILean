/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Style
import PILean.Picture.Region

/-!
# Arrow tips

The outlines of the arrow tips of a picture (`TipKind`, the range of TikZ's `arrows.meta`), and
their places at the ends of a path.

A tip is drawn in its own frame: the path arrives along the `x` axis, and the point of the tip
(its *tip end*) is the origin, so the tip ends exactly where the path ends. `Tips.shape` gives the
pieces of a tip, its length, and the distance from its tip end at which the line of the path stops
(its *line end*), so that the line does not show beside the point of the tip. `Tips.place` puts
the tips of one end on the path and gives the length to cut from the line.

On a curve, a tip is set on the chord from the point of the path at the length of the tip back
from its tip end to the tip end (`TipFit.flex`), so that its point and its back are on the path;
with `TipFit.quick` it is set on the tangent at its tip end.

What a theorem can state about a tip is the data: the `Tip` values of the style of a mark. The
outline of a tip, its size and the length cut from the line are the renderer's, in floating
point; they depend on the line width of the theme. A path with a tip still has its exact ends in
its mark: the mark is not changed by the tip.

## Main definitions

* `Tips.Piece`, `Tips.Geom`, `Tips.shape`: a tip in its own frame.
* `Tips.place`: the tips of one end of a subpath on the page, and the length cut from the line.
-/

namespace PILean.Picture.Tips

open PILean PILean.Exact

/-- A piece of a tip: an outline that is filled, stroked, or both. -/
structure Piece where
  /-- The outline. -/
  outline : Outline
  /-- True if the outline is filled. -/
  fill : Bool := false
  /-- The width of the line of the outline; zero for no line. -/
  stroke : Float := 0
  /-- True if the line has round ends and corners. -/
  round : Bool := true
  /-- The ink of the fill, when it is not the ink of the path. -/
  fillInk : Option Ink := none
  /-- The ink of the line, when it is not the ink of the path. -/
  ink : Option Ink := none
  deriving Inhabited

/-- A tip in its own frame (`x` along the path, the tip end at the origin, `y` to the left). -/
structure Geom where
  /-- The pieces. -/
  pieces : Array Piece := #[]
  /-- The length of the tip along the path, from its tip end to its back. -/
  length : Float := 0
  /-- The distance from the tip end at which the line of the path stops. -/
  lineEnd : Float := 0
  deriving Inhabited

/-- A closed polygon. -/
def polygon (ps : List Point) : Outline :=
  match ps with
  | [] => {}
  | p :: rest => ⟨#[OutlineCmd.move p] ++ rest.toArray.map OutlineCmd.line ++ #[.close]⟩

/-- An open polyline. -/
def polyline (ps : List Point) : Outline := Outline.polyline ps.toArray

/-- The outline with each point mapped. -/
def mapPoints (f : Point → Point) (o : Outline) : Outline :=
  ⟨o.cmds.map fun
    | .move p => .move (f p)
    | .line p => .line (f p)
    | .quad c p => .quad (f c) (f p)
    | .cubic a b p => .cubic (f a) (f b) (f p)
    | .close => .close⟩

/-- The basic size of a tip: `a` points and `b` line widths. -/
def size (a b w : Float) : Float := a + b * w

/-- The tip `t` for a line of the width `w`, in its own frame. `gap` is the gap of a double line
(zero for a single line), which the tip of an implication spans.

The length and the width of each kind are a number of points and a number of line widths, in the
manner of `arrows.meta`; `Tip.length`, `Tip.width` and `Tip.inset` replace them, and `Tip.scale`
multiplies them. -/
def shape (t : Tip) (w : Float) (gap : Float := 0) : Geom :=
  let k := toFloat t.scale
  let lw := (t.lineWidth.map toFloat).getD w
  let len := fun (d : Float) => k * (t.length.map toFloat).getD d
  let wid := fun (d : Float) => k * (t.width.map toFloat).getD d
  let ins := fun (d : Float) => k * (t.inset.map toFloat).getD d
  -- a hollow tip is the line of its outline, with round corners: the outline is moved back by
  -- half the line, so that the line ends at the tip end, and the line of the path stops at the
  -- back of the outline (`back` from the tip end)
  let filledTo := fun (o : Outline) (l lineEnd back : Float) =>
    if t.hollow then
      ({ pieces := #[{ outline := mapPoints (fun p => ⟨p.x - lw / 2, p.y⟩) o, stroke := lw }],
         length := l + lw / 2, lineEnd := back + lw / 2 } : Geom)
    else
      ({ pieces := #[{ outline := o, fill := true, round := t.round }], length := l, lineEnd }
        : Geom)
  let filled := fun (o : Outline) (l lineEnd : Float) => filledTo o l lineEnd l
  let stroked := fun (os : List Outline) (l lineEnd : Float) =>
    ({ pieces := os.toArray.map fun o => { outline := o, stroke := lw }, length := l, lineEnd }
      : Geom)
  let h := lw / 2
  let base : Geom := match t.kind with
    | .stealth =>
      let l := len (size 3 4.5 w)
      let wd := wid (0.75 * l)
      let i := ins (0.325 * l)
      filledTo (polygon [⟨0, 0⟩, ⟨-l, wd / 2⟩, ⟨-l + i, 0⟩, ⟨-l, -wd / 2⟩])
        l (max (w * l / wd) (l - i - 0.15 * l)) (l - i)
    | .latex | .classical =>
      let l := len (size 3 4.5 w)
      let wd := wid (0.75 * l)
      let o : Outline := ⟨#[.move ⟨0, 0⟩,
        .cubic ⟨-0.4 * l, 0.06 * wd⟩ ⟨-0.8 * l, 0.28 * wd⟩ ⟨-l, wd / 2⟩, .line ⟨-l, -wd / 2⟩,
        .cubic ⟨-0.8 * l, -0.28 * wd⟩ ⟨-0.4 * l, -0.06 * wd⟩ ⟨0, 0⟩, .close]⟩
      filled o l (0.8 * l)
    | .triangle =>
      let wd := wid (size 2.5 4 w)
      let l := len (0.866 * wd)
      filled (polygon [⟨0, 0⟩, ⟨-l, wd / 2⟩, ⟨-l, -wd / 2⟩]) l (0.85 * l)
    | .kite =>
      let l := len (size 3.5 5 w)
      let wd := wid (0.6 * l)
      let i := ins (0.3 * l)
      filled (polygon [⟨0, 0⟩, ⟨-l + i, wd / 2⟩, ⟨-l, 0⟩, ⟨-l + i, -wd / 2⟩]) l (0.85 * l)
    | .square | .rectangle =>
      let l := len (size 2.5 3 w)
      let wd := wid (if t.kind == .square then l else 0.6 * l)
      filled (polygon [⟨0, wd / 2⟩, ⟨-l, wd / 2⟩, ⟨-l, -wd / 2⟩, ⟨0, -wd / 2⟩]) l (0.5 * l)
    | .diamond | .turnedSquare =>
      let l := len (size 3.5 5 w)
      let wd := wid (if t.kind == .turnedSquare then l else 0.6 * l)
      filled (polygon [⟨0, 0⟩, ⟨-l / 2, wd / 2⟩, ⟨-l, 0⟩, ⟨-l / 2, -wd / 2⟩]) l (0.75 * l)
    | .circle | .ellipse =>
      let l := len (size 2.4 3.2 w)
      let wd := wid (if t.kind == .circle then l else 0.6 * l)
      filled ⟨Curve.ellipse ⟨-l / 2, 0⟩ ⟨0, 0⟩ ⟨-l / 2, wd / 2⟩⟩ l (0.5 * l)
    | .buttCap => filled (polygon [⟨0, h⟩, ⟨-h, h⟩, ⟨-h, -h⟩, ⟨0, -h⟩]) h h
    | .roundCap =>
      filled ⟨#[.move ⟨-h, h⟩] ++ Curve.arcBy ⟨-h, 0⟩ ⟨-h, h⟩ (-1 / 2) ++ #[.close]⟩ h h
    | .triangleCap => filled (polygon [⟨0, 0⟩, ⟨-h, h⟩, ⟨-h, -h⟩]) h h
    | .fastRound =>
      filled ⟨#[.move ⟨-h, h⟩] ++ Curve.arcBy ⟨-h, 0⟩ ⟨-h, h⟩ (-1 / 2) ++
        #[.line ⟨-3 * h, -h⟩, .line ⟨-2 * h, 0⟩, .line ⟨-3 * h, h⟩, .close]⟩ (3 * h) (3 * h)
    | .fastTriangle =>
      filled (polygon [⟨0, 0⟩, ⟨-h, h⟩, ⟨-3 * h, h⟩, ⟨-2 * h, 0⟩, ⟨-3 * h, -h⟩, ⟨-h, -h⟩])
        (3 * h) (3 * h)
    | .straightBarb =>
      let l := len (size 1.5 3 w)
      let wd := wid (size 3 4 w)
      stroked [polyline [⟨-l - h, wd / 2⟩, ⟨-h, 0⟩], polyline [⟨-l - h, -wd / 2⟩, ⟨-h, 0⟩]]
        (l + h) h
    | .to | .cmRightarrow | .implies =>
      -- the tip of Computer Modern's arrow: two curved barbs, in units of `u`
      let u := (if t.kind == .implies then 1.6 else 1) * k * (0.28 + 0.3 * w)
      let sx := (t.length.map fun l => toFloat l / (3.75 * (0.28 + 0.3 * w))).getD 1
      let sy := (if t.kind == .implies then gap / (8 * u) + 1 else 1) *
        (t.width.map fun x => toFloat x / (8 * (0.28 + 0.3 * w))).getD 1
      let p := fun (x y : Float) => (⟨(x - 0.75) * u * sx - h, y * u * sy⟩ : Point)
      let barb := fun (s : Float) => (⟨#[.move (p (-3) (4 * s)),
        .cubic (p (-2.75) (2.5 * s)) (p 0 (0.25 * s)) (p 0.75 0)]⟩ : Outline)
      -- the two lines of a double line stop where the barbs cross them
      let rail := (gap + w) / 2
      let cross : Float := Id.run do
        let b : Curve.Bez := ⟨#[p (-3) 4, p (-2.75) 2.5, p 0 0.25, p 0.75 0]⟩
        for i in [0:65] do
          let q := b.at_ (i.toFloat / 64)
          if q.y ≤ rail then return -q.x
        return h
      stroked [barb 1, barb (-1)] (3.75 * u * sx + h)
        (if t.kind == .implies && gap > 0 then cross else h)
    | .arcBarb | .parenthesis =>
      let l := len (size 1.5 3 w)
      let wd := wid (size 3 4 w)
      -- an arc through the tip end: its center is behind the tip (arc barb) or in front of it
      let back := t.kind == .arcBarb
      let r := (l * l + wd * wd / 4) / (2 * l)
      let c : Point := if back then ⟨-h - r, 0⟩ else ⟨-h - l + r, 0⟩
      let apex : Point := if back then ⟨-h, 0⟩ else ⟨-h - l, 0⟩
      let e := fun (s : Float) => (if back then ⟨-h - l, s * wd / 2⟩ else ⟨-h, s * wd / 2⟩ : Point)
      let side := fun (s : Float) =>
        (⟨#[.move apex] ++ (Curve.arcToward c apex (e s) ((s > 0) == back)).1⟩ : Outline)
      stroked [side 1, side (-1)] (l + h) (if back then h else l + h)
    | .hooks =>
      let r := k * (t.width.map (toFloat · / 4)).getD (size 0.9 1.5 w)
      let hook := fun (s : Rat) =>
        (⟨#[.move ⟨-r - h, 0⟩] ++ Curve.arcBy ⟨-r - h, toFloat s * r⟩ ⟨-r - h, 0⟩ (s / 2)⟩
          : Outline)
      stroked [hook 1, hook (-1)] (r + h) (r + h)
    | .bar =>
      let wd := wid (size 3 4 w)
      stroked [polyline [⟨-h, 0⟩, ⟨-h, wd / 2⟩], polyline [⟨-h, 0⟩, ⟨-h, -wd / 2⟩]] lw h
    | .teeBarb =>
      let l := len (size 1.5 2 w)
      let wd := wid (size 3 4 w)
      stroked [polyline [⟨-l, 0⟩, ⟨-l, wd / 2⟩], polyline [⟨-l, 0⟩, ⟨-l, -wd / 2⟩]] (l + h) 0
    | .bracket =>
      let l := len (size 1.5 2 w)
      let wd := wid (size 3 4 w)
      stroked [polyline [⟨-h, 0⟩, ⟨-h, wd / 2⟩, ⟨-h - l, wd / 2⟩],
        polyline [⟨-h, 0⟩, ⟨-h, -wd / 2⟩, ⟨-h - l, -wd / 2⟩]] (l + h) h
    | .rays n =>
      let l := len (size 3 4 w)
      let n := max n 2
      -- the ray nearest to the direction of the path ends at the tip end
      let r := l / 2 - h
      let c : Point := ⟨-(r * (FloatField.unit (1 / ((2 * n : Nat) : Rat))).1 + h), 0⟩
      let ray := fun (i : Nat) =>
        let u := FloatField.unit (((2 * i + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat))
        polyline [c, ⟨c.x + r * u.1, c.y + r * u.2⟩]
      stroked ((List.range n).map ray) l (-c.x)
  -- the options: one half, mirrored, slanted, reversed
  let slant := toFloat t.slant
  let l := base.length
  let f := fun (p : Point) =>
    let y := if t.swapped then -p.y else p.y
    let x := if t.reversed then -l - p.x else p.x
    (⟨x + slant * y, y⟩ : Point)
  let keep := fun (pc : Piece) =>
    match t.half with
    | .both => some pc
    | side =>
      let s : Float := if side == .left then 1 else -1
      if pc.fill then
        let big := 4 * l + 4 * lw + 8
        let halfPlane := polygon [⟨-big, 0⟩, ⟨big, 0⟩, ⟨big, s * big⟩, ⟨-big, s * big⟩]
        some { pc with outline :=
          Region.combine .inter pc.outline halfPlane .nonZero .nonZero 0.01 }
      else
        -- a stroked piece is kept when it is on the side
        let on := pc.outline.cmds.all fun c => c.points.all fun p => s * p.y ≥ -1e-9
        if on then some pc else none
  { pieces := (base.pieces.filterMap keep).map fun pc =>
      { pc with outline := mapPoints f pc.outline, fillInk := t.fill, ink := t.ink },
    length := l, lineEnd := if t.reversed then l - base.lineEnd else base.lineEnd }

/-- The tips `ts` of the end of the open subpath `s` (the first tip at the end, the next ones
inward), for a line of the width `w`, on the page; and the length to cut from the end of the
line. A tip is set on the chord from the point of the path at its length back from its tip end
(on the tangent at its tip end for `TipFit.quick`). The line stops at the line end of the first
tip. -/
def place (ts : List Tip) (w : Float) (s : Curve.Sub) (gap : Float := 0) : Array Piece × Float :=
  Id.run do
    let total := s.length
    if !(total > 0) then return (#[], 0)
    let mut out : Array Piece := #[]
    let mut offset : Float := 0
    let mut cut : Float := 0
    let mut first := true
    for t in ts do
      let g := shape t w gap
      let (tipEnd, tangent) := s.pointAt (total - offset)
      let dir : Point :=
        if t.fit == .quick || !(g.length > 0) then tangent
        else Curve.unit (tipEnd - (s.pointAt (total - offset - g.length)).1) tangent
      let left := Curve.perp dir
      let toPage := fun (p : Point) => tipEnd + (p.x * dir) + (p.y * left)
      out := out ++ g.pieces.map fun pc => { pc with outline := mapPoints toPage pc.outline }
      if first then cut := g.lineEnd
      first := false
      offset := offset + g.length + toFloat t.sep
    return (out, min cut total)

end PILean.Picture.Tips
