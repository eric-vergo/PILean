/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Raster.Canvas
import PILean.Picture.Tips
import PILean.Picture.Theme

/-!
# Patterns and shadings

The fills of a region that are not one color: the patterns (`Pattern`: parallel lines, a grid,
dots, stars, bricks, a checkerboard) and the shadings (`Shading`: along an axis, radial, the
ball).

A pattern is drawn over the box of its region, and the caller clips it to the region. The lines
and the figures of a pattern are at fixed places of the page (multiples of the period from the
origin of the page), so that the pattern of two regions side by side continues from one to the
other. The lengths of a pattern are points on the page: they do not change with the scale of the
picture.

A shading is a gradient of the canvas (`Raster.Paint`) over the box of its region.

What a theorem can state about a filled region is the data: the path of the mark and the `Paint`
of its style. How a pattern or a shading looks is the renderer's; a shading has no exact
content at all (a color between two stops is a floating computation of the writer).

## Main definitions

* `Pattern.Drawn`, `Pattern.draw`: the lines and the figures of a pattern over a box.
* `Shading.paint`: the gradient of a shading over a box.
-/

namespace PILean.Picture

open PILean PILean.Exact

/-- The lines and the figures of a pattern over a box. -/
structure Pattern.Drawn where
  /-- The lines, stroked at the width `width`. -/
  lines : Outline := {}
  /-- The width of the lines. -/
  width : Float := 0
  /-- The figures, filled. -/
  figures : Outline := {}
  deriving Inhabited

namespace Pattern

/-- The most lines or figures of one pattern in one region. A pattern with more (a period that is
very small for its region) is drawn with this many. -/
def maxCount : Nat := 20000

/-- The whole numbers `k` with `lo ≤ k * step ≤ hi`, at most `maxCount` of them. -/
def multiples (lo hi step : Float) : List Float :=
  if !(step > 0) || !(hi ≥ lo) || !lo.isFinite || !hi.isFinite then []
  else
    let first := (lo / step).ceil
    let count := min maxCount (((hi / step).floor - first + 1).toUInt64.toNat)
    (List.range count).map fun i => (first + i.toFloat) * step

/-- Parallel lines in the direction of the turn `angle`, `sep` apart, over the box. -/
def parallel (angle : Turn) (sep : Float) (box : Box) : Array OutlineCmd :=
  let u := FloatField.unit angle
  let dir : Point := ⟨u.1, u.2⟩
  let nor := Curve.perp dir
  let corners : List Point := [⟨box.x0, box.y0⟩, ⟨box.x1, box.y0⟩, ⟨box.x1, box.y1⟩,
    ⟨box.x0, box.y1⟩]
  let along := corners.map (Curve.dot dir)
  let across := corners.map (Curve.dot nor)
  let lo := fun (xs : List Float) => xs.foldl min (xs.headD 0)
  let hi := fun (xs : List Float) => xs.foldl max (xs.headD 0)
  (multiples (lo across) (hi across) sep).toArray.flatMap fun k =>
    #[OutlineCmd.move ((k * nor) + (lo along * dir)), .line ((k * nor) + (hi along * dir))]

/-- The pattern over the box `box` of the page. A pattern of a small picture (`tile`) draws
nothing here: the renderer repeats the small picture. -/
def draw (p : Pattern) (box : Box) : Drawn :=
  match p with
  | .lines angle sep width =>
    { lines := ⟨parallel angle (max 0.25 (toFloat sep)) box⟩, width := max 0 (toFloat width) }
  | .grid angle sep width =>
    let s := max 0.25 (toFloat sep)
    { lines := ⟨parallel angle s box ++ parallel (angle + 1 / 4) s box⟩,
      width := max 0 (toFloat width) }
  | .dots sep radius =>
    let s := max 0.25 (toFloat sep)
    let r := toFloat radius
    let xs := multiples (box.x0 - r) (box.x1 + r) s
    let ys := (multiples (box.y0 - r) (box.y1 + r) s).take (maxCount / max 1 xs.length)
    { figures := ⟨ys.toArray.flatMap fun y => xs.toArray.flatMap fun x =>
        Curve.circle ⟨x, y⟩ ⟨x + r, y⟩⟩ }
  | .stars sep radius points =>
    let s := max 0.25 (toFloat sep)
    let r := toFloat radius
    let n := max 3 points
    let star := fun (c : Point) =>
      (Tips.polygon ((List.range (2 * n)).map fun (i : Nat) =>
        let u := FloatField.unit (((i : Nat) : Rat) / ((2 * n : Nat) : Rat) + 1 / 4)
        let k := if i % 2 == 0 then r else 0.4 * r
        (⟨c.x + k * u.1, c.y + k * u.2⟩ : Point))).cmds
    let xs := multiples (box.x0 - r) (box.x1 + r) s
    let ys := (multiples (box.y0 - r) (box.y1 + r) s).take (maxCount / max 1 xs.length)
    { figures := ⟨ys.toArray.flatMap fun y => xs.toArray.flatMap fun x => star ⟨x, y⟩⟩ }
  | .bricks w h width =>
    let bw := max 0.5 (toFloat w)
    let bh := max 0.5 (toFloat h)
    let rows := multiples (box.y0 - bh) box.y1 bh
    let courses : Array OutlineCmd := rows.toArray.flatMap fun y =>
      #[OutlineCmd.move ⟨box.x0, y⟩, .line ⟨box.x1, y⟩]
    let joints : Array OutlineCmd := rows.toArray.flatMap fun y =>
      -- every other course is moved by half a brick
      let odd := ((y / bh).round.toInt64.toInt % 2 != 0)
      let shift := if odd then bw / 2 else 0
      ((multiples (box.x0 - shift) (box.x1 - shift) bw).take (maxCount / max 1 rows.length)
        ).toArray.flatMap fun x => #[OutlineCmd.move ⟨x + shift, y⟩, .line ⟨x + shift, y + bh⟩]
    { lines := ⟨courses ++ joints⟩, width := max 0 (toFloat width) }
  | .checkerboard size =>
    let s := max 0.5 (toFloat size)
    let xs := multiples (box.x0 - s) box.x1 s
    let ys := (multiples (box.y0 - s) box.y1 s).take (maxCount / max 1 xs.length)
    { figures := ⟨ys.toArray.flatMap fun y => xs.toArray.flatMap fun x =>
        if ((x / s).round.toInt64.toInt + (y / s).round.toInt64.toInt) % 2 == 0 then
          (Outline.rect x y s s).cmds
        else #[]⟩ }
  | .tile _ => {}

end Pattern

/-- The gradient of a shading over the box `box` of the page (`y` up), in the colors of the
theme. -/
def Shading.paint (th : Theme) (s : Shading) (box : Box) : Raster.Paint :=
  let c : Point := ⟨(box.x0 + box.x1) / 2, (box.y0 + box.y1) / 2⟩
  let hw := (box.x1 - box.x0) / 2
  let hh := (box.y1 - box.y0) / 2
  let stopsOf := fun (stops : List (Rat × Ink)) =>
    (stops.map fun (o, i) => ({ offset := toFloat o, color := th.rgba i } : Raster.Stop)).toArray
  match s with
  | .axis stops angle =>
    let u := FloatField.unit angle
    let reach := hw * u.1.abs + hh * u.2.abs
    .linear ⟨c.x - reach * u.1, c.y - reach * u.2⟩ ⟨c.x + reach * u.1, c.y + reach * u.2⟩
      (stopsOf stops)
  | .radial stops center =>
    .radial ⟨c.x + toFloat center.1 * hw, c.y + toFloat center.2 * hh⟩
      (hw * hw + hh * hh).sqrt (stopsOf stops)
  | .ball i =>
    .radial ⟨c.x - 0.3 * hw, c.y + 0.3 * hh⟩ (1.3 * max hw hh)
      (stopsOf [(0, .mix i (.rgba ⟨255, 255, 255, 255⟩) (17 / 20)), (1 / 2, i),
        (1, .mix i (.rgba ⟨0, 0, 0, 255⟩) (1 / 2))])

end PILean.Picture
