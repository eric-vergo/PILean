/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Axes.Map
import PILean.Panel.Basic
import PILean.Picture.Lawful

/-!
# Axes: plots in the picture core

`Axes.plot` draws elements in the coordinates of data, with axes, ticks, grid lines and a legend.
The result is a `Panel`, so a plot can stand beside any other figure, and an arrow can go to a tick
or to a datum:

```
def parabola : Panel Rat :=
  Axes.plot { x := .every (-2) 2, y := .every 0 4 }
    [curve "f" (samples (fun x => x ^ 2) (-2) 2),
     dot at(1, 1) |>.named "P"]
```

The body is a list of ordinary elements: `AxisMap.elems` writes them in the coordinates of the
picture, where the marks have the exact places that the data have (`AxisMap.locs_elems`). A plot is
`size` units of the picture wide and high, with its lower left corner at the origin, and the box of
the panel is this rectangle.

## Names

| Name | What it is |
|---|---|
| `x-axis`, `y-axis`, `y2-axis` | the axis lines |
| `x-tick-i`, `y-tick-i`, `y2-tick-i` | the label of tick `i`, from 0 |
| `x-grid-i`, `y-grid-i` | the grid line of tick `i`; none under the line of an axis |
| `x-label`, `y-label`, `y2-label` | the labels of the axes |
| `legend-i`, `legend-text-i` | the sample and the text of entry `i` of the legend |

An element of the body with one of these names is the problem `duplicateName`. A tick without a text
is a named coordinate at its place, and so is a tick that the line of another axis covers, such as
the zero of two axes that cross there.

## Problems

A mistake is a problem of the picture, on the element that has it:

* An axis whose two ends are one number: the axis line is `misused` (`AxisMap.flatText`), and so is
  each element of the body.
* A tick outside its axis (`outsideTick`).
* A path, a marker or an image of the body with a point outside the box of the axes
  (`outsideText`), unless the axes have `overflow := true`. `Axes.cut` gives the parts of a
  polyline inside the box. A circle and an ellipse are measured exactly, a Bézier curve by its
  control points, which can lie outside while the curve does not, and an arc and a bend by their
  ends only. The end of an arc given by its sweep is tested when the field holds it. A text may
  stand outside. A clip is not counted.
* An entry of the legend that names no element of the plot (`legendProblem`).
* An element of `right` in axes without a second vertical axis (`rightText`).

A check in compiled code finds more: `Picture.visibility` lists the marks that are not seen, and a
figure with a linked theorem is written only when there are none. These plots do not pass:

* A line that crosses an axis at a tick covers the stroke of the tick. Leave out this tick, or put
  the axis at another place.
* Bars that cover more than half of the grid lines behind them. Make them narrower than the
  default, or draw no grid.

## Main definitions

* `Tick`, `AxisPlace`, `Axis`, `Axis.every`, `Axis.pi`, `Axis.decades`, `Axis.names`.
* `ratText`, `decimalText`, `piText`: the text of a number at a tick.
* `Axes`, `Axes.map`, `Axes.map2`, `Axes.plot`.
* `numberLine`: one axis, for elements beside it.

## Main results

* `Axes.map_low`, `Axes.map_high`: the corner of the data with the two low ends goes to the origin,
  and the corner with the two high ends to the corner `size` of the box.
-/

namespace PILean.Picture

open Vec

/-! ### An axis -/

/-- A tick of an axis: a number of the data and the text at it. -/
structure Tick (K : Type) where
  /-- The number. -/
  at_ : K
  /-- The text, as LaTeX; `""` for none. -/
  label : String := ""
  deriving DecidableEq, Repr

/-- Where the line of an axis stands. -/
inductive AxisPlace where
  /-- At the low end of the other axis on the page: below the plot, or on its left. -/
  | low
  /-- Above the plot, or on its right, with the labels outside. -/
  | high
  /-- At the zero of the other axis, or at the side nearest to it when the zero is outside. -/
  | origin
  /-- Nowhere: no line, no ticks and no labels. The grid lines are drawn when the axis has them. -/
  | none
  deriving DecidableEq, Repr, Inhabited

/-- An axis: the numbers of the data from `lo` to `hi`, with ticks. Every axis is affine. -/
structure Axis (K : Type) where
  /-- The number at the low end. -/
  lo : K
  /-- The number at the high end. -/
  hi : K
  /-- The ticks. -/
  ticks : List (Tick K) := []
  /-- The numbers of the short ticks, which have no text and no name. -/
  minor : List K := []
  /-- The label of the axis, as LaTeX; `""` for none. That of a vertical axis stands above it. -/
  label : String := ""
  /-- Where the line of the axis stands. -/
  place : AxisPlace := .low
  /-- True if the line ends in an arrow tip at the greater numbers. -/
  tip : Bool := false
  /-- True if a faint line goes through the plot at each tick. -/
  grid : Bool := false
  /-- True if the numbers grow to the left, or downward. -/
  reversed : Bool := false
  deriving DecidableEq, Repr

/-- A rational number as LaTeX: an integer, or a fraction. -/
def ratText (q : Rat) : String :=
  let sign := if q.num < 0 then "-" else ""
  if q.den = 1 then s!"${q.num}$" else s!"${sign}\\frac\{{q.num.natAbs}}\{{q.den}}$"

/-- The number `q` in units of `π` as LaTeX: `π/2` for `1 / 2`. -/
def piText (q : Rat) : String :=
  let sign := if q.num < 0 then "-" else ""
  let top := (if q.num.natAbs = 1 then "" else toString q.num.natAbs) ++ "\\pi"
  if q.num = 0 then "$0$"
  else if q.den = 1 then s!"${sign}{top}$"
  else s!"${sign}\\frac\{{top}}\{{q.den}}$"

/-- The rational number `q` as LaTeX in decimal notation with `digits` digits after the point,
rounded to the nearest such number: `0.5` for `1 / 2` and one digit. The text of a tick is exact
when `digits` is enough for the step of the axis:
`Axis.every 0 1 (1 / 10) (text := decimalText 1)`. -/
def decimalText (digits : Nat) (q : Rat) : String :=
  let n := ((if q < 0 then -q else q) * (10 ^ digits : Nat) + 1 / 2).floor.toNat
  let sign := if q < 0 ∧ n ≠ 0 then "-" else ""
  let part := toString (n % 10 ^ digits)
  let zeros := String.ofList (List.replicate (digits - part.length) '0')
  if digits = 0 then s!"${sign}{n}$" else s!"${sign}{n / 10 ^ digits}.{zeros}{part}$"

/-- The multiples of `step` from `lo` to `hi`, in order; none when `step` is not positive. -/
def multiples (lo hi step : Rat) : List Rat :=
  if step ≤ 0 then []
  else (List.range ((hi / step).floor - (lo / step).ceil + 1).toNat).map fun (i : Nat) =>
    (((lo / step).ceil + (i : Int) : Int) : Rat) * step

namespace Axis

variable {K : Type} [Scalar K]

/-- The axis from `lo` to `hi` with a tick at each multiple of `step`, with the text that `text`
gives of it: a fraction by `ratText`, or a decimal by `decimalText`. -/
def every (lo hi : Rat) (step : Rat := 1) (text : Rat → String := ratText) : Axis K where
  lo := Scalar.ofRat lo
  hi := Scalar.ofRat hi
  ticks := (multiples lo hi step).map fun q => ⟨Scalar.ofRat q, text q⟩

/-- The axis from `lo` to `hi` in units of `π`: the number `1 / 2` is the angle `π/2`. -/
def pi (lo hi : Rat) (step : Rat := 1 / 2) : Axis K := every lo hi step piText

/-- The axis from `lo` to `hi` in powers of ten: the number `k` is `10 ^ k`. The function `decades`
gives the number of a datum. -/
def decades (lo hi : Int) : Axis K := every lo hi 1 fun q => s!"$10^\{{q.num}}$"

/-- The axis with one tick for each text: text `i` is at the number `i + 1`, and the axis goes from
0 to one more than their number. -/
def names (ns : List String) : Axis K where
  lo := Scalar.ofRat 0
  hi := Scalar.ofRat (ns.length + 1 : Nat)
  ticks := ns.zipIdx.map fun (n, i) => ⟨Scalar.ofRat (i + 1 : Nat), n⟩

/-- The axis with a short tick at each multiple of `step` that is not a tick already. -/
def withMinor (a : Axis Rat) (step : Rat) : Axis Rat :=
  { a with minor := (multiples (min a.lo a.hi) (max a.lo a.hi) step).filter fun q =>
      !a.ticks.any (·.at_ == q) }

/-- The number at the left or lower end on the page. -/
def first (a : Axis K) : K := if a.reversed then a.hi else a.lo

/-- The number at the right or upper end on the page. -/
def last (a : Axis K) : K := if a.reversed then a.lo else a.hi

/-- True if the two ends of the axis are one number. -/
def flat (a : Axis K) : Bool := Scalar.isZero (a.last - a.first)

/-- The scale of the axis on a length of `w` units of the picture; zero for a flat axis. -/
def scale (a : Axis K) (w : K) : K :=
  if a.flat then Scalar.ofRat 0 else w / (a.last - a.first)

/-- The place of the number `v` on a length of `w` units of the picture. -/
def at_ (a : Axis K) (w v : K) : K := a.scale w * v + -(a.scale w * a.first)

/-- True if the number is outside the axis. -/
def outside (a : Axis K) (v : K) : Bool :=
  let p := a.at_ (Scalar.ofRat 1) v
  klt p (Scalar.ofRat 0) || klt (Scalar.ofRat 1) p

end Axis

/-! ### Two axes -/

/-- A horizontal axis and a vertical axis, with the size of the plot. -/
structure Axes (K : Type) where
  /-- The horizontal axis. -/
  x : Axis K
  /-- The vertical axis. -/
  y : Axis K
  /-- A second vertical axis on the right side, for elements with a scale of their own. Its `place`
  counts only when it is `none`. -/
  y2 : Option (Axis K) := none
  /-- The width and the height of the plot, in units of the picture. -/
  size : Rat × Rat := (4, 3)
  /-- True if elements may leave the box of the axes. -/
  overflow : Bool := false
  deriving DecidableEq, Repr

/-- The text in the problem `misused` of an element with a point outside the axes. -/
def Axes.outsideText : String := Leaf.fault "it has a point outside the axes"

/-- The text in the problem `misused` of a tick outside its axis. -/
def Axes.outsideTick : String := Leaf.fault "the tick is outside its axis"

/-- The text in the problem `misused` of an entry of a legend whose name `n` no element of the plot
has. -/
def Axes.legendProblem (n : String) : String :=
  Leaf.fault s!"the legend names {n}, which no element of the plot has"

/-- The text in the problem `misused` of an element on the second vertical axis of axes that have
none. -/
def Axes.rightText : String :=
  Leaf.fault "it is drawn on the second vertical axis (`right`), and the axes have none (`y2`)"

namespace Axes

variable {K : Type} [Scalar K]

/-! ### The maps -/

/-- The map from the coordinates of the data to those of the picture. -/
def map (A : Axes K) : AxisMap K where
  sx := A.x.scale (Scalar.ofRat A.size.1)
  sy := A.y.scale (Scalar.ofRat A.size.2)
  tx := -(A.x.scale (Scalar.ofRat A.size.1) * A.x.first)
  ty := -(A.y.scale (Scalar.ofRat A.size.2) * A.y.first)

omit [Scalar K] in
/-- The axes with the second vertical axis in the place of the first; the axes themselves when they
have no second one. -/
def right (A : Axes K) : Axes K := { A with y := A.y2.getD A.y, y2 := none }

/-- The map from the coordinates of the data of the second vertical axis. -/
def map2 (A : Axes K) : AxisMap K := A.right.map

section Field

variable {K : Type} [Lean.Grind.Field K]

private theorem Impl.field_first (x : K) : x + -x = 0 := by grind

private theorem Impl.field_last (w x y : K) (h : ¬ x - y = 0) :
    w / (x - y) * x + -(w / (x - y) * y) = w := by grind

end Field

section Corners

variable [L : LawfulScalar K]

private theorem Impl.at_first (a : Axis K) (w : K) : a.scale w * a.first + -(a.scale w * a.first) =
    (Scalar.ofRat 0 : K) := by
  letI := L.field
  rw [L.add_eq, L.neg_eq, L.ofRat_zero]
  exact Impl.field_first _

private theorem Impl.at_last (a : Axis K) (w : K) (h : a.flat = false) :
    a.scale w * a.last + -(a.scale w * a.first) = w := by
  letI := L.field
  have hz : ¬ a.last - a.first = (Law.zero : K) := by
    rw [← L.isZero_iff]; simpa [Axis.flat] using h
  simp only [Axis.scale, h, Bool.false_eq_true, ite_false]
  simp only [L.sub_eq, L.add_eq, L.neg_eq, L.mul_eq, L.div_eq] at hz ⊢
  exact Impl.field_last _ _ _ hz

/-- The corner of the data with the two low ends of the page goes to the origin. -/
theorem map_low (A : Axes K) : A.map.apply (A.x.first, A.y.first) = origin := by
  simp only [AxisMap.apply, map, Impl.at_first, origin]

/-- The corner of the data with the two high ends of the page goes to the upper right corner of the
box of the plot. -/
theorem map_high (A : Axes K) (hx : A.x.flat = false) (hy : A.y.flat = false) :
    A.map.apply (A.x.last, A.y.last) = (Scalar.ofRat A.size.1, Scalar.ofRat A.size.2) := by
  simp only [AxisMap.apply, map, Impl.at_last _ _ hx, Impl.at_last _ _ hy]

/-- The numbers of the second vertical axis go to the box in the same way. -/
theorem map2_high (A : Axes K) (hx : A.x.flat = false) (hy : (A.y2.getD A.y).flat = false) :
    A.map2.apply (A.x.last, (A.y2.getD A.y).last) =
      (Scalar.ofRat A.size.1, Scalar.ofRat A.size.2) :=
  map_high A.right hx hy

end Corners

/-! ### Lines, ticks and labels -/

/-- What the parts of one axis need to know of the plot. -/
structure Impl.Side (K : Type) where
  /-- The names of the parts start with it. -/
  name : String
  /-- The point of the axis line at the place `p`. -/
  on_ : K → K × K
  /-- The length of the axis on the page. -/
  length : K
  /-- The direction across the axis on which its labels stand. -/
  out : Rat × Rat
  /-- The anchor of a label, on the side of the axis. -/
  anchor : Anchor

/-- The offset by `d` points in the direction `v`. -/
def Impl.along (v : Rat × Rat) (d : Rat) : Rat × Rat := (d * v.1, d * v.2)

/-- The label of tick `i`: a text beside the axis, or a named coordinate when it has none. -/
def Impl.tickLabel (s : Impl.Side K) (n : String) (c : Coord K) (label : String) : Elem K :=
  if label.isEmpty then coord n c
  else node n label |>.pos (.nudge c (Impl.along s.out 5)) s.anchor |>.textSize 8

/-- A short line from the axis at `c`, `d` points long, on the side of the labels: the line of
another axis or of a bar that ends at this axis does not cover it. -/
def Impl.stroke (s : Impl.Side K) (c : Coord K) (d : Rat) : Elem K :=
  segment c (.nudge c (Impl.along s.out d))

/-- The line, the ticks and their labels. Where the line of another axis covers a tick, `covered`
of its place is true, and the tick is a named coordinate alone. -/
def Impl.axisElems (s : Impl.Side K) (a : Axis K) (covered : K → Bool) : List (Elem K) :=
  let pt (v : K) : Coord K := .pt (s.on_ (a.at_ s.length v))
  let start : Coord K := .pt (s.on_ (Scalar.ofRat 0))
  let stop : Coord K := .pt (s.on_ s.length)
  if a.flat then [(coord s!"{s.name}-axis" start).refuse AxisMap.flatText]
  else if a.place == .none then []
  else
    let (p, q) := if a.reversed then (stop, start) else (start, stop)
    let line := (if a.tip then arrow p q else segment p q).named s!"{s.name}-axis"
    let ticks := a.ticks.zipIdx.flatMap fun (t, i) =>
      let n := s!"{s.name}-tick-{i}"
      if a.outside t.at_ then [(coord n (pt t.at_)).refuse outsideTick]
      else if covered (a.at_ s.length t.at_) then [coord n (pt t.at_)]
      else [Impl.stroke s (pt t.at_) 3, Impl.tickLabel s n (pt t.at_) t.label]
    let minor := a.minor.flatMap fun v =>
      if a.outside v then [(Impl.stroke s (pt v) 2).refuse outsideTick]
      else if covered (a.at_ s.length v) then [] else [Impl.stroke s (pt v) 2]
    line :: (ticks ++ minor)

/-- The place on a length of `w` units of the zero of an axis: the nearest end when the zero is
outside. -/
def Impl.zeroAt (a : Axis K) (w : K) : K :=
  Panel.Impl.greatest (Scalar.ofRat 0) (Panel.Impl.least w (a.at_ w (Scalar.ofRat 0)))

/-- The place across the plot of the line of the axis `a`, for the other axis `b` on a length of
`w` units. -/
def Impl.across (a b : Axis K) (w : K) : K :=
  match a.place with
  | .high => w
  | .origin => Impl.zeroAt b w
  | _ => Scalar.ofRat 0

/-- True if the line of the axis is drawn. -/
def Impl.drawn (a : Axis K) : Bool := a.place != .none && !a.flat

/-- The grid lines of an axis, from `p` to `q` at each tick but those where the line of another axis
covers it. -/
def Impl.gridElems (name : String) (a : Axis K) (w : K) (covered : K → Bool) (p q : K → K × K) :
    List (Elem K) :=
  if !a.grid || a.flat then []
  else a.ticks.zipIdx.flatMap fun (t, i) =>
    if a.outside t.at_ || covered (a.at_ w t.at_) then []
    else [segment (.pt (p (a.at_ w t.at_))) (.pt (q (a.at_ w t.at_))) |>.faint
      |>.onLayer .background |>.named s!"{name}-grid-{i}"]

/-- The label `text` of an axis, `d` points from `c`; nothing for no text. -/
def Impl.axisLabel (name text : String) (a : Axis K) (c : K × K) (d : Rat × Rat)
    (anchor : Anchor) : List (Elem K) :=
  if text.isEmpty || a.place == .none then []
  else [node s!"{name}-label" text |>.pos (.nudge (.pt c) d) anchor]

/-- The axes without the data: the grid lines, the lines of the axes, the ticks and the labels. -/
def furniture (A : Axes K) : List (Elem K) :=
  let w : K := Scalar.ofRat A.size.1
  let h : K := Scalar.ofRat A.size.2
  let z : K := Scalar.ofRat 0
  let yx := Impl.across A.x A.y h
  let xy := Impl.across A.y A.x w
  -- the lines of the axes that stand at a place across the plot
  let upright (p : K) : Bool := (Impl.drawn A.y && keq p xy) ||
    ((A.y2.map Impl.drawn).getD false && keq p w)
  let level (p : K) : Bool := Impl.drawn A.x && keq p yx
  let sx : Impl.Side K := { name := "x", on_ := fun p => (p, yx), length := w
                            out := if A.x.place == .high then (0, 1) else (0, -1)
                            anchor := if A.x.place == .high then .south else .north }
  let sy : Impl.Side K := { name := "y", on_ := fun p => (xy, p), length := h
                            out := if A.y.place == .high then (1, 0) else (-1, 0)
                            anchor := if A.y.place == .high then .west else .east }
  let s2 : Impl.Side K :=
    { name := "y2", on_ := fun p => (w, p), length := h, out := (1, 0), anchor := .west }
  -- a label at the right end keeps clear of the labels of a vertical axis there
  let busy := A.y2.isSome || A.y.place == .high
  let top : Rat := if A.x.place == .high then 16 else 5
  -- a tick at the end of another axis goes away from it, and one inside is covered by it
  Impl.gridElems "x" A.x w upright (fun p => (p, z)) (fun p => (p, h)) ++
  Impl.gridElems "y" A.y h level (fun p => (z, p)) (fun p => (w, p)) ++
  Impl.axisElems sx A.x (fun p => A.x.place == .origin && klt z yx && upright p) ++
  Impl.axisElems sy A.y (fun p => A.y.place == .origin && klt z xy && level p) ++
  ((A.y2.map fun a => Impl.axisElems s2 a fun _ => false).getD []) ++
  Impl.axisLabel "x" A.x.label A.x (w, yx) (if busy then (10, -6) else (6, 0))
    (if busy then .northWest else .west) ++
  Impl.axisLabel "y" A.y.label A.y (xy, h) (0, top) .south ++
  ((A.y2.map fun a => Impl.axisLabel "y2" a.label a (w, h) (0, top) .south).getD [])

/-! ### What is outside the axes -/

/-- The box that a mark of the data stays in: the interval of the abscissas, and that of the
ordinates when it counts. -/
structure Impl.Bounds (K : Type) where
  /-- The least and the greatest abscissa. -/
  x : K × K
  /-- The least and the greatest ordinate. -/
  y : Option (K × K)

/-- True if the interval from `c - √r` to `c + √r` leaves the interval `b`. No square root is
taken. -/
def Impl.Bounds.leaves (b : K × K) (c r : K) : Bool :=
  let out (d : K) : Bool := klt d (Scalar.ofRat 0) || klt (d * d) r
  out (c - b.1) || out (b.2 - c)

/-- True if the ellipse about `o` with the conjugate radii `u` and `v` leaves the box; with two
radii of zero, the point `o`. -/
def Impl.Bounds.misses (b : Impl.Bounds K) (o u v : K × K) : Bool :=
  leaves b.x o.1 (u.1 * u.1 + v.1 * v.1) ||
    (b.y.map fun y => leaves y o.2 (u.2 * u.2 + v.2 * v.2)).getD false

/-- True if the location is an exact point outside the box. -/
def Impl.Bounds.missesLoc (b : Impl.Bounds K) : SLoc K → Bool
  | .exact p => b.misses p.world origin origin
  | .deferred .. => false

/-- True if a segment has a point outside the box, without what the segments before it tell: an arc
is tested by the location that it goes to, and one given by its sweep is not. -/
def Impl.Bounds.missesSeg (b : Impl.Bounds K) : Seg (SLoc K) → Bool
  | .circle o c _ =>
    match o.world?, c.world? with
    | some o, some c => b.misses o (vsub c o) (vperp (vsub c o))
    | _, _ => false
  | .ellipse o u v =>
    match o.world?, u.world?, v.world? with
    | some o, some u, some v => b.misses o (vsub u o) (vsub v o)
    | _, _, _ => false
  | .arc _ to _ => b.missesLoc to
  | .arcBy .. => false
  | s => s.coords.any b.missesLoc

/-- True if one of the segments has a point outside the box, from the current point `cur` of a
subpath that started at `start`. An arc is tested by the point where it ends, when the field holds
it. -/
def Impl.Bounds.missesSegs (b : Impl.Bounds K) :
    List (Seg (SLoc K)) → Picture.Impl.Cur K → Picture.Impl.Cur K → Bool
  | [], _, _ => false
  | s :: ss, cur, start =>
    let step := segStep s cur start
    (match s, step.cur with
      | .arc .., .at_ e | .arcBy .., .at_ e => b.misses e origin origin
      | _, _ => b.missesSeg s) || missesSegs b ss step.cur step.start

/-- True if a path has a point outside the box: for a Boolean operation, by the regions that can
hold a point of the result. -/
def Impl.Bounds.missesPath (b : Impl.Bounds K) : Path (SLoc K) → Bool
  | .segs ss _ => b.missesSegs ss .other .other
  | .ofName _ => false
  | .op .inter p q => missesPath b p && missesPath b q
  | .op .diff p _ => missesPath b p
  | .op _ p q => missesPath b p || missesPath b q

/-- True if a mark has a point outside the box: a path, a marker of a point, or an image. -/
def Impl.Bounds.missesMark {B : Type} (b : Impl.Bounds K) : Mark.ShapeOf (SPos K) B K → Bool
  | .path p => b.missesPath p
  | .node c _ shape .. => shape == .dot && b.missesLoc c
  | .raster lo hi _ => b.missesLoc lo || b.missesLoc hi
  | _ => false

/-- The elements `es`, numbered from `i`, with each one that has a mark outside the box refused.
`st` is the state of the resolution before them. -/
def Impl.Bounds.check (b : Impl.Bounds K) (ctx : Ctx K) : Nat → List (Elem K) → St K → List (Elem K)
  | _, [], _ => []
  | i, e :: es, st =>
    let st := e.resolveInto ctx i { st with marks := [] }
    (if st.marks.any fun mk => b.missesMark mk.shape then e.refuse outsideText else e) ::
      check b ctx (i + 1) es st

/-- The elements `es` after the elements `before`, with each one that has a mark outside the box
refused. -/
def Impl.Bounds.apply (b : Impl.Bounds K) (before es : List (Elem K)) : List (Elem K) :=
  let ctx := Picture.rootCtx { elems := before ++ es }
  b.check ctx before.length es (Elem.resolveListInto ctx 0 before {})

/-! ### The legend -/

mutual

/-- The element with the id `n` under the scope with the id `pre`, with the change of style that it
inherits and its own. -/
def Impl.find (n pre : String) (sty : StyleDelta) : Elem K → Option (Elem K × StyleDelta)
  | .leaf l =>
    let own : StyleDelta := match l with
      | .path _ _ st _ | .node _ _ _ _ st .. | .fit _ _ _ st | .annot _ _ st => st
      | _ => {}
    if !l.name.isEmpty && joinId pre l.name == n then some (.leaf l, own.over sty) else none
  | .scope s body =>
    let id := if s.name.isEmpty then pre else joinId pre s.name
    if !s.name.isEmpty && id == n then some (.scope s body, s.style.over sty)
    else findIn n id (s.style.over sty) body

/-- The first element of a list with the id `n`, as `Impl.find` gives it. -/
def Impl.findIn (n pre : String) (sty : StyleDelta) :
    List (Elem K) → Option (Elem K × StyleDelta)
  | [] => none
  | e :: es => (find n pre sty e).or (findIn n pre sty es)

end

mutual

/-- True if the first leaf of the element is a marker of a point. -/
def Impl.marker : Elem K → Bool
  | .leaf (.node _ _ _ _ st ..) => st.shape == some .dot
  | .leaf _ => false
  | .scope _ body => markerIn body

/-- True if the first leaf of the elements is a marker of a point. -/
def Impl.markerIn : List (Elem K) → Bool
  | [] => false
  | e :: _ => marker e

end

/-- The style of the sample of an element with the style `d`: its line alone. For a filled element
it is a line of 2 points in the ink of the fill. -/
def Impl.sampleStyle (d : StyleDelta) : StyleDelta :=
  let line : StyleDelta :=
    { use := d.use, stroke := d.stroke, width := d.width, dash := d.dash, opacity := d.opacity
      double := d.double, strokeOpacity := d.strokeOpacity }
  match d.fill with
  | some (.flat i _) | some (.pattern _ i) =>
    { line with stroke := some i, width := some 2, dash := none, double := none }
  | _ => line

/-- The distance in points between the lines of a legend. -/
def Impl.legendStep : Rat := 12

/-- The legend at the corner, the side or the center `at_` of the plot: for each entry, which is a
name and a text, a sample of the line of the element of that name among `es`, or its marker, and
the text beside it. At a right corner the samples are on the right of the texts. -/
def legendElems (A : Axes K) (at_ : Anchor) (es : List (Elem K))
    (entries : List (String × String)) : List (Elem K) :=
  let (fx, fy) : Rat × Rat := match at_ with
    | .northWest => (0, 1) | .north => (1 / 2, 1) | .northEast => (1, 1)
    | .west => (0, 1 / 2) | .east => (1, 1 / 2)
    | .southWest => (0, 0) | .south => (1 / 2, 0) | .southEast => (1, 0)
    | _ => (1 / 2, 1 / 2)
  let c : Coord K := .pt (Scalar.ofRat (fx * A.size.1), Scalar.ofRat (fy * A.size.2))
  let rest : Rat := Impl.legendStep * (entries.length - 1 : Nat)
  let top : Rat := if fy = 1 then -10 else if fy = 0 then 10 + rest else rest / 2
  let left : Rat := if fx = 1 then -26 else if fx = 0 then 10 else -20
  entries.zipIdx.flatMap fun ((n, text), i) =>
    let y : Rat := top - Impl.legendStep * i
    let label := node s!"legend-text-{i}" text |>.pos
      (.nudge c (if fx = 1 then left - 4 else left + 20, y)) (if fx = 1 then .east else .west)
      |>.textSize 8
    match Impl.findIn n "" {} es with
    | none => [label.refuse (legendProblem n)]
    | some (e, d) =>
      let sample : Elem K := if Impl.marker e then dot (.nudge c (left + 8, y))
        else segment (.nudge c (left, y)) (.nudge c (left + 16, y))
      [sample |>.style (Impl.sampleStyle d) |>.named s!"legend-{i}", label]

/-! ### Plots -/

/-- The plot of the elements `body`, in the coordinates of the data, and of the elements `right`, in
the coordinates of the horizontal axis and the second vertical axis; axes without one (`Axes.y2`)
refuse them. An entry of `legend` is the
name of an element of the plot and a text; `legendAt` is the corner of the plot where the legend
stands. -/
def plot (A : Axes K) (body : List (Elem K)) (right : List (Elem K) := [])
    (legend : List (String × String) := []) (legendAt : Anchor := .northEast) : Panel K :=
  let w : K := Scalar.ofRat A.size.1
  let h : K := Scalar.ofRat A.size.2
  let z : K := Scalar.ofRat 0
  let axes := A.furniture
  -- without a second vertical axis the elements of `right` have no scale
  let right' := if A.y2.isSome then A.map2.elems right else []
  let data := A.map.elems body ++ right'
  let data := if A.overflow then data
    else Impl.Bounds.apply { x := (z, w), y := some (z, h) } axes data
  let data := if A.y2.isSome then data else data ++ right.map (·.refuse rightText)
  { name := "", lo := origin, hi := (w, h)
    body := axes ++ data ++ A.legendElems legendAt (body ++ right) legend }

end Axes

/-! ### A number line -/

/-- One axis, `width` units of the picture long, with the elements `body` over it: an abscissa of
the body is a number of the axis, and an ordinate is in units of the picture, with the axis at 0.
The names are those of the horizontal axis of a plot, and the box of the panel is the segment of the
axis. An element with a point outside the axis is refused as in a plot, unless `overflow` is
true. -/
def numberLine {K : Type} [Scalar K] (a : Axis K) (width : Rat) (body : List (Elem K))
    (overflow : Bool := false) : Panel K :=
  let w : K := Scalar.ofRat width
  let z : K := Scalar.ofRat 0
  let m : AxisMap K := ⟨a.scale w, Scalar.ofRat 1, -(a.scale w * a.first), z⟩
  let side : Axes.Impl.Side K :=
    { name := "x", on_ := fun p => (p, z), length := w, out := (0, -1), anchor := .north }
  let axis := Axes.Impl.axisElems side a (fun _ => false) ++
    Axes.Impl.axisLabel "x" a.label a (w, z) (6, 0) .west
  { name := "", lo := origin, hi := (w, z)
    body := axis ++ if overflow then m.elems body
      else Axes.Impl.Bounds.apply { x := (z, w), y := none } axis (m.elems body) }

end PILean.Picture
