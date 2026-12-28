/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import PILean.Plot.Scale
import PILean.Plot.Sample
import PILean.Canvas
import PILean.Style
import PILean.Sort
import PILean.CheckLevel

/-!
# Figures

A figure is a Lean value: a size, a title, a style and panels in a grid. Each panel has two axes,
series and annotations. `Figure.draw` lays it out as a drawing on the vector canvas
(`PILean.Canvas`). From this drawing, `Figure.toSvg` and `Figure.toPng` write the same picture.

* **Series**: lines (with markers), scatter points, steps, areas and bands (fill between two
  curves), and bars (grouped or stacked, on a categorical axis). Also histograms, graphs of
  functions (sampled adaptively, broken at poles and jumps: `sampleFunction`) and error bars.
* **Axes**: linear or logarithmic (`ScaleKind`). They have domains from the data widened to whole
  ticks (the interval of graphs of functions alone is kept as it is), or given domains. They have
  major ticks with labels, minor ticks, a grid, and an axis label.
* **Panels** in a grid of `columns`, with shared horizontal or vertical axes. A shared axis is one
  axis: it has one domain, or one list of categories, for all panels, and tick labels only on the
  outer panels. A domain that some of the panels give is that of all of them. When the panels give
  different domains or kinds of axis, or fitting equal units puts their ticks out of line, they
  cannot share it (`Figure.sharingFault?`). Each panel has its own axis with its tick labels,
  and the checks report it (`ProblemKind.sharedAxis`). A panel with `equalAspect` gives
  one unit as many pixels across as down. Its plot area is narrowed or shortened, and centered.
* **Legend**: one row (wrapped when long) under the title, with each series' label after a swatch of
  its mark. It is drawn when a figure has more than one labeled series.
* **Annotations**: text at a point, horizontal and vertical reference lines with labels, and a
  labeled point. Also shaded horizontal and vertical bands with labels, drawn under the series.
* **Craft**: plot areas on whole pixels and one-pixel lines on pixel centers. Text is measured with
  the style's text engine. Nothing is drawn in a series color but the series' marks.

**Data that does not fit.** These rules apply:

* Non-finite values are left out (a line is broken there, and a point alone between two gaps is a
  dot).
* A given domain that an axis cannot have, such as one that starts at 0 on a logarithmic axis, gives
  place to another one, and the checks report it (`ProblemKind.badDomain`).
* Points at or below zero are left out on a logarithmic axis. Bars and histograms start at zero, so
  they are not drawn on a logarithmic vertical axis; of a stack, this is the lowest bar only.
  Neither is the region of an area with a base at or below zero, a band where one of its edges is
  at or below zero, or a point with its error bar when the bar ends there. The checks report this
  (`ProblemKind.baseOffAxis`).
* The interval of a function that starts at or below zero is shown on a logarithmic horizontal axis
  from the least positive value of the data of the panel, or from a tenth of its end. The checks
  report this too (`ProblemKind.baseOffAxis`).
* A panel without a single finite value shows its axes on `[0, 1]` and the note "No data".
* A constant series gets an interval around its value (`niceTicks`).
* Huge values are drawn (coordinates are clamped in the output) and labeled in E-notation.
* A function's automatic vertical domain leaves out the extreme 2 % of its samples at each end when
  they lie far beyond the rest. Otherwise a pole can flatten the curve.

## Main definitions

* `Series`, `Annotation`, `Axis`, `Panel`, `Figure`.
* `Figure.draw`, `Figure.toSvg`, `Figure.toImage`, `Figure.toPng`.
-/

namespace PILean.Plot

open PILean Canvas

/-- How a step series turns: after each point (`post`), before it (`pre`) or half-way. -/
inductive StepAt where
  /-- The value holds until the next point. -/
  | post
  /-- The value holds from the previous point. -/
  | pre
  /-- The value changes half-way between points. -/
  | mid
  deriving BEq, Inhabited, Repr

/-- What a panel draws. -/
inductive Series where
  /-- A line through points in order, with markers when `markers`. The line is broken at every point
  that has no position; a point alone between two gaps is a dot. -/
  | line (label : String) (points : Array Point) (color : Option Rgba := none)
      (markers : Bool := false) (dash : Array Float := #[])
  /-- Points as markers. -/
  | scatter (label : String) (points : Array Point) (color : Option Rgba := none)
      (radius : Option Float := none)
  /-- A step function through points. -/
  | step (label : String) (points : Array Point) (color : Option Rgba := none)
      (at_ : StepAt := .post)
  /-- The region between a line through points and the value `base`, with the line. The line and
  the region are split at every point that is not finite; a point alone between two gaps is a dot
  without a region. A `base` that is not finite gives the
  line without the region. -/
  | area (label : String) (points : Array Point) (base : Float := 0)
      (color : Option Rgba := none)
  /-- The region between two curves over the same `xs` (fill between), optionally with the
  middle line `mid`. The region is split wherever `x`, `lo` or `hi` is not finite
  (`PanelLayout.bandRegions`), and the middle line wherever `x` or `mid` is not finite. -/
  | band (label : String) (xs lo hi : Array Float) (mid : Option (Array Float) := none)
      (color : Option Rgba := none)
  /-- Bars on a categorical horizontal axis: the categories, and a series of values per group. The
  bars are grouped side by side, or stacked. Several of these in one panel share the axis: it has
  the categories of all of them, and their bars stand side by side. -/
  | bars (categories : Array String) (groups : Array (String × Array Float))
      (stacked : Bool := false) (colors : Array Rgba := #[])
  /-- A histogram of values: `bins` bins (by default from the number of values), counts or a
  density. When a panel has several of these, their bars are drawn as outlines with a translucent
  region, so that no bar hides another. -/
  | histogram (label : String) (values : Array Float) (bins : Option Nat := none)
      (density : Bool := false) (color : Option Rgba := none)
  /-- The graph of `f` on `[x0, x1]`, sampled adaptively. For samples of an exact function on a
  grid, use `Series.ofExact`. -/
  | function (label : String) (f : Float → Float) (x0 x1 : Float) (color : Option Rgba := none)
      (dash : Array Float := #[])
  /-- Points with vertical error bars, `(below, above)` each. -/
  | errorBars (label : String) (points : Array Point) (err : Array (Float × Float))
      (color : Option Rgba := none)
  deriving Inhabited

/-- A note on a panel, in data coordinates. -/
inductive Annotation where
  /-- Text with its anchor at a point. -/
  | text (at_ : Point) (s : String) (anchor : Svg.Anchor := .start)
  /-- A horizontal reference line at `y`, labeled at its right end. -/
  | hline (y : Float) (label : String := "")
  /-- A vertical reference line at `x`, labeled at its top. -/
  | vline (x : Float) (label : String := "")
  /-- A point, marked and labeled. -/
  | point (at_ : Point) (label : String)
  /-- A shaded horizontal band from `lo` to `hi` on the vertical axis, across the panel, drawn under
  the series and labeled at its top left. It is in the style's muted ink unless a color is given. It
  is drawn at the style's `areaOpacity`. -/
  | hband (lo hi : Float) (label : String := "") (color : Option Rgba := none)
  /-- A shaded vertical band from `lo` to `hi` on the horizontal axis, likewise. -/
  | vband (lo hi : Float) (label : String := "") (color : Option Rgba := none)
  deriving Inhabited

/-- An axis. -/
structure Axis where
  /-- The axis label. -/
  label : String := ""
  /-- The scale's kind. -/
  scale : ScaleKind := .linear
  /-- A fixed domain. By default, the domain is the data's extent widened to whole ticks. -/
  domain : Option (Float × Float) := none
  /-- True if the domain includes zero (bars and areas include their base anyway). -/
  includeZero : Bool := false
  deriving Inhabited

/-- A panel: a title, two axes, series and annotations. -/
structure Panel where
  /-- The panel's title. -/
  title : String := ""
  /-- The horizontal axis. -/
  x : Axis := {}
  /-- The vertical axis. -/
  y : Axis := {}
  /-- The series, drawn in order. -/
  series : Array Series := #[]
  /-- The annotations, drawn over the series (bands under them). -/
  notes : Array Annotation := #[]
  /-- True if one unit takes as many pixels across as down (both axes linear). To make it so, the
  plot area is narrowed or shortened, centered in its cell. -/
  equalAspect : Bool := false
  /-- True if the panel is bare on purpose. A bare panel has no axis labels, and it can have several
  series that neither a legend nor direct labels name. `PILean.Plot.Check` does not ask for them. -/
  bare : Bool := false
  deriving Inhabited

/-- A figure. -/
structure Figure where
  /-- Width. -/
  width : Float := 640
  /-- Height. -/
  height : Float := 400
  /-- The title. -/
  title : String := ""
  /-- The panels, row by row. -/
  panels : Array Panel := #[]
  /-- The number of columns of the grid. -/
  columns : Nat := 1
  /-- True if the panels share one horizontal axis (`Figure.sharesX`). -/
  shareX : Bool := false
  /-- True if the panels share one vertical axis (`Figure.sharesY`). -/
  shareY : Bool := false
  /-- True if the legend is drawn (when there is more than one labeled series). -/
  legend : Bool := true
  /-- The style. -/
  style : Style := Style.light
  /-- How the labeling checks (`PILean.Plot.Check`) are applied when the figure is rendered. -/
  checks : CheckLevel := .warn
  deriving Inhabited

/-! ### Data -/

/-- The bins of a histogram: their edges and counts. The bin width is a nice number near
`(max - min) / k` for `k` the given count or `⌈√n⌉` (between 5 and 60).

A value on an edge is counted in the bin on the right of this edge. The edges and the values are
rounded numbers, so a value that is below an edge by at most `10⁻¹⁴` of the greatest magnitude of
the data is on this edge. This is some tens of units in the last place, more than the rounding of
the edges and of decimal data. -/
def histogramBins (values : Array Float) (bins : Option Nat) : Array (Float × Float × Nat) :=
  Id.run do
  let vs := values.filter Float.isFinite
  if vs.isEmpty then return #[]
  let lo := vs.foldl min (vs[0]?.getD 0)
  let hi := vs.foldl max (vs[0]?.getD 0)
  let k := max 1 (bins.getD (max 5 (min 60 (vs.size.toFloat.sqrt.ceil.toUInt64.toNat))))
  let t := niceTicks lo hi k
  let w := t.step
  if !(w > 0) then return #[(lo - 0.5, lo + 0.5, vs.size)]
  let start := Float.ofInt (floorInt (lo / w + 1e-9)) * w
  let n := max 1 (ceilInt ((hi - start) / w - 1e-9)).toNat
  -- the rounding of the data and of the edges, in widths of a bin
  let tol := min 0.01 (max lo.abs hi.abs / w * 1e-14)
  let n := if n.toFloat ≤ (hi - start) / w + tol then n + 1 else n
  if n > 10000 then return #[]
  let mut counts := Array.replicate n 0
  for v in vs do
    let i := (floorInt ((v - start) / w + tol)).toNat
    let i := if i ≥ n then n - 1 else i
    counts := counts.modify i (· + 1)
  return (List.range n).toArray.map fun i =>
    (start + i.toFloat * w, start + (i + 1).toFloat * w, counts[i]?.getD 0)

/-- The extent of some values, `none` for none. -/
def extentOf (vs : Array Float) : Option (Float × Float) :=
  if vs.isEmpty then none else some (vs.foldl min (vs[0]?.getD 0), vs.foldl max (vs[0]?.getD 0))

/-- The points a series spans (its function series span only their interval's ends). -/
def Series.points : Series → Array Point
  | .line _ ps .. | .scatter _ ps .. | .step _ ps .. => ps
  | .area _ ps base _ => ps ++ ps.map fun p => ⟨p.x, base⟩
  | .band _ xs lo hi _ _ => (xs.zip lo).map (fun (x, y) => ⟨x, y⟩) ++
      (xs.zip hi).map (fun (x, y) => ⟨x, y⟩)
  | .errorBars _ ps err _ => (ps.zip err).foldl (fun acc (p, (l, h)) =>
      (acc.push ⟨p.x, p.y - l⟩).push ⟨p.x, p.y + h⟩) #[]
  | .histogram _ vs bins density _ =>
      let total := (vs.filter Float.isFinite).size.toFloat
      (histogramBins vs bins).foldl (fun acc (a, b, c) =>
        let h := if density then c.toFloat / (total * (b - a)) else c.toFloat
        (acc.push ⟨a, 0⟩).push ⟨b, h⟩) #[]
  | .bars cats groups stacked _ => Id.run do
      let mut out : Array Point := #[⟨0, 0⟩]
      for i in [0:cats.size] do
        let vals := groups.map fun (_, vs) => (vs[i]?).getD 0
        let vals := vals.filter Float.isFinite
        let (t, b) := if stacked then
            (vals.foldl (fun a v => a + max 0 v) 0, vals.foldl (fun a v => a + min 0 v) 0)
          else (vals.foldl max 0, vals.foldl min 0)
        out := (out.push ⟨i.toFloat, t⟩).push ⟨i.toFloat, b⟩
      return out
  | .function _ _ x0 x1 _ _ => #[⟨x0, 0⟩, ⟨x1, 0⟩]

/-- A series' horizontal and vertical extents on axes of kinds `xk` and `yk` (values that have no
position are left out). A function series has no vertical extent of its own here. -/
def Series.extent (s : Series) (xk yk : ScaleKind) :
    Option (Float × Float) × Option (Float × Float) :=
  let okX := fun (v : Float) => Float.isFinite v && (xk != .log || v > 0)
  let okY := fun (v : Float) => Float.isFinite v && (yk != .log || v > 0)
  match s with
  | .function _ _ x0 x1 _ _ => (extentOf (#[x0, x1].filter okX), none)
  | _ =>
    -- only points with a position on both axes count
    let pts := s.points.filter fun p => okX p.x && okY p.y
    (extentOf (pts.map (·.x)), extentOf (pts.map (·.y)))

/-- The union of two optional intervals. -/
def unionExt : Option (Float × Float) → Option (Float × Float) → Option (Float × Float)
  | some (a, b), some (c, d) => some (min a c, max b d)
  | some e, none | none, some e => some e
  | none, none => none

/-- The vertical extent of a function's samples over `[x0, x1]` (400 equal steps). It leaves out the
extreme 2 % at each end when they lie far beyond the rest. -/
def functionExtent (f : Float → Float) (x0 x1 : Float) (yk : ScaleKind) :
    Option (Float × Float) := Id.run do
  if !(Float.isFinite x0 && Float.isFinite x1) || x1 < x0 then return none
  let n := 400
  let ys := ((List.range (n + 1)).toArray.map fun i =>
    f (x0 + (x1 - x0) * i.toFloat / n.toFloat)).filter fun v => v.isFinite && (yk != .log || v > 0)
  if ys.isEmpty then return none
  let s := ys.sortStable (· < ·)
  let at_ := fun (q : Float) => (s[(q * (s.size - 1).toFloat).round.toUInt64.toNat]?).getD 0
  let (lo, hi) := (s[0]?.getD 0, s.back?.getD 0)
  let core := at_ 0.95 - at_ 0.05
  if core > 0 && (hi - lo) > 12 * core then return some (at_ 0.02, at_ 0.98)
  return some (lo, hi)

/-! ### Layout -/

/-- A panel laid out: its plot area, scales, and whether its tick labels show. -/
structure PanelLayout where
  /-- The plot area. -/
  area : Box
  /-- The horizontal scale (for bars, the categories' indices `0 … n - 1` at band centers). -/
  sx : Scale
  /-- The vertical scale. -/
  sy : Scale
  /-- The categories of a bar panel. -/
  categories : Array String := #[]
  /-- True if the horizontal tick labels and axis label show. -/
  xLabels : Bool := true
  /-- True if the vertical tick labels and axis label show. -/
  yLabels : Bool := true
  /-- True if the panel has data. -/
  hasData : Bool := true
  deriving Inhabited

/-- True if the series is the graph of a function on an interval that starts at or below zero and
ends above it, so that a logarithmic horizontal axis has no place for its start. -/
def Series.fromBelowZero : Series → Bool
  | .function _ _ x0 x1 .. => x0.isFinite && x1.isFinite && x0 ≤ 0 && 0 < x1
  | _ => false

/-- A panel's data extents on both axes. On a logarithmic horizontal axis, the interval of a
function that starts at or below zero starts at the least positive value of the data, or at a tenth
of its end when there is no lower one. -/
def Panel.extents (p : Panel) : Option (Float × Float) × Option (Float × Float) :=
  let (ex, ey) := p.series.foldl (init := (none, none)) fun (ex, ey) s =>
    let (a, b) := s.extent p.x.scale p.y.scale
    (unionExt ex a, unionExt ey b)
  let ex := ex.map fun (lo, hi) =>
    if p.x.scale == .log && lo == hi && p.series.any (·.fromBelowZero) then (hi / 10, hi)
    else (lo, hi)
  (ex, ey)

/-- A panel's vertical extent, with its functions' samples included, over the horizontal domain. -/
def Panel.yExtent (p : Panel) (xd : Float × Float) : Option (Float × Float) :=
  p.series.foldl (init := p.extents.2) fun acc s => match s with
    | .function _ f x0 x1 _ _ =>
      unionExt acc (functionExtent f (max x0 xd.1) (min x1 xd.2) p.y.scale)
    | _ => acc

/-- The categories `all`, then those of `cats` that it does not have, and the place of each of
`cats` in the result. A name that `cats` has several times has as many places. -/
def placeCategories (all cats : Array String) : Array String × Array Nat :=
  cats.foldl (init := (all, #[])) fun (all, slots) c =>
    match (List.range all.size).find? fun i => all[i]? == some c && !slots.contains i with
    | some i => (all, slots.push i)
    | none => (all.push c, slots.push all.size)

/-- The categories of a panel's bars, if it has bars: those of its first series of bars, then those
that only a later one has. -/
def Panel.categories (p : Panel) : Array String :=
  p.series.foldl (init := #[]) fun acc s => match s with
    | .bars cats .. => (placeCategories acc cats).1
    | _ => acc

/-- The number of bars that a series puts side by side at a category. -/
def Series.columns : Series → Nat
  | .bars _ groups stacked _ => if stacked then 1 else max groups.size 1
  | _ => 0

/-- The given domain `d` of an axis, for data of the extent `data`. On a logarithmic axis, where a
start at or below 0 has no place, the axis starts at the least positive value of the data;
`Figure.domainProblems` reports it. -/
def Axis.startAbove (a : Axis) (d : Float × Float) (data : Option (Float × Float)) :
    Float × Float :=
  match a.scale, data with
  | .log, some (lo, _) => if d.1 ≤ 0 && 0 < lo && lo < d.2 then (lo, d.2) else d
  | _, _ => d

/-- Why the panels of a figure cannot share the horizontal axis (or, for `false`, the vertical one),
with the first panel that differs from one before it: some have categories of bars and others have
numbers, or a different scale, or they give different domains. The domain that a panel with
categories gives has no effect, and a panel without series has no kind of its own. `none` when
the domains and kinds agree. -/
private def Figure.domainFault? (fig : Figure) (horizontal : Bool) :
    Option (Nat × String) := Id.run do
  let mut kind : Option (Bool × ScaleKind) := none
  let mut domain : Option (Float × Float) := none
  for h : i in [0:fig.panels.size] do
    let p := fig.panels[i]
    let a := if horizontal then p.x else p.y
    let named := horizontal && !p.categories.isEmpty
    if named || !p.series.isEmpty || a.domain.isSome then
      let own := (named, if named then .linear else a.scale)
      match kind with
      | none => kind := some own
      | some k => if k != own then return some (i, "different kinds of axis")
    if !named then
      if let some d := a.domain then
        match domain with
        | none => domain := some d
        | some e => if e.1 != d.1 || e.2 != d.2 then return some (i, "different domains")
  return none

/-- The target number of ticks for an axis `len` pixels long. -/
def tickTarget (st : Style) (len : Float) : Nat :=
  max 2 ((st.tickDensity.toFloat * len / 400).round.toUInt64.toNat)

/-- A legend entry: label, color, dashed, and the swatch's kind (`line`, `line-marker`,
`marker`, `fill`). -/
abbrev LegendEntry := String × Rgba × Bool × String

/-- The labeled series of a figure for its legend, in order, without repeats. -/
def Figure.legendEntries (fig : Figure) : Array LegendEntry := Id.run do
  let mut out : Array LegendEntry := #[]
  for p in fig.panels do
    let mut i := 0
    for s in p.series do
      match s with
      | .bars _ groups _ colors =>
        for h : j in [0:groups.size] do
          let name := groups[j].1
          let (c, d) := fig.style.seriesColor (i + j)
          let c := (colors[j]?).getD c
          if !name.isEmpty && !out.any (·.1 == name) then out := out.push (name, c, d, "fill")
        i := i + groups.size
      | _ =>
        let (c0, d) := fig.style.seriesColor i
        let (label, c, kind) := match s with
          | .line l _ c m _ => (l, c.getD c0, if m then "line-marker" else "line")
          | .scatter l _ c _ => (l, c.getD c0, "marker")
          | .step l _ c _ => (l, c.getD c0, "line")
          | .area l _ _ c => (l, c.getD c0, "fill")
          | .band l _ _ _ _ c => (l, c.getD c0, "fill")
          | .histogram l _ _ _ c => (l, c.getD c0, "fill")
          | .function l _ _ _ c _ => (l, c.getD c0, "line")
          | .errorBars l _ _ c => (l, c.getD c0, "marker")
          | .bars .. => ("", c0, "fill")
        if !label.isEmpty && !out.any (·.1 == label) then out := out.push (label, c, d, kind)
        i := i + 1
  return out

/-- The legend's rows: entries with their x offsets, wrapped to `width`. -/
def legendRows (st : Style) (entries : Array LegendEntry) (width : Float) :
    Array (Array (Float × LegendEntry)) := Id.run do
  let mut rows := #[]
  let mut row := #[]
  let mut x : Float := 0
  for e in entries do
    let w := st.swatch + 6 + st.text.width e.1 st.legendSize
    if x > 0 && x + w > width then
      rows := rows.push row; row := #[]; x := 0
    row := row.push (x, e)
    x := x + w + st.legendGap
  if !row.isEmpty then rows := rows.push row
  return rows

/-- The height of a line of text of `size`. -/
def lineHeight (st : Style) (size : Float) : Float :=
  size * (st.text.ascent + st.text.descent) * 1.15

/-- True if a figure draws its legend. -/
def Figure.showsLegend (fig : Figure) : Bool := fig.legend && fig.legendEntries.size > 1

/-- The top of the panel grid: below the title and the legend. -/
def Figure.gridTop (fig : Figure) : Float := Id.run do
  let st := fig.style
  let mut top := st.margin
  if !fig.title.isEmpty then top := top + lineHeight st st.titleSize + st.titleGap
  if fig.showsLegend then
    let rws := legendRows st fig.legendEntries (fig.width - 2 * st.margin)
    top := top + rws.size.toFloat * lineHeight st st.legendSize * 1.25 + st.titleGap * 0.5
  return top

/-- The part of a plot area in which spans `dx` across and `dy` down take the same number of pixels
per unit. The part is centered in the area and has whole-pixel edges. For spans that are not
positive and finite, the part is the area itself. -/
def equalAspectArea (a : Box) (dx dy : Float) : Box :=
  if !(dx > 0) || !(dy > 0) || dx.isInf || dy.isInf then a
  else
    let k := min (a.width / dx) (a.height / dy)
    let w := (k * dx).round
    let h := (k * dy).round
    let x0 := (a.x0 + (a.width - w) / 2).round
    let y0 := (a.y0 + (a.height - h) / 2).round
    ⟨x0, y0, x0 + w, y0 + h⟩

/-- One axis's labels and the signed offset printed next to the axis, if any. -/
private structure TickText where
  label : Float → String
  caption : String := ""
  right : Float := 0
  deriving Inhabited

/-- The maximum label width in the figure's text engine. -/
private def TickText.width (t : TickText) (st : Style) (s : Scale) : Float :=
  s.major.foldl (fun w v => max w (st.text.width (t.label v) st.tickSize)) 0

/-- A narrow range away from zero can have many leading digits in common. -/
private def closeRange (s : Scale) : Bool :=
  let a := s.major[0]?.getD 0
  let span := s.major.back?.getD a - a
  span > 0 && a.abs ≥ 10 * span

/-- Subtract a common origin only if the labels get shorter and the caption fits.
The data step determines the decimal places of the differences. -/
private def compactTicks (st : Style) (s : Scale) (axis : String) (room : Float) : TickText :=
  let full : TickText := { label := formatTick s }
  let origin := s.major[0]?.getD 0
  if !closeRange s then full else
  let sign := if origin > 0 then "+" else ""
  let caption := axis ++ " offset " ++ sign ++ full.label origin
  let short : TickText := { label := formatDifference s, caption }
  if st.text.width caption st.tickSize ≤ room && short.width st s < full.width st s then short
  else full

/-- True if the full labels overlap at the positions of adjacent ticks. -/
private def crowded (st : Style) (s : Scale) (width : Float) : Bool := Id.run do
  let mut edge : Option Float := none
  for v in s.major do
    if let some x := s.map 0 width v then
      let half := st.text.width (formatTick s v) st.tickSize / 2
      if edge.any (· > x - half) then return true
      edge := some (x + half + st.tickLabelGap + 1)
  return false

/-- Use stronger stock ink on axes that carry many digits. Keep custom palettes intact. -/
private def tickInk (st : Style) (s : Scale) : Rgba :=
  if (st.sameColours .light || st.sameColours .dark) &&
      ((s.kind == .linear && s.needsPowers && closeRange s) ||
        (s.kind == .log && s.major.any (fun x => pow10 (stepExponent x) != x))) then
    st.inkSecondary
  else st.inkMuted

/-- Choose the tick text before reserving the gutters for all panels. -/
private def Figure.framesWith (fig : Figure) (oneX oneY : Bool) :
    Array (PanelLayout × TickText × TickText) := Id.run do
  let st := fig.style
  let n := fig.panels.size
  if n == 0 then return #[]
  let cols := max 1 (min fig.columns n)
  let rows := (n + cols - 1) / cols
  let tx := st.text
  let top := fig.gridTop
  -- the panels that have one axis with the panel `i`: all of them, or itself alone
  let onX : Nat → Array Panel := fun i => if oneX then fig.panels else fig.panels.extract i (i + 1)
  let onY : Nat → Array Panel := fun i => if oneY then fig.panels else fig.panels.extract i (i + 1)
  let xDomain := fun (i : Nat) =>
    let ps := onX i
    let data := (ps.map (·.extents.1)).foldl unionExt none
    match ps.findSome? fun p => p.x.domain.map (p.x.startAbove · data) with
    | some d => (d, true)
    | none =>
      let e := data.getD (0, 1)
      -- the interval of graphs of functions alone is shown as given, not widened to ticks
      let series := ps.flatMap fun (p : Panel) => p.series
      let onlyFunctions := !series.isEmpty && series.all fun s => match s with
        | .function .. => true | _ => false
      let zero := ps.any fun (p : Panel) => p.x.includeZero
      (if zero then (min e.1 0, max e.2 0) else e, onlyFunctions)
  let yExts := fig.panels.mapIdx fun i p => p.yExtent (xDomain i).1
  let sharedY := yExts.foldl unionExt none
  let cellW := (fig.width - 2 * st.margin - (cols - 1).toFloat * st.panelGap) / cols.toFloat
  let cellH := (fig.height - top - st.margin - (rows - 1).toFloat * st.panelGap) / rows.toFloat
  let mut scales : Array (Scale × Scale × Array String × Bool) := #[]
  let mut zeroBased : Array Bool := #[]
  let mut points : Array Bool := #[]
  let mut ys : Array TickText := #[]
  let mut leftG : Float := 0
  let mut overhang : Float := 0
  let anyPanelTitle := fig.panels.any (!·.title.isEmpty)
  let anyXLabel := fig.panels.any (!·.x.label.isEmpty)
  let anyYLabel := fig.panels.any (!·.y.label.isEmpty)
  for h : i in [0:n] do
    let p := fig.panels[i]
    let cats := (onX i).foldl (fun all p => (placeCategories all p.categories).1) #[]
    let (xd, xfixed) := xDomain i
    let sx := if cats.isEmpty then
        Scale.ofDomain p.x.scale xd.1 xd.2 (tickTarget st cellW) xfixed
      else { lo := -0.5, hi := cats.size.toFloat - 0.5, major := #[] }
    let ye := if oneY then sharedY else (yExts[i]?).join
    let hasData := ((yExts[i]?).join).isSome || !p.categories.isEmpty
    let based := (onY i).any fun p => p.series.any fun s => match s with
      | .bars .. | .histogram .. | .area .. => true | _ => false
    let given := (onY i).findSome? fun p => p.y.domain.map (p.y.startAbove · ye)
    let (yd, yfixed) := match given with
      | some d => (d, true)
      | none =>
        let e := ye.getD (0, 1)
        let needsZero := based || (onY i).any fun (p : Panel) => p.y.includeZero
        (if needsZero && p.y.scale == ScaleKind.linear then (min e.1 0, max e.2 0) else e, false)
    zeroBased := zeroBased.push (given.isNone && p.y.scale == ScaleKind.linear && based)
    points := points.push ((onX i).any fun p => p.series.any fun s => match s with
      | .function .. | .bars .. | .histogram .. => false | _ => true)
    let sy := Scale.ofDomain p.y.scale yd.1 yd.2 (tickTarget st cellH) yfixed
    let full : TickText := { label := formatTick sy }
    let yt := if full.width st sy > cellW / 4 && cellH > 9 * st.tickSize then
        compactTicks st sy "y" (cellW - st.tickSize)
      else full
    ys := ys.push yt
    leftG := max leftG (yt.width st sy)
    if !oneX || i + cols ≥ n then
      for v in sx.major do
        overhang := max overhang (tx.width (formatTick sx v) st.tickSize / 2 + 2 - st.margin)
    scales := scales.push (sx, sy, cats, hasData)
  let left := max overhang (leftG + st.tickLength + st.tickLabelGap +
    (if anyYLabel then lineHeight st st.labelSize + st.labelGap else 0))
  let right := max overhang (st.tickSize * 1.4)
  let room := cellW - left - right - 1
  let xs := scales.mapIdx fun i (sx, _, _, _) =>
    let pad := if points.getD i false then 2 * st.plotPadding else 0
    if cellH > 9 * st.tickSize && crowded st sx (room - pad) then
      compactTicks st sx "x" (cellW - st.tickSize)
    else { label := formatTick sx }
  let line := lineHeight st st.tickSize
  let yExtra := if ys.any (!·.caption.isEmpty) then line else 0
  let extra := yExtra + (if xs.any (!·.caption.isEmpty) then line else 0)
  let bottom := extra + st.tickLength + st.tickLabelGap + lineHeight st st.tickSize +
    (if anyXLabel then lineHeight st st.labelSize + st.labelGap * 0.5 else 0)
  let titleH := if anyPanelTitle then lineHeight st st.panelTitleSize + st.titleGap * 0.6
    else 0
  -- rows whose horizontal tick labels are hidden (a shared axis) keep no room for them: the
  -- plot areas share the height that is left, so every row's area is as tall as the others
  let showXOf := fun (i : Nat) => !oneX || i / cols == rows - 1 || i + cols ≥ n
  let rowBottom := fun (r : Nat) =>
    if (List.range cols).any (fun c => r * cols + c < n && showXOf (r * cols + c)) then bottom
    else yExtra
  let bottoms := (List.range rows).foldl (fun acc r => acc + rowBottom r) 0
  let plotH := (cellH * rows.toFloat - bottoms) / rows.toFloat - titleH
  let mut out := #[]
  -- the size of the first plot area: the room at its ends is the same part of a shared axis
  let mut first : Option (Float × Float) := none
  for i in [0:n] do
    let (sx, sy, cats, hasData) := (scales[i]?).getD default
    let r := i / cols
    let c := i % cols
    let showX := showXOf i
    let showY := !oneY || c == 0
    let x0 := st.margin + c.toFloat * (cellW + st.panelGap)
    let above := (List.range r).foldl (fun acc k => acc + titleH + plotH + rowBottom k) 0
    let y0 := top + above + r.toFloat * st.panelGap
    let area : Box := ⟨(x0 + left).round, (y0 + titleH).round, (x0 + cellW - right).round,
      (y0 + titleH + plotH).round⟩
    -- room between the extreme data and the frame
    let pad := st.plotPadding
    let (width, height) := first.getD (area.width, area.height)
    first := some (width, height)
    let sy := sy.padded (if zeroBased.getD i false then 0 else pad) pad
      (if oneY then height else area.height)
    let sx := if cats.isEmpty && points.getD i false then
        sx.padded pad pad (if oneX then width else area.width)
      else sx
    let p := fig.panels[i]!
    let area := if p.equalAspect && cats.isEmpty && sx.kind == .linear && sy.kind == .linear then
        equalAspectArea area (sx.hi - sx.lo) (sy.hi - sy.lo)
      else area
    let pl : PanelLayout :=
      { area, sx, sy, categories := cats, xLabels := showX, yLabels := showY, hasData }
    let right := x0 + cellW
    out := out.push (pl, { xs[i]! with right }, { ys[i]! with right })
  return out

/-- The first panel that no longer lines up with the panel above it (horizontal axis) or
to its left (vertical axis). Compare within a column or row, since these panels read the
same printed labels. -/
private def Figure.misaligned? (fig : Figure) (horizontal : Bool)
    (frames : Array (PanelLayout × TickText × TickText)) : Option (Nat × String) := Id.run do
  let cols := max 1 fig.columns
  for h : i in [0:frames.size] do
    if (if horizontal then decide (i ≥ cols) else i % cols != 0) then
      let a := frames[i].1.area
      let b := frames[i - (if horizontal then cols else 1)]!.1.area
      let aligned := if horizontal then a.x0 == b.x0 && a.x1 == b.x1
        else a.y0 == b.y0 && a.y1 == b.y1
      if !aligned then return some (i, "different tick positions after fitting equal units")
  return none

/-- Fit the panels before deciding which labels may be omitted. Giving an axis back its own
domain and labels can change the space for the other axis, so check again after each refusal.
Each pass that needs another layout disables one of at most two shared axes. -/
private def Figure.fitFrames (fig : Figure) :
    Array (PanelLayout × TickText × TickText) × Option (Nat × String) ×
      Option (Nat × String) := Id.run do
  let mut x := if fig.shareX then fig.domainFault? true else none
  let mut y := if fig.shareY then fig.domainFault? false else none
  let mut frames := fig.framesWith (fig.shareX && x.isNone) (fig.shareY && y.isNone)
  if fig.panels.any (·.equalAspect) then
    for _ in [:2] do
      let dx := if fig.shareX && x.isNone then fig.misaligned? true frames else none
      let dy := if fig.shareY && y.isNone then fig.misaligned? false frames else none
      if dx.isNone && dy.isNone then break
      x := x <|> dx
      y := y <|> dy
      frames := fig.framesWith (fig.shareX && x.isNone) (fig.shareY && y.isNone)
  return (frames, x, y)

/-- The first panel incompatible with a shared axis, and why. Even with a common domain,
fitting equal units can put the same value at different positions along the axis. -/
def Figure.sharingFault? (fig : Figure) (horizontal : Bool) : Option (Nat × String) :=
  if !fig.panels.any (·.equalAspect) then fig.domainFault? horizontal
  else if horizontal then ({ fig with shareX := true } : Figure).fitFrames.2.1
  else ({ fig with shareY := true } : Figure).fitFrames.2.2

/-- True if the panels have one horizontal axis: the figure asks for it (`Figure.shareX`), and the
panels can share it (`Figure.sharingFault?`). -/
def Figure.sharesX (fig : Figure) : Bool := fig.shareX && (fig.sharingFault? true).isNone

/-- True if the panels have one vertical axis: the figure asks for it (`Figure.shareY`), and the
panels can share it (`Figure.sharingFault?`). -/
def Figure.sharesY (fig : Figure) : Bool := fig.shareY && (fig.sharingFault? false).isNone

/-- The figure's panels laid out, including space for the tick labels and offsets. -/
def Figure.layout (fig : Figure) : Array PanelLayout := fig.fitFrames.1.map (·.1)

/-! ### Drawing -/

/-- The pixel of a data point on a laid-out panel (`none` when it has no position). Coordinates far
outside the area are clamped, so that output numbers stay finite and small. -/
def PanelLayout.toPx (l : PanelLayout) (p : Point) : Option Point := do
  let x ← l.sx.map l.area.x0 l.area.x1 p.x
  let y ← l.sy.map l.area.y1 l.area.y0 p.y
  let cl := fun (v lo hi : Float) => max (lo - 1e5) (min (hi + 1e5) v)
  some ⟨cl x l.area.x0 l.area.x1, cl y l.area.y0 l.area.y1⟩

/-- A one-pixel line's coordinate on the pixel center nearest `v`. -/
def crisp (v : Float) : Float := v.floor + 0.5

/-- The runs of present values in a list, each of at least two values, broken at every `none`
and in the order of the list. The accumulator `cur` holds the current run, last value first. -/
def runs {α : Type} : List (Option α) → List α → List (List α)
  | [], cur => if 1 < cur.length then [cur.reverse] else []
  | none :: xs, cur => (if 1 < cur.length then [cur.reverse] else []) ++ runs xs []
  | some a :: xs, cur => runs xs (a :: cur)

/-- The present values that stand alone between two gaps (`none`, or an end of the list), in the
order of the list: those that `runs` leaves out. `cur` holds the current run, last value first. -/
def singles {α : Type} : List (Option α) → List α → List α
  | [], cur => if cur.length = 1 then cur else []
  | none :: xs, cur => (if cur.length = 1 then cur else []) ++ singles xs []
  | some a :: xs, cur => singles xs (a :: cur)

/-- Polylines through the points that `pos` gives a position, broken where one has none. A point
alone between two gaps has no polyline (`singles`). -/
def polylinesWith (pos : Point → Option Point) (ps : Array Point) : Array (Array Point) :=
  ((runs (ps.toList.map pos) []).map List.toArray).toArray

/-- The position of a data point on a laid-out panel: `none` when it is not finite or has no
position. -/
def PanelLayout.pos (l : PanelLayout) (p : Point) : Option Point :=
  if p.isFinite then l.toPx p else none

/-- The places of the upper and the lower value of each triple `(x, lo, hi)` of a band
(`Series.band`) on a laid-out panel: `none` for a triple without a place. -/
def PanelLayout.bandPlaces (l : PanelLayout) (xs lo hi : Array Float) :
    List (Option (Point × Point)) :=
  (xs.zip (lo.zip hi)).toList.map fun (x, b, t) =>
    match l.pos ⟨x, t⟩, l.pos ⟨x, b⟩ with
    | some top, some bot => some (top, bot)
    | _, _ => none

/-- The regions of a band (`Series.band`) on a laid-out panel, as closed outlines. The values are
taken in triples `(x, lo, hi)`, as far as the shortest of the three arrays goes. A triple has a
place when both `(x, hi)` and `(x, lo)` have a position (`PanelLayout.pos`): so `x`, `lo` and `hi`
are finite. The band is split at every triple without a place. Each run of two or more
consecutive triples with a place gives one outline. The outline goes along the upper curve in the
order of the arrays, then back along the lower curve in the reverse order. For `x` ascending, that
is from left to right and back. A triple alone between two gaps gives no region: it is drawn as a
line from its upper to its lower value. -/
def PanelLayout.bandRegions (l : PanelLayout) (xs lo hi : Array Float) : Array (Array Point) :=
  ((runs (l.bandPlaces xs lo hi) []).map fun run =>
    (run.map (·.1) ++ (run.map (·.2)).reverse).toArray).toArray

/-- Polylines through the points that have positions, broken where one has none. -/
def PanelLayout.polylines (l : PanelLayout) (ps : Array Point) : Array (Array Point) :=
  polylinesWith l.pos ps

/-- The points of a line that stand alone between two gaps, as dots in the color of the line, twice
as wide as the line. -/
def PanelLayout.loneDots (l : PanelLayout) (st : Style) (c : Rgba) (ps : Array Point) :
    Array Shape :=
  (singles (ps.toList.map l.pos) []).toArray.map fun q =>
    .path (circle q st.lineWidth) (some (.solid c)) none

/-- A marker: a disc of the series' color with a ring of the page color. -/
def marker (st : Style) (q : Point) (c : Rgba) (r : Float) : Shape :=
  .path (circle q r) (some (.solid c)) (some { ink := st.background, width := st.markerRing })

/-- A rectangle from `(x0, y0)` to `(x1, y1)` (`y0` above `y1`) with the two corners away from the
baseline rounded by `rad`. These are the top ones when `up`, else the bottom ones. -/
def barPath (x0 y0 x1 y1 rad : Float) (up : Bool) : Outline :=
  let r := max 0 (min rad (min ((x1 - x0) / 2) ((y1 - y0).abs / 2)))
  let k := Outline.kappa * r
  if r ≤ 0 then Outline.rect x0 y0 (x1 - x0) (y1 - y0)
  else if up then
    ((((((Outline.empty.moveTo ⟨x0, y1⟩).lineTo ⟨x0, y0 + r⟩).cubicTo ⟨x0, y0 + r - k⟩
      ⟨x0 + r - k, y0⟩ ⟨x0 + r, y0⟩).lineTo ⟨x1 - r, y0⟩).cubicTo ⟨x1 - r + k, y0⟩
      ⟨x1, y0 + r - k⟩ ⟨x1, y0 + r⟩).lineTo ⟨x1, y1⟩).close
  else
    ((((((Outline.empty.moveTo ⟨x0, y0⟩).lineTo ⟨x0, y1 - r⟩).cubicTo ⟨x0, y1 - r + k⟩
      ⟨x0 + r - k, y1⟩ ⟨x0 + r, y1⟩).lineTo ⟨x1 - r, y1⟩).cubicTo ⟨x1 - r + k, y1⟩
      ⟨x1, y1 - r + k⟩ ⟨x1, y1 - r⟩).lineTo ⟨x1, y0⟩).close

/-- The points of a step line through `ps`. -/
def stepPoints (ps : Array Point) (at_ : StepAt) : Array Point := Id.run do
  let mut out : Array Point := #[]
  for p in ps do
    match out.back?, at_ with
    | some q, .post => out := (out.push ⟨p.x, q.y⟩).push p
    | some q, .pre => out := (out.push ⟨q.x, p.y⟩).push p
    | some q, .mid =>
      let m := (q.x + p.x) / 2
      out := ((out.push ⟨m, q.y⟩).push ⟨m, p.y⟩).push p
    | none, _ => out := out.push p
  return out

/-- The data line of a series. -/
def dataLine (st : Style) (c : Rgba) (dash : Array Float) : Line :=
  { ink := c, width := st.lineWidth, cap := "round", join := "round", dash }

/-- The shapes of bars on a laid-out panel. `index` is the first group's color slot. `columns` says
how many bars the series before this one put side by side at a category, and how many all of the
panel do (`Series.columns`); by default the bars are the only ones. -/
def drawBars (st : Style) (l : PanelLayout) (cats : Array String)
    (groups : Array (String × Array Float)) (stacked : Bool) (colors : Array Rgba)
    (index : Nat) (columns : Option (Nat × Nat) := none) : Array Shape := Id.run do
  let a := l.area
  let (all, slots) := placeCategories l.categories cats
  let (before, total) := columns.getD (0, if stacked then 1 else max groups.size 1)
  let band := a.width / (max all.size 1).toFloat
  let inner := band * (1 - st.groupGap)
  let barW := inner / (max total 1).toFloat
  let mut out := #[]
  for (slot, i) in slots.zipIdx do
    let cx := a.x0 + band * (slot.toFloat + 0.5)
    let mut posAcc : Float := 0
    let mut negAcc : Float := 0
    for h : j in [0:groups.size] do
      let v := (groups[j].2[i]?).getD 0
      if !Float.isFinite v || v == 0 then continue
      let c := (colors[j]?).getD (st.seriesColor (index + j)).1
      let (b0, b1) := if stacked then
          if v ≥ 0 then (posAcc, posAcc + v) else (negAcc + v, negAcc)
        else (0, v)
      if stacked then
        if v ≥ 0 then posAcc := posAcc + v else negAcc := negAcc + v
      let some p0 := l.toPx ⟨0, b0⟩ | continue
      let some p1 := l.toPx ⟨0, b1⟩ | continue
      let x0 := cx - inner / 2 + (before + if stacked then 0 else j).toFloat * barW
      let gap := st.fillGap / 2
      let (ytop, ybot) := (min p0.y p1.y, max p0.y p1.y)
      let (ytop, ybot) := if stacked && b0 != 0 then
          (if v ≥ 0 then (ytop, ybot - gap) else (ytop + gap, ybot)) else (ytop, ybot)
      out := out.push (.path (barPath (x0 + gap) ytop (x0 + barW - gap) ybot st.barRadius (v ≥ 0))
        (some (.solid c)) none)
  return out

/-- True if the series is a histogram. -/
def Series.isHistogram : Series → Bool
  | .histogram .. => true
  | _ => false

/-- The shapes of one series on a laid-out panel. `index` is its color slot, and `columns` the place
of its bars among those of the panel (`drawBars`). With `layered`, the bars of a histogram are
outlines with a translucent region, for a panel with several histograms. -/
def drawSeries (st : Style) (l : PanelLayout) (s : Series) (index : Nat)
    (columns : Option (Nat × Nat) := none) (layered : Bool := false) : Array Shape := Id.run do
  let (c0, dashed0) := st.seriesColor index
  let dashOf := fun (d : Array Float) => if !d.isEmpty then d else if dashed0 then #[6, 4] else #[]
  let a := l.area
  let toPx := l.pos
  match s with
  | .line _ ps c markers dash =>
    let c := c.getD c0
    let mut out := (l.polylines ps).map fun pl =>
      Shape.path (Outline.polyline pl) none (some (dataLine st c (dashOf dash)))
    if markers then
      for p in ps do
        if let some q := toPx p then out := out.push (marker st q c st.markerRadius)
    else out := out ++ l.loneDots st c ps
    return out
  | .scatter _ ps c r =>
    let c := c.getD c0
    return ps.filterMap fun p =>
      (toPx p).map fun q => marker st q c (r.getD (st.markerRadius + 0.5))
  | .step _ ps c at_ =>
    let c := c.getD c0
    let steps := stepPoints ps at_
    return (l.polylines steps).map (fun pl =>
      Shape.path (Outline.polyline pl) none (some (dataLine st c (dashOf #[])))) ++
        l.loneDots st c steps
  | .area _ ps base c =>
    let c := c.getD c0
    let mut out := #[]
    -- a base that is not finite has no position: the line is drawn without the area
    let b0 := ps.findSome? fun p => if p.x.isFinite then l.pos ⟨p.x, base⟩ else none
    for pl in l.polylines ps do
      if let some b0 := b0 then
        let first := (pl[0]?).getD ⟨0, 0⟩
        let last := pl.back?.getD first
        let region := ((pl.foldl (fun (p : Outline) q => p.lineTo q)
          (Outline.empty.moveTo ⟨first.x, b0.y⟩)).lineTo ⟨last.x, b0.y⟩).close
        out := out.push (.path region (some (.solid c)) none st.areaOpacity)
      out := out.push (.path (Outline.polyline pl) none (some (dataLine st c #[])))
    return out ++ l.loneDots st c ps
  | .band _ xs lo hi mid c =>
    let c := c.getD c0
    let mut out := #[]
    for region in l.bandRegions xs lo hi do
      out := out.push (.path (Outline.polyline region).close (some (.solid c)) none
        (st.areaOpacity * 1.3))
    for (top, bot) in singles (l.bandPlaces xs lo hi) [] do
      out := out.push (.path (Outline.polyline #[top, bot]) none
        (some { ink := c, width := 2 * st.lineWidth }) (st.areaOpacity * 1.3))
    if let some m := mid then
      let ps : Array Point := (xs.zip m).map fun (x, y) => ⟨x, y⟩
      for pl in l.polylines ps do
        out := out.push (.path (Outline.polyline pl) none (some (dataLine st c #[])))
      out := out ++ l.loneDots st c ps
    return out
  | .bars cats groups stacked colors =>
    return drawBars st l cats groups stacked colors index columns
  | .histogram _ vs bins density c =>
    let c := c.getD c0
    let total := (vs.filter Float.isFinite).size.toFloat
    return (histogramBins vs bins).flatMap fun (x0, x1, k) =>
      let hgt := if density then k.toFloat / (total * (x1 - x0)) else k.toFloat
      match l.toPx ⟨x0, 0⟩, l.toPx ⟨x1, hgt⟩ with
      | some p0, some p1 =>
        let bar := barPath (p0.x + st.fillGap / 2) p1.y (p1.x - st.fillGap / 2) p0.y
          (st.barRadius / 2) true
        if k == 0 then #[]
        else if layered then
          #[.path bar (some (.solid c)) none (st.areaOpacity * 1.3),
            .path bar none (some (dataLine st c #[]))]
        else #[.path bar (some (.solid c)) none]
      | _, _ => #[]
  | .function _ f x0 x1 c dash =>
    let c := c.getD c0
    let (lo, hi) := (max x0 (min l.sx.lo l.sx.hi), min x1 (max l.sx.lo l.sx.hi))
    let sx := if l.sx.hi == l.sx.lo then 1 else a.width / (l.sx.hi - l.sx.lo).abs
    let pls := match l.sy.kind with
      | .linear =>
        let span := (l.sy.hi - l.sy.lo).abs
        sampleFunction f lo hi sx (if span == 0 then 1 else a.height / span) a.height
          l.sy.lo l.sy.hi
      | .log =>
        let span := (l.sy.hi.log10 - l.sy.lo.log10).abs
        (sampleFunction (fun x => (f x).log10) lo hi sx
          (if span == 0 then 1 else a.height / span) a.height l.sy.lo.log10 l.sy.hi.log10).map
          (fun (pl : Array Point) =>
            pl.map fun (p : Point) => (⟨p.x, (10 : Float) ^ p.y⟩ : Point))
    return pls.foldl (fun acc pl => acc ++ (l.polylines pl).map fun q =>
      Shape.path (Outline.polyline q) none (some (dataLine st c (dashOf dash)))) #[]
  | .errorBars _ ps err c =>
    let c := c.getD c0
    let mut out := #[]
    for (p, (dl, dh)) in ps.zip err do
      match toPx ⟨p.x, p.y - dl⟩, toPx ⟨p.x, p.y + dh⟩, toPx p with
      | some q0, some q1, some q =>
        let cap := st.errorCap
        let bar := (((((Outline.empty.moveTo q0).lineTo q1).moveTo ⟨q0.x - cap, q0.y⟩).lineTo
          ⟨q0.x + cap, q0.y⟩).moveTo ⟨q1.x - cap, q1.y⟩).lineTo ⟨q1.x + cap, q1.y⟩
        out := out.push (.path bar none (some { ink := c, width := 1.25, cap := "round" }))
        out := out.push (marker st q c st.markerRadius)
      | _, _, _ => pure ()
    return out

/-- A hairline. -/
def hairline (c : Rgba) : Line := { ink := c, width := 1 }

/-- The shapes of a panel's frame: the grid (drawn under the data) and the axes, ticks, labels
and title (drawn over it). -/
private def drawLabeledFrame (st : Style) (l : PanelLayout) (p : Panel)
    (xt yt : TickText) : Array Shape × Array Shape := Id.run do
  let a := l.area
  let tx := st.text
  let mut grid : Array Shape := #[]
  let mut front : Array Shape := #[]
  let xPos := fun (v : Float) => l.sx.map a.x0 a.x1 v
  let yPos := fun (v : Float) => l.sy.map a.y1 a.y0 v
  let hline := fun (y : Float) (c : Rgba) =>
    Shape.path (Outline.polyline #[⟨a.x0, crisp y⟩, ⟨a.x1, crisp y⟩]) none (some (hairline c))
  let vline := fun (x : Float) (c : Rgba) =>
    Shape.path (Outline.polyline #[⟨crisp x, a.y0⟩, ⟨crisp x, a.y1⟩]) none (some (hairline c))
  if st.minorGrid then
    for v in l.sy.minor do
      if let some y := yPos v then grid := grid.push (hline y st.gridMinor)
    if l.categories.isEmpty then
      for v in l.sx.minor do
        if let some x := xPos v then grid := grid.push (vline x st.gridMinor)
  if st.majorGrid then
    for v in l.sy.major do
      if let some y := yPos v then grid := grid.push (hline y st.grid)
    if l.categories.isEmpty then
      for v in l.sx.major do
        if let some x := xPos v then grid := grid.push (vline x st.grid)
  let bottom := crisp a.y1
  let left := crisp a.x0
  front := front.push (.path (Outline.polyline #[⟨left - 0.5, bottom⟩, ⟨a.x1, bottom⟩]) none
    (some (hairline st.axis)))
  if l.categories.isEmpty then
    front := front.push (.path (Outline.polyline #[⟨left, a.y0⟩, ⟨left, bottom⟩]) none
      (some (hairline st.axis)))
  let mut ticks := Outline.empty
  let xInk := tickInk st l.sx
  let yInk := tickInk st l.sy
  let labelY := a.y1 + st.tickLength + st.tickLabelGap + st.tickSize * tx.ascent
  if l.categories.isEmpty then
    -- Keep the two outer labels when possible, and fit inner labels in the space between.
    let lastLeft := (l.sx.major.back?.bind fun v => (xPos v).map fun x =>
      crisp x - tx.width (xt.label v) st.tickSize / 2).getD a.x1
    let mut nextX : Option Float := none
    for v in l.sx.major do
      if let some x := xPos v then
        ticks := (ticks.moveTo ⟨crisp x, bottom⟩).lineTo ⟨crisp x, bottom + st.tickLength⟩
        if l.xLabels then
          let label := xt.label v
          let half := tx.width label st.tickSize / 2
          let edge := crisp x + half + st.tickLabelGap
          if nextX.isNone || (crisp x - half ≥ nextX.getD 0 &&
              (some v == l.sx.major.back? || edge ≤ lastLeft)) then
            front := front.push (.text label ⟨crisp x, labelY⟩ st.tickSize xInk .middle)
            nextX := some edge
    if st.minorTicks then
      for v in l.sx.minor do
        if let some x := xPos v then
          ticks :=
            (ticks.moveTo ⟨crisp x, bottom⟩).lineTo ⟨crisp x, bottom + st.minorTickLength⟩
  else if l.xLabels then
    let band := a.width / (max l.categories.size 1).toFloat
    for h : i in [0:l.categories.size] do
      front := front.push (.text l.categories[i] ⟨a.x0 + band * (i.toFloat + 0.5), labelY⟩
        st.tickSize st.inkMuted .middle)
  let tickX := left - st.tickLength - st.tickLabelGap
  let mut nextY := a.y1 + 1
  for v in l.sy.major do
    if let some y := yPos v then
      if l.categories.isEmpty then
        ticks := (ticks.moveTo ⟨left - st.tickLength, crisp y⟩).lineTo ⟨left, crisp y⟩
      if l.yLabels && crisp y ≤ nextY then
        nextY := crisp y - lineHeight st st.tickSize
        front := front.push (.text (yt.label v) ⟨tickX, crisp y + st.tickSize * 0.36⟩
          st.tickSize yInk .finish)
  if st.minorTicks && l.categories.isEmpty then
    for v in l.sy.minor do
      if let some y := yPos v then
        ticks := (ticks.moveTo ⟨left - st.minorTickLength, crisp y⟩).lineTo ⟨left, crisp y⟩
  if !ticks.cmds.isEmpty then front := front.push (.path ticks none (some (hairline st.axis)))
  let mut base := if l.xLabels then labelY else a.y1
  for (showIt, t, ink) in [(l.xLabels, xt, xInk), (l.yLabels, yt, yInk)] do
    if showIt && !t.caption.isEmpty then
      base := base + lineHeight st st.tickSize
      front := front.push (.text t.caption ⟨t.right, base⟩ st.tickSize ink .finish)
  if l.xLabels && !p.x.label.isEmpty then
    let y := base + st.tickSize * tx.descent + st.labelGap * 0.5 + st.labelSize * tx.ascent
    front := front.push (.text p.x.label ⟨(a.x0 + a.x1) / 2, y⟩ st.labelSize st.inkSecondary
      .middle)
  if l.yLabels && !p.y.label.isEmpty then
    let widest := yt.width st l.sy
    let x := tickX - widest - st.labelGap - st.labelSize * tx.descent
    front := front.push (.text p.y.label ⟨x, (a.y0 + a.y1) / 2⟩ st.labelSize st.inkSecondary
      .middle 1 (-1.5707963267948966))
  if !p.title.isEmpty then
    front := front.push (.text p.title ⟨a.x0, a.y0 - st.titleGap * 0.6⟩ st.panelTitleSize
      st.inkPrimary .start 1.15)
  if !l.hasData then
    front := front.push (.text "No data" ⟨(a.x0 + a.x1) / 2, (a.y0 + a.y1) / 2⟩ st.noteSize
      st.inkMuted .middle)
  return (grid, front)

/-- Draw a single frame with full values. The figure renderer also has the cell dimensions
and can reserve a separate line for a shared offset. -/
def drawFrame (st : Style) (l : PanelLayout) (p : Panel) : Array Shape × Array Shape :=
  drawLabeledFrame st l p { label := formatTick l.sx } { label := formatTick l.sy }

/-- The shaded bands of a panel (`Annotation.hband`, `vband`), drawn under its series. -/
def drawBands (st : Style) (l : PanelLayout) (p : Panel) : Array Shape := Id.run do
  let a := l.area
  let mut out := #[]
  let fill := fun (c : Option Rgba) =>
    let c := c.getD st.inkMuted
    Fill.solid { c with a := (max 0 (min 1 st.areaOpacity) * c.a.toFloat).round.toUInt8 }
  for n in p.notes do
    match n with
    | .hband lo hi label c =>
      if let (some y0, some y1) := (l.sy.map a.y1 a.y0 lo, l.sy.map a.y1 a.y0 hi) then
        let (t, b) := (max a.y0 (min y0 y1), min a.y1 (max y0 y1))
        if b > t then
          out := out.push (.path (rect a.x0 t a.width (b - t)) (some (fill c)) none)
          if !label.isEmpty then
            out := out.push (.text label ⟨a.x0 + 5, t + st.noteSize + 2⟩ st.noteSize
              st.inkSecondary .start)
    | .vband lo hi label c =>
      if let (some x0, some x1) := (l.sx.map a.x0 a.x1 lo, l.sx.map a.x0 a.x1 hi) then
        let (lft, rgt) := (max a.x0 (min x0 x1), min a.x1 (max x0 x1))
        if rgt > lft then
          out := out.push (.path (rect lft a.y0 (rgt - lft) a.height) (some (fill c)) none)
          if !label.isEmpty then
            out := out.push (.text label ⟨lft + 5, a.y0 + st.noteSize + 2⟩ st.noteSize
              st.inkSecondary .start)
    | _ => pure ()
  return out

/-- The annotations of a panel other than bands (`drawBands`), drawn over the series. -/
def drawNotes (st : Style) (l : PanelLayout) (p : Panel) : Array Shape := Id.run do
  let a := l.area
  let mut out := #[]
  let ref : Line := { ink := st.inkMuted, width := 1, dash := #[4, 3] }
  for n in p.notes do
    match n with
    | .text at_ s anchor =>
      if let some q := l.toPx at_ then
        out := out.push (.text s q st.noteSize st.inkSecondary anchor)
    | .hline y label =>
      if let some y := l.sy.map a.y1 a.y0 y then
        out := out.push (.path (Outline.polyline #[⟨a.x0, crisp y⟩, ⟨a.x1, crisp y⟩]) none
          (some ref))
        if !label.isEmpty then
          out := out.push (.text label ⟨a.x1 - 4, crisp y - 5⟩ st.noteSize st.inkSecondary
            .finish)
    | .vline x label =>
      if let some x := l.sx.map a.x0 a.x1 x then
        out := out.push (.path (Outline.polyline #[⟨crisp x, a.y0⟩, ⟨crisp x, a.y1⟩]) none
          (some ref))
        if !label.isEmpty then
          out := out.push (.text label ⟨crisp x + 5, a.y0 + st.noteSize⟩ st.noteSize
            st.inkSecondary .start)
    | .point at_ label =>
      if let some q := l.toPx at_ then
        out := out.push (.path (circle q (st.markerRadius + 2)) none
          (some { ink := st.inkPrimary, width := 1.25 }))
        out := out.push (.text label ⟨q.x + 9, q.y - 8⟩ st.noteSize st.inkPrimary .start)
    | .hband .. | .vband .. => pure ()
  return out

/-- The legend's swatch for an entry at `x` on the line through `mid`. -/
def swatchShapes (st : Style) (x mid : Float) (e : LegendEntry) : Array Shape :=
  let (_, c, dashed, kind) := e
  let sw := st.swatch
  let ln : Line :=
    { ink := c, width := st.lineWidth, cap := "round", dash := if dashed then #[6, 4] else #[] }
  let lineShape := Shape.path (Outline.polyline #[⟨x, mid⟩, ⟨x + sw, mid⟩]) none (some ln)
  match kind with
  | "fill" => #[.path (barPath x (mid - 5) (x + sw) (mid + 5) 2 true) (some (.solid c)) none]
  | "marker" => #[marker st ⟨x + sw / 2, mid⟩ c st.markerRadius]
  | "line-marker" => #[lineShape, marker st ⟨x + sw / 2, mid⟩ c st.markerRadius]
  | _ => #[lineShape]

/-- The figure as a drawing on the canvas (see the module docstring). -/
def Figure.draw (fig : Figure) : Shape := Id.run do
  let st := fig.style
  let tx := st.text
  let mut out : Array Shape :=
    #[.path (rect 0 0 fig.width fig.height) (some (.solid st.background)) none]
  let mut top := st.margin
  if !fig.title.isEmpty then
    out := out.push (.text fig.title ⟨st.margin, top + st.titleSize * tx.ascent⟩ st.titleSize
      st.inkPrimary .start st.titleWeight)
    top := top + lineHeight st st.titleSize + st.titleGap
  if fig.showsLegend then
    for row in legendRows st fig.legendEntries (fig.width - 2 * st.margin) do
      let base := top + st.legendSize * tx.ascent
      let mid := base - st.legendSize * 0.33
      for (x, e) in row do
        let x := st.margin + x
        out := out ++ swatchShapes st x mid e
        out := out.push (.text e.1 ⟨x + st.swatch + 6, base⟩ st.legendSize st.inkSecondary
          .start)
      top := top + lineHeight st st.legendSize * 1.25
  for (p, (l, xt, yt)) in fig.panels.zip fig.fitFrames.1 do
    let (grid, front) := drawLabeledFrame st l p xt yt
    out := out ++ grid ++ drawBands st l p
    let pad := st.markerRadius + st.lineWidth + 1
    let clip := rect (l.area.x0 - pad) (l.area.y0 - pad) (l.area.width + 2 * pad)
      (l.area.height + 2 * pad)
    let mut marks := #[]
    let mut idx := 0
    let total := p.series.foldl (fun n s => n + s.columns) 0
    let layered := (p.series.filter (·.isHistogram)).size > 1
    let mut before := 0
    for s in p.series do
      marks := marks ++ drawSeries st l s idx (some (before, total)) layered
      before := before + s.columns
      idx := idx + (match s with | .bars _ g .. => g.size | _ => 1)
    out := out.push (.group marks (clip := some clip))
    out := out ++ front
    out := out ++ drawNotes st l p
  return .group out

/-- The figure as an SVG document, with text as SVG text. Text is shapes when `outlines` holds, or
when the style's text engine is not plain text (`TextMode.forSvg`). -/
def Figure.toSvg (fig : Figure) (outlines : Bool := false) : String :=
  Svg.document fig.width fig.height
    (fig.draw.render (.forSvg fig.style.text fig.style.fontFamily outlines))

/-- The figure as an RGB image of `scale` pixels to a pixel of the canvas, text drawn by the style's
text engine. It has no pixels when they would be more than `Canvas.maxImagePixels`. -/
def Figure.toImage (fig : Figure) (scale : Nat := pngScale) : Image :=
  imageOfNodes (fun _ => fig.draw.magnify scale fig.style.text) fig.width fig.height scale
    fig.style.background

/-- The figure as PNG bytes (deterministic), of `scale` pixels to a pixel of the canvas. It is
`none` for an image of no pixels (`Figure.toImage`). -/
def Figure.toPng (fig : Figure) (scale : Nat := pngScale) (md : Png.Metadata := {}) :
    Option ByteArray :=
  match (fig.toImage scale).writePng md with
  | .ok b => some b
  | .error _ => none

end PILean.Plot
