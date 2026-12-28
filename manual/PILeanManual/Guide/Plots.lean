/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Plots" =>
%%%
tag := "plots"
%%%

```lean -show
namespace PILeanManual.Plots
```

A plot is a {name}`PILean.Plot.Figure`. It has a size (640 × 400 pixels by default), a title, a
{name}`PILean.Style`, and {name}`PILean.Plot.Panel`s in a grid of `columns`. A panel has these
parts:

* a title
* two {name}`PILean.Plot.Axis` values
* a list of {name}`PILean.Plot.Series`, drawn in order
* {name}`PILean.Plot.Annotation`s, drawn over the series.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Plot
```

The second import is for `@[figure]`, which records a figure
({ref "trust-build"}[Builds, Fingerprints and Checks]). You do not need it for a picture alone.

{name}`PILean.Plot.Figure.draw` makes the layout of the figure as a drawing on the canvas.
{name}`PILean.Plot.Figure.toSvg` and {name}`PILean.Plot.Figure.toPng` write the same drawing.
A PNG image has two pixels for each pixel of the figure. Thus it is sharp on a dense display. Write
`fig.toPng (scale := 1)` to change this number.

The layout has the title first, then the legend, then the grid of panels. The legend is drawn
when more than one series has a label. It is one row of swatches and labels, and it wraps when
it is long.

PILean measures the text to get the space for the tick labels and the axis labels. The edges of plot
areas are on whole pixels, and lines of one pixel are on the centers of pixels. A panel with a
series of points has a space of {name}`PILean.Style.plotPadding` between the ends of its domains and
the frame. Thus its points and markers do not touch the frame. The graph of a function goes from
edge to edge if a panel has no series of points, and a branch that leaves the vertical domain runs
into the frame. Data outside a given domain is cut at the frame.

Each figure on this page is the declaration above it. The figure was drawn when the manual was
built, in the style of the theme of the page.

# Kinds of Series
%%%
tag := "plot-kinds"
%%%

## Lines
%%%
tag := "plot-line"
%%%

{name}`PILean.Plot.Series.line` connects points in order. It can also have `markers` and a
`dash` pattern. Each series uses the next color of the palette, unless the series names a color.

```lean
/-- The points `(n, f n)` for the numbers `n` from `lo` to `hi`. -/
def valuesOf (f : Nat → Float) (lo hi : Nat) : Array Point :=
  (List.range' lo (hi + 1 - lo)).toArray.map fun n =>
    ⟨n.toFloat, f n⟩

/-- The sequence `n² / 10`. -/
def tenthOfSquare (n : Nat) : Float := n.toFloat ^ 2 / 10

/-- The sequence `3n`. -/
def triple (n : Nat) : Float := 3 * n.toFloat

/-- Two sequences as lines. -/
@[figure]
def lines : Figure where
  title := "Lines"
  panels := #[{
    x := { label := "n" }, y := { label := "value" },
    series := #[
      .line "n² / 10" (valuesOf tenthOfSquare 0 20),
      .line "3n" (valuesOf triple 0 20) (dash := #[6, 4])] }]
```

:::figure PILeanManual.Plots.lines (alt := "Two lines over n from 0 to 20. A parabola n squared over 10 rises to 40. A dashed straight line 3n rises to 60.")
:::

## Lines with Markers
%%%
tag := "plot-markers"
%%%

With `markers := true`, each point has a marker with a ring in the color of the page.
Annotations mark single points or reference lines.

```lean
/-- The number of steps of the Collatz map that bring `n` to 1 (at most 1000
steps). -/
def collatzSteps (n : Nat) : Nat := Id.run do
  let mut m := n
  let mut k := 0
  for _ in [0:1000] do
    if m ≤ 1 then break
    m := if m % 2 == 0 then m / 2 else 3 * m + 1
    k := k + 1
  return k

/-- The points `(n, steps)` for `n` from 1 to 30. -/
def collatzPoints : Array Point :=
  valuesOf (fun n => (collatzSteps n).toFloat) 1 30

/-- Collatz stopping times of 1 to 30, with markers and a labeled point. -/
@[figure]
def collatz : Figure where
  title := "Collatz stopping times"
  panels := #[{
    x := { label := "n" }, y := { label := "steps to reach 1" },
    series := #[.line "steps" collatzPoints (markers := true)],
    notes := #[
      .point ⟨27, (collatzSteps 27).toFloat⟩ "27 takes 111 steps"] }]
```

:::figure PILeanManual.Plots.collatz (alt := "A jagged line with a marker at each n from 1 to 30, mostly below 25 steps. A peak at n = 27 is labeled '27 takes 111 steps'.")
:::

## Scatter
%%%
tag := "plot-scatter"
%%%

{name}`PILean.Plot.Series.scatter` draws points as markers only.

```lean
/-- `n` numbers in `[0, 1)` from a fixed linear congruential generator, the
same on every run. -/
def uniforms (seed n : Nat) : Array Float := Id.run do
  let mut s : UInt64 := seed.toUInt64
  let mut out := #[]
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    out := out.push ((s >>> 11).toNat.toFloat / 9007199254740992.0)
  return out

/-- Points scattered around a center. -/
def cloud (seed : Nat) (cx cy r : Float) : Array Point :=
  let u := uniforms seed 120
  (List.range 60).toArray.map fun i =>
    let a := 6.283185307179586 * u[2 * i]!
    let d := r * u[2 * i + 1]!.sqrt
    ⟨cx + d * a.cos, cy + d * a.sin⟩

/-- Two clusters of points. -/
@[figure]
def scatter : Figure where
  title := "Two clusters"
  panels := #[{
    x := { label := "first measurement" },
    y := { label := "second measurement" },
    series := #[.scatter "group A" (cloud 1 2 3 1.2),
      .scatter "group B" (cloud 2 4.5 1.5 1)] }]
```

:::figure PILeanManual.Plots.scatter (alt := "Two round clouds of 60 markers each: group A centered near (2, 3), group B near (4.5, 1.5).")
:::

## Steps
%%%
tag := "plot-step"
%%%

{name}`PILean.Plot.Series.step` draws a step function through its points. The value changes
after each point (`.post`, the default), before each point (`.pre`) or at the halfway position
(`.mid`).

```lean
/-- The number of primes up to `n`, by trial division. -/
def primeCount (n : Nat) : Nat :=
  ((List.range (n + 1)).filter fun k =>
    k ≥ 2 && (List.range (k.sqrt + 1)).all fun d =>
      d < 2 || k % d != 0).length

/-- The number of primes up to `n`, for each `n` from 0 to 200. -/
def primeCounts : Array Point :=
  (List.range 201).toArray.map fun n =>
    ⟨n.toFloat, (primeCount n).toFloat⟩

/-- The function `x / ln x`. -/
def overLog (x : Float) : Float := x / x.log

/-- The prime-counting function as steps, against `n / ln n`. -/
@[figure]
def primes : Figure where
  title := "Counting primes"
  panels := #[{
    x := { label := "n" }, y := { label := "primes up to n" },
    series := #[
      .step "π(n)" primeCounts,
      .function "n / ln n" overLog 3 200 (dash := #[5, 4])] }]
```

:::figure PILeanManual.Plots.primes (alt := "A staircase that counts the primes up to n for n from 0 to 200, and reaches 46. The dashed curve n over ln n starts at n = 3 a little above the staircase, crosses it several times up to n = 17, and is below it from there on.")
:::

## Areas
%%%
tag := "plot-area"
%%%

{name}`PILean.Plot.Series.area` fills the region between a line and a `base` value (0 by
default), at the {name}`PILean.Style.areaOpacity` of the style. It also draws the line.

```lean
/-- A damped oscillation about the value 2. -/
def signal (t : Float) : Float := 2 + (-t / 4).exp * (2 * t).sin

/-- The signal at 81 times from 0 to 10. -/
def signalPoints : Array Point :=
  (List.range 81).toArray.map fun i =>
    let t := i.toFloat / 8
    ⟨t, signal t⟩

/-- The signal over the value 1. -/
@[figure]
def area : Figure where
  title := "An area"
  panels := #[{
    x := { label := "t" }, y := { label := "signal" },
    series := #[.area "signal" signalPoints (base := 1)] }]
```

:::figure PILeanManual.Plots.area (alt := "A filled region between the level 1 and a damped oscillation that starts at 2, swings between about 1.3 and 2.8 and settles at 2.")
:::

## Bands
%%%
tag := "plot-band"
%%%

{name}`PILean.Plot.Series.band` fills the region between two curves over the same abscissae
("fill between"). It can also have a middle line. A value of `x`, `lo` or `hi` that is not finite
splits the band. The band fills only the runs of two or more consecutive abscissae where all three
values are finite.

```lean
/-- The abscissae of the band. -/
def bandXs : Array Float :=
  (List.range 61).toArray.map fun i => i.toFloat / 6

/-- The middle line of the band. -/
def bandMid : Array Float := bandXs.map fun x => 2 + x.sin + 0.15 * x

/-- The lower edge of the band. -/
def bandLo : Array Float :=
  bandMid.mapIdx fun i m => m - 0.4 - 0.05 * i.toFloat / 6

/-- The upper edge of the band. -/
def bandHi : Array Float :=
  bandMid.mapIdx fun i m => m + 0.4 + 0.05 * i.toFloat / 6

/-- A mean with a widening spread around it. -/
@[figure]
def band : Figure where
  title := "Mean and spread"
  panels := #[{
    x := { label := "time" }, y := { label := "value" },
    series := #[.band "mean ± spread" bandXs bandLo bandHi
      (some bandMid)],
    notes := #[.hline 3 "threshold"] }]
```

:::figure PILeanManual.Plots.band (alt := "A wavy middle line that rises from 2 to about 3, inside a shaded band that widens from 0.8 to 1.8 across. A horizontal reference line at 3 is labeled 'threshold'.")
:::

## Grouped Bars
%%%
tag := "plot-bars"
%%%

{name}`PILean.Plot.Series.bars` puts bars on a categorical horizontal axis. It has the
categories, and one array of values for each group. The groups are side by side. If a panel has
several of these series, its axis has the categories of all of them, and all bars are side by side.

```lean
/-- Five days. -/
def days : Array String := #["Mon", "Tue", "Wed", "Thu", "Fri"]

/-- For each group, its value on each day. -/
def counts : Array (String × Array Float) :=
  #[("north", #[12, 15, 9, 17, 14]), ("south", #[8, 11, 13, 10, 16]),
    ("east", #[5, 7, 6, 9, 8])]

/-- Three groups of five values. -/
@[figure]
def groupedBars : Figure where
  title := "Grouped bars"
  panels := #[{
    x := { label := "day" }, y := { label := "count" },
    series := #[.bars days counts] }]
```

:::figure PILeanManual.Plots.groupedBars (alt := "Bars for Monday to Friday, three per day for north, south and east. North is highest on most days, at 17 on Thursday.")
:::

## Stacked Bars
%%%
tag := "plot-stacked"
%%%

With `stacked := true`, the groups are stacked. Negative values stack below the baseline.

```lean
/-- The four quarters of a year. -/
def quarters : Array String := #["Q1", "Q2", "Q3", "Q4"]

/-- What comes in and what goes out in each quarter. -/
def balance : Array (String × Array Float) :=
  #[("income", #[30, 34, 28, 40]), ("grants", #[10, 8, 12, 9]),
    ("costs", #[-22, -25, -20, -27])]

/-- Income and grants above the line, costs below. -/
@[figure]
def stackedBars : Figure where
  title := "Stacked bars"
  panels := #[{
    x := { label := "quarter" }, y := { label := "balance" },
    series := #[.bars quarters balance (stacked := true)] }]
```

:::figure PILeanManual.Plots.stackedBars (alt := "Four quarters, each a bar of income with grants stacked on top, between 40 and 49 high. Costs are below the zero line, between -20 and -27.")
:::

## Histograms
%%%
tag := "plot-histogram"
%%%

{name}`PILean.Plot.Series.histogram` counts values in bins of a nice width
({name}`PILean.Plot.histogramBins`). The width is near `(max - min) / k`. Here `k` is the given
number of bins, or `⌈√n⌉` clamped to 5 to 60. The histogram shows counts, or a density with
`density := true`. If a panel has two or more histograms, their bars are outlines with a translucent
color, so that no bar hides another.

```lean
/-- Approximately normal numbers: the sum of twelve uniforms, less six. -/
def normals (seed n : Nat) : Array Float :=
  let u := uniforms seed (12 * n)
  (List.range n).toArray.map fun i =>
    (List.range 12).foldl (fun acc j => acc + u[12 * i + j]!) 0 - 6

/-- 1000 such numbers. -/
def samples : Array Float := normals 7 1000

/-- A histogram of the numbers. -/
@[figure]
def histogram : Figure where
  title := "A histogram"
  panels := #[{
    x := { label := "value" }, y := { label := "count" },
    series := #[.histogram "samples" samples] }]
```

:::figure PILeanManual.Plots.histogram (alt := "A bell-shaped histogram of values between about -3.5 and 3.5, highest around 0.")
:::

## Functions
%%%
tag := "plot-function"
%%%

{name}`PILean.Plot.Series.function` plots a `Float → Float` function on an interval.
{name}`PILean.Plot.sampleFunction` takes the samples for the picture. It starts with 64 pieces.
It cuts a piece in half while the midpoint of the piece is more than a quarter pixel from the
chord. It also cuts a piece in half while the piece is wider than 8 pixels. It cuts a piece in
half 14 times at most, and it uses 6000 evaluations at most.

The sampler first clamps values that are far outside the visible range. Thus a pole does not
move the refinement out of view. A piece at full depth can have ends that are more than two pixels
apart. The sampler takes such a piece as a jump and breaks the curve. If you do not give the
vertical domain, the automatic range can leave out the extreme 2 % of the samples at each end.
It does this only if those samples are far from the other samples.

```lean
/-- π, for the interval. -/
def pi : Float := 3.141592653589793

/-- A function with a pole at 0. -/
def reciprocal (x : Float) : Float := 1 / x

/-- A function with a jump at each integer. -/
def stairs (x : Float) : Float := x.floor / 2

/-- Functions with poles and jumps, drawn without lines across them. -/
@[figure]
def poles : Figure where
  title := "Poles and jumps"
  panels := #[{
    x := { label := "x", domain := some (-2 * pi, 2 * pi) },
    y := { label := "y", domain := some (-4, 4) },
    series := #[.function "tan x" Float.tan (-2 * pi) (2 * pi),
      .function "1 / x" reciprocal (-2 * pi) (2 * pi),
      .function "⌊x⌋ / 2" stairs (-2 * pi) (2 * pi)] }]
```

:::figure PILeanManual.Plots.poles (alt := "The tangent with its branches separated at the poles, the hyperbola 1/x in two branches, and a staircase floor(x)/2, all between -4 and 4.")
:::

The sampler is tested for refinement, poles, jumps and undefined regions. It works in floating
point, and it can miss a feature that is narrower than its smallest step. If the exact values on a
grid are important, use an exact series ({ref "plot-exact"}[Exact Functions]).

## Error Bars
%%%
tag := "plot-errorbars"
%%%

{name}`PILean.Plot.Series.errorBars` draws points with vertical bars. Each point has a pair
`(below, above)`.

```lean
/-- The fitted line. -/
def fit (x : Float) : Float := 0.8 + 0.55 * x

/-- Eight measured points, scattered about the line. -/
def measured : Array Point :=
  (List.range 8).toArray.map fun i =>
    let x := (i + 1).toFloat
    ⟨x, fit x + 0.4 * (uniforms 11 8)[i]! - 0.2⟩

/-- The errors of the points, below and above. -/
def spreads : Array (Float × Float) :=
  (List.range 8).toArray.map fun i =>
    (0.3 + 0.04 * i.toFloat, 0.3 + 0.05 * i.toFloat)

/-- Measurements with error bars and a fitted line. -/
@[figure]
def errors : Figure where
  title := "Measurements with error bars"
  panels := #[{
    x := { label := "dose" }, y := { label := "response" },
    series := #[
      .function "fit" fit 0.5 8.5 (dash := #[5, 4]),
      .errorBars "measured" measured spreads] }]
```

:::figure PILeanManual.Plots.errors (alt := "Eight measured points from dose 1 to 8, with vertical error bars that grow slightly. They are scattered about a dashed straight line that rises from about 1 to 5.5.")
:::

## Exact Functions
%%%
tag := "plot-exact"
%%%

{name}`PILean.Plot.Series.ofExact` plots a function on the rational numbers, `f : Rat → Rat`,
through its exact samples on a grid. The samples are the `n + 1` points `(x, f x)` with
`x = lo + k (hi - lo) / n` for `k = 0, …, n`. {name}`PILean.Exact.toFloat` converts each
coordinate to a floating-point number. The series is a line through those points and nothing
more. Between two samples, the picture is a straight segment.

```lean
/-- A cubic, exactly. -/
def cubic (x : Rat) : Rat := x * x * x - 2 * x

/-- The cubic through its 25 exact samples on `[-2, 2]`. -/
@[figure]
def exactCubic : Figure where
  title := "A cubic from exact samples"
  panels := #[{
    x := { label := "x" }, y := { label := "x³ - 2x" },
    series := #[.ofExact "x³ - 2x" cubic (-2) 2 24,
      .scatterOfSamples "samples" (Exact.samples cubic (-2) 2 24)] }]
```

:::figure PILeanManual.Plots.exactCubic (alt := "A cubic curve from (-2, -4) through a local maximum near (-0.8, 1.1) and a local minimum near (0.8, -1.1) to (2, 4). A marker is at each of its 25 samples.")
:::

A line series draws one line through the positions of its points, which is broken only at a point
without a position. The positions are calculated in floating point.

```lean (name := exactEx)
#eval Exact.grid (-2) 2 4
#eval Exact.samples cubic (-2) 2 4
#eval (Series.ofExact "c" cubic (-2) 2 4).points.size
```

```leanResult exactEx
```

## Exact Data
%%%
tag := "plot-exact-data"
%%%

{name}`PILean.Plot.Series.ofIntPoints` and {name}`PILean.Plot.Series.scatterOfIntPoints` plot a
list of integer points as a line or as markers, point for point. The plot has the same number
of points as the list, in the same order, with no point added or removed.

```lean
/-- `k² mod 13` for `k = 0, …, 26`, as integer pairs. -/
def squaresMod13 : List (Int × Int) :=
  (List.range 27).map fun (k : Nat) => (Int.ofNat k, Int.ofNat (k * k % 13))

/-- The squares modulo 13, as a line and as markers. -/
@[figure]
def residues : Figure where
  title := "Squares modulo 13"
  panels := #[{
    x := { label := "k" }, y := { label := "k² mod 13" },
    series := #[.ofIntPoints "k² mod 13" squaresMod13,
      .scatterOfIntPoints "points" squaresMod13] }]
```

:::figure PILeanManual.Plots.residues (alt := "A zigzag line with markers through the points (k, k squared mod 13) for k from 0 to 26, between 0 and 12. It repeats every 13 steps.")
:::

# Axes and Scales
%%%
tag := "plot-axes"
%%%

A linear axis has ticks at 1, 2 or 5 times a power of ten ({name}`PILean.Plot.niceTicks`). The
number of ticks follows from the length of the axis ({name}`PILean.Style.tickDensity` on 400
pixels), and there are minor ticks. A domain from the data is made larger to whole ticks. There is
one exception: if a panel has only graphs of functions, its horizontal axis is their interval as
given. A given `domain` does not change if the axis can have it. It must be finite and go from a
lower to a higher value, and on a logarithmic axis it must start above 0. If not, the axis has
another domain, and the checks report the problem `badDomain`. For example, a logarithmic axis with
the domain `(0, 100)` starts at the least positive value of the data.

A logarithmic axis (`scale := .log`) has ticks at decades, with fewer decades when there are many.
Its minor ticks are at 2 to 9 times each decade. If the domain contains fewer than two powers
of ten, the ticks use steps in the data values. The axis keeps its logarithmic scale.
For example, a domain from 2.1 to 2.9 can show 2.2, 2.4, 2.6 and 2.8. The plot omits
values at or below zero on a logarithmic axis. If the interval of a function starts at or below
zero on a logarithmic horizontal axis, its graph starts at the least positive value of the data, or
at a tenth of the end of the interval, and the checks report the problem `baseOffAxis`.

Close ticks can show full values such as 1000000 and 1000020. A scientific label includes
its power of ten. If the full numbers need too much space, an axis with steps in the data
values can show an offset below the plot. Add the signed offset to the tick value. For example, with
`x offset +1000000`, the tick `20` means 1000020. With `y offset −1000100`, the tick `20`
means −1000080. Each offset is part of the drawing in all output formats.

The plot can omit labels that do not fit and keep the tick marks. Near the precision limit
of the data, the plot can use the two ends as ticks.

```lean
/-- The sequence `n³`. -/
def cube (n : Nat) : Float := n.toFloat ^ 3

/-- The sequence `2ⁿ`. -/
def powerOfTwo (n : Nat) : Float := (2 : Float) ^ n.toFloat

/-- The sequence `n!`. -/
def factorial (n : Nat) : Float :=
  (List.range n).foldl (fun a k => a * (k + 1).toFloat) 1

/-- `n!`, `2ⁿ` and `n³` on a logarithmic axis. -/
@[figure]
def growth : Figure where
  title := "Growth on a logarithmic axis"
  panels := #[{
    x := { label := "n" }, y := { label := "value", scale := .log },
    series := #[
      .line "n³" (valuesOf cube 1 16) (markers := true),
      .line "2ⁿ" (valuesOf powerOfTwo 1 16) (markers := true),
      .step "n!" (valuesOf factorial 1 16)] }]
```

:::figure PILeanManual.Plots.growth (alt := "Three series on a logarithmic vertical axis from 1 to about 10 to the 13. n cubed bends over, and 2 to the n is a straight line. n factorial is steps that curve upwards past both.")
:::

These are the ticks of two ranges:

```lean (name := ticksEx)
#eval (niceTicks 0 97 6).values
#eval (niceTicks 0.0013 0.0091 5).values
```

```leanResult ticksEx
```

# Panels
%%%
tag := "plot-panels"
%%%

Panels fill a grid of `columns`, row by row. With `shareX` or `shareY`, the panels use one
axis: one domain, or one list of the categories of all the bars. Only the outer panels show tick
labels. If a panel gives a domain, the other panels use it too. If the panels give different
domains or kinds of axis, they cannot use one axis. The same holds if `equalAspect` puts the
horizontal ticks out of line within a column or the vertical ticks out of line within a row.
Then each panel has its own tick labels on that axis, and the figure reports `sharedAxis`.

```lean
/-- The wave with the frequency `k` and the amplitude `1 / k`. -/
def harmonic (k : Nat) (t : Float) : Float :=
  (k.toFloat * t).sin / k.toFloat

/-- Four panels sharing their axes. -/
@[figure]
def smallMultiples : Figure where
  title := "Small multiples with shared axes"
  width := 720
  height := 480
  columns := 2
  shareX := true
  shareY := true
  legend := false
  panels := #[1, 2, 3, 4].map fun (k : Nat) =>
    { title := s!"harmonic {k}"
      x := { label := "t" }
      y := { label := "amplitude" }
      series := #[.function s!"sin {k}t" (harmonic k) 0 (2 * pi)] }
```

:::figure PILeanManual.Plots.smallMultiples (alt := "A two by two grid of panels titled harmonic 1 to 4, on the same axes. Each panel is one sine wave on 0 to 2 pi with 1 to 4 periods and amplitudes 1, 1/2, 1/3 and 1/4. Only the outer panels have tick labels.")
:::

A panel with `equalAspect` uses the same number of pixels for one unit across and for one unit
down. To do this, it makes its plot area narrower or shorter, and centers it. The annotations
{name}`PILean.Plot.Annotation.hband` and {name}`PILean.Plot.Annotation.vband` shade a band of the
vertical or the horizontal axis, with a label, under the series.

```lean
/-- The unit circle, as 96 equal steps. -/
def circlePoints : Array Point :=
  (List.range 97).toArray.map fun i =>
    let a := 2 * pi * i.toFloat / 96
    ⟨a.cos, a.sin⟩

/-- A unit circle on equal axes with a shaded band. -/
@[figure]
def equalAxes : Figure where
  title := "Equal axes"
  width := 480
  height := 320
  panels := #[{
      equalAspect := true
      x := { label := "x", domain := some (-1.5, 1.5) }
      y := { label := "y", domain := some (-1.2, 1.2) }
      series := #[.line "unit circle" circlePoints]
      notes := #[.hband (-0.5) 0.5 "|y| ≤ 1/2"] }]
```

:::figure PILeanManual.Plots.equalAxes (alt := "A round unit circle on axes from -1.5 to 1.5 and -1.2 to 1.2 with equal units. A gray band is shaded between y = -1/2 and 1/2.")
:::

# Data That Does Not Fit
%%%
tag := "plot-awkward"
%%%

PILean draws a plot from all data that it gets:

* Non-finite values are not used for the extents. They break a line, an area and a band where
  they occur. A point of a line alone between two such breaks is a dot.
* A panel without a finite value shows its axes on `[0, 1]` and the note "No data".
* A constant series gets an interval around its value.
* Very large values are drawn, with their coordinates clamped in the output, and labeled with
  powers of ten.

```lean
/-- An empty panel, a constant, huge values and a gap. -/
@[figure]
def awkward : Figure where
  title := "Awkward data"
  width := 720
  height := 440
  columns := 2
  legend := false
  panels := #[
    { title := "no data", x := { label := "x" }, y := { label := "y" } },
    { title := "a constant",
      x := { label := "i" }, y := { label := "value" },
      series := #[.line "c" #[⟨0, 5⟩, ⟨1, 5⟩, ⟨2, 5⟩]] },
    { title := "huge values",
      x := { label := "i" }, y := { label := "value" },
      series := #[.line "h" #[⟨0, 1e15⟩, ⟨1, 3e15⟩, ⟨2, 2e15⟩]] },
    { title := "a gap", x := { label := "i" }, y := { label := "value" },
      series := #[
        .line "g" #[⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 0 / 0⟩, ⟨3, 2⟩, ⟨4, 3⟩]] }]
```

:::figure PILeanManual.Plots.awkward (alt := "Four panels. 'no data' has axes from 0 to 1 and a note. 'a constant' has a flat line at 5. 'huge values' has ticks labeled as multiples of a power of ten. 'a gap' has a line broken where a value is not a number.")
:::

# Labels for the Reader
%%%
tag := "plot-checks"
%%%

{api}`PILean.Plot.Check` reports a plot if a reader cannot know what its axes or its curves are.
It reports these panels:

* a panel whose horizontal or vertical axis has no label
* a panel with two or more series that the legend and direct labels do not name. Each group of
  a bar series counts as a series. A direct label is an annotation whose text is the label of
  the series.

The `checks` level of the figure works as for plane figures. With it, `pilean-build` and the
Verso blocks warn about the problems (the default), fail, or do not look for them. A panel that
has no labels on purpose says so ({name}`PILean.Plot.Panel.bare`), and it is not checked. Each
plot on this page has labels.

```lean (name := plotCheckEx)
/-- One series, no axis labels. -/
def unlabelled : Panel := { series := #[.line "a" #[⟨0, 0⟩, ⟨1, 1⟩]] }

/-- Labeled axes, two series. -/
def twoSeries : Panel :=
  { x := { label := "t" }, y := { label := "u" },
    series := #[.line "a" #[⟨0, 0⟩, ⟨1, 1⟩], .line "b" #[⟨0, 1⟩, ⟨1, 0⟩]] }

#eval (Figure.problems { panels := #[unlabelled] }).map (·.kind)
#eval (Figure.problems
  { panels := #[twoSeries], legend := false }).map (·.kind)
#eval (Figure.problems { panels := #[twoSeries] }).size
#eval (Figure.problems
  { panels := #[{ unlabelled with bare := true }] }).size
```

```leanResult plotCheckEx
```
