/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.Examples

/-!
# Plot, canvas and animation checks

Named checks of the scales, the function sampler, histograms, the figure model on awkward data,
the canvas and the animation model.
-/

namespace PILeanTest.Plots

open PILean PILean.Plot PILean.Canvas PILeanTest.Examples

/-- True if `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The labels in the shared export frame have room and stay centered on their own ticks. -/
private def labelsFit (st : Style) : Bool := Id.run do
  let p : Panel := {
    x := { domain := some (-1.00001e-90, -1e-90) },
    y := { scale := .log, domain := some (2.1, 2.9) },
    series := #[.line "series" #[⟨-1.00001e-90, 2.1⟩, ⟨-1e-90, 2.9⟩]] }
  let fig : Figure := { width := 320, height := 210, style := st, panels := #[p] }
  let some l := fig.layout[0]? | return false
  let mut edge : Float := 0
  let mut count := 0
  let mut vertical := 0
  for shape in (drawFrame st l p).2 do
    match shape with
    | .text s pt size _ .middle .. =>
      let half := st.text.width s size / 2
      if pt.x - half < edge || pt.x + half > fig.width then return false
      if !l.sx.major.any (fun v => formatTick l.sx v == s &&
          (l.sx.map l.area.x0 l.area.x1 v).map crisp == some pt.x) then return false
      edge := pt.x + half + st.tickLabelGap
      count := count + 1
    | .text s pt size _ .finish .. =>
      if !l.sy.major.any (fun v => formatTick l.sy v == s &&
          (l.sy.map l.area.y1 l.area.y0 v).map (fun y => crisp y + size * 0.36) == some pt.y)
        then return false
      vertical := vertical + 1
    | _ => pure ()
  return count ≥ 2 && vertical ≥ 2

/-- A narrow plot needs signed offsets on both axes. Its tick labels, captions and axis
titles all use the same drawing as the SVG, PNG and PDF exporters. -/
private def offsetLabelsFit (st : Style) (inkExpected : Rgba) (kind := ScaleKind.linear) :
    Bool := Id.run do
  let st := { st with tickDensity := 10 }
  let p : Panel := {
    x := { scale := kind, domain := some (1000000, 1000100), label := "Time" }
    y := { domain := some (-100000000100, -100000000000), label := "Value" }
    series := #[.line "" #[⟨1000000, -100000000100⟩, ⟨1000100, -100000000000⟩]] }
  let fig : Figure := { width := 275, height := 210, style := st, panels := #[p] }
  let some l := fig.layout[0]? | return false
  let .group shapes .. := fig.draw | return false
  let mut xs := #[]
  let mut captions := #[]
  let mut ys := #[]
  let mut edge : Float := 0
  let mut base : Float := 0
  for shape in shapes do
    match shape with
    | .text s pt size ink .middle .. =>
      if s == "Value" then continue
      if s == "Time" then
        if pt.y ≤ base then return false
      else
        let half := st.text.width s size / 2
        if pt.x - half < edge || pt.x + half > fig.width then return false
        let some v := l.sx.major[xs.size]? | return false
        if (l.sx.map l.area.x0 l.area.x1 v).map crisp != some pt.x then return false
        if ink != inkExpected then return false
        edge := pt.x + half + st.tickLabelGap
        xs := xs.push s
        base := pt.y
    | .text s pt size _ .finish .. =>
      if has s "offset" then
        if pt.x < st.text.width s size || pt.x > fig.width || pt.y ≥ fig.height ||
            pt.y < base + size then return false
        captions := captions.push s
        base := pt.y
      else
        let some v := l.sy.major[ys.size]? | return false
        let some y := l.sy.map l.area.y1 l.area.y0 v | return false
        if crisp y + size * 0.36 != pt.y then return false
        ys := ys.push s
    | _ => pure ()
  return xs == #["0", "20", "40", "60", "80", "100"] &&
    ys == #["0", "50", "100"] && captions == #["x offset +1000000", "y offset −100000000100"]

/-- The checks of scales and ticks. -/
def scales : Array (String × Bool) :=
  let lg := Scale.ofDomain .log 3 4000 6 false
  let ln := Scale.ofDomain .linear 0 1 6 false
  let labels := fun (s : Scale) => s.major.map (formatTick s)
  #[("labels: separate signed offsets preserve the ticks on both axes",
      let custom := { Style.light with inkMuted := ⟨40, 50, 90, 255⟩ }
      offsetLabelsFit .light Style.light.inkSecondary &&
        offsetLabelsFit .dark Style.dark.inkSecondary &&
        offsetLabelsFit .light Style.light.inkSecondary .log &&
        offsetLabelsFit custom custom.inkMuted),
    ("log: widening across a power of ten contains the full data extent",
      let s := Scale.ofDomain .log 9.999999999 10.000000001 5 false
      s.lo ≤ 9.999999999 && s.hi ≥ 10.000000001),
    ("labels: adjacent floats retain both ticks with a shared offset",
      let a := 1e150
      let b := a * (1 + 2e-16)
      let p : Panel := {
        x := { label := "Time", domain := some (a, b) }, y := { label := "Value" }
        series := #[.line "" #[⟨a, 0⟩, ⟨b, 1⟩]] }
      let f : Figure := { width := 210, height := 210, panels := #[p] }
      match f.draw with
      | .group shapes .. =>
        let names := shapes.filterMap fun shape => match shape with
          | .text s _ _ _ .middle .. => some s
          | .text s _ _ _ .finish .. => if has s "offset" then some s else none
          | _ => none
        names.toList.take 3 == ["0", "2×10¹³⁴", "x offset +10¹⁵⁰"]
      | _ => false),
    ("labels: the light and dark export frames fit the labels on their ticks",
      labelsFit .light && labelsFit .dark),
    ("labels: neighboring floats have two distinct labels and positions",
      [ScaleKind.linear, .log].all fun kind =>
        let s := Scale.ofDomain kind 1e150 (1e150 * (1 + 2e-16)) 5 true
        s.major == #[s.lo, s.hi] && (labels s).toList.eraseDups.length == 2 &&
          s.map 0 100 s.lo == some 0 && s.map 0 100 s.hi == some 100),
    ("labels: full values at close ticks of either sign",
      labels (.ofDomain .linear 1000000 1000100 5 true) ==
        #["1000000", "1000020", "1000040", "1000060", "1000080", "1000100"] &&
      labels (.ofDomain .linear (-1000100) (-1000000) 5 true) ==
        #["−1000100", "−1000080", "−1000060", "−1000040", "−1000020", "−1000000"]),
    ("labels: signed mantissas, no double minus, and sufficient places at extreme scales",
      timesPow10 (-2.5e8) 8 == "−2.5×10⁸" && timesPow10 (-1e8) 8 == "−10⁸" &&
      [1e-150, 1e150].all fun m =>
        let s := Scale.ofDomain .linear m (1.00001 * m) 5 true
        let xs := labels s
        xs.size ≥ 3 && xs.toList.eraseDups.length == xs.size),
    ("log: a fixed interval inside a decade has distinct values on a logarithmic map",
      [(2, 8), (2.1, 2.9), (2.1e-8, 2.9e-8)].all fun (a, b) =>
        let s := Scale.ofDomain .log a b 5 true
        s.lo == a && s.hi == b && s.major.size ≥ 2 &&
          (labels s).toList.eraseDups.length == s.major.size &&
          s.major.all (fun v => v ≥ a && v ≤ b && !s.minor.contains v) &&
          (s.map 0 1 ((a + b) / 2)).getD 0 > 0.5),
    ("log: fractional values retain their decimal places",
      labels (.ofDomain .log 2.1 2.9 5 true) == #["2.2", "2.4", "2.6", "2.8"]),
    ("log: decades widened to whole powers of ten",
      lg.lo == 1 && lg.hi == 10000 && lg.major == #[1, 10, 100, 1000, 10000]),
    ("log: minor ticks at 2–9 times each decade", lg.minor.size == 32 &&
      lg.minor.all fun v => v > 1 && v < 10000),
    ("log: many decades are thinned", (Scale.ofDomain .log 1e-10 1e30 6 false).major.size ≤ 8),
    ("log: non-positive bounds are moved to positive values",
      (Scale.ofDomain .log (-5) 100 6 false).lo > 0),
    ("log: values at or below zero have no position", (lg.map 0 100 0).isNone &&
      (lg.map 0 100 (-1)).isNone && (lg.map 0 100 100).isSome),
    ("linear: minor ticks between majors, none on them",
      ln.minor.size > 0 && ln.minor.all fun v => !ln.major.any fun m => (m - v).abs < 1e-9),
    ("tick multipliers ascend", tickMultipliers (-3) 4 == [-3, -2, -1, 0, 1, 2, 3, 4] &&
      tickMultipliers 5 4 == []),
    ("labels: powers of ten in superscript for huge and tiny values",
      eNotation 2.5e7 == "2.5×10⁷" && eNotation 3e-6 == "3×10⁻⁶" && eNotation 1e10 == "10¹⁰"),
    ("labels: one style for every tick of a linear axis",
      let big := Scale.ofDomain .linear 0 1.2e10 5 false
      big.major.all (fun v => v == 0 || ((formatTick big v).splitOn "×10¹⁰").length > 1 ||
        formatTick big v == "10¹⁰")),
    ("labels: logarithmic labels as numbers within 10⁻³ to 10⁴",
      formatTick lg 1000 == "1000" && formatTick lg 10 == "10"),
    ("labels: logarithmic labels all as powers of ten past that",
      let wide := Scale.ofDomain .log 1 1e18 6 false
      wide.major.all fun v => (formatTick wide v).startsWith "10" &&
        !(formatTick wide v).contains 'e')]

/-- The largest vertical step between neighbouring points of polylines. -/
def maxStep (pls : Array (Array Point)) : Float :=
  pls.foldl (fun m pl => (List.range (pl.size - 1)).foldl (fun m i =>
    max m (((pl[i + 1]?).map (·.y)).getD 0 - ((pl[i]?).map (·.y)).getD 0 |>.abs)) m) 0

/-- The number of points of polylines. -/
def points (pls : Array (Array Point)) : Nat := pls.foldl (· + ·.size) 0

/-- The polylines of `sampleFunction` for `f` on `[x0, x1]`, at `scale` pixels a unit both ways
in a plot 300 pixels high showing `[-1, 1]`, with the budget `maxPoints`, and the number of times
it evaluated `f` (counted by `sampleFunctionM` in a state monad). -/
def countedSamples (f : Float → Float) (x0 x1 scale : Float) (maxPoints : Nat) :
    Array (Array Point) × Nat :=
  (sampleFunctionM (M := StateM Nat) (fun x => do modify (· + 1); pure (f x)) x0 x1 scale scale
    300 (-1) 1 maxPoints).run 0 |>.run

/-- The checks of the function sampler. -/
def sampler : Array (String × Bool) :=
  let tan := sampleFunction Float.tan (-2 * pi) (2 * pi) 50 50 400 (-4) 4
  let sqrt := sampleFunction Float.sqrt (-1) 1 300 300 300 (-1) 1
  let floor := sampleFunction Float.floor 0 5 100 100 300 0 5
  let sine := sampleFunction Float.sin 0 (2 * pi) 100 100 200 (-1) 1
  let nan := sampleFunction (fun _ => 0 / 0) 0 1 100 100 100 0 1
  #[("sampler: tan is broken at each of its four poles", tan.size == 5),
    ("sampler: no segment of tan crosses the plot (no line through a pole)",
      tan.all fun pl => maxStep #[pl.filter fun p => p.y.abs < 8] < 8),
    ("sampler: √x starts where it is defined", match sqrt[0]? >>= (·[0]?) with
      | some p => p.x ≥ 0 && p.x < 0.001
      | none => false),
    ("sampler: ⌊x⌋ has no risers", floor.size == 5 && maxStep floor < 0.01),
    ("sampler: a smooth curve is one polyline with few points",
      sine.size == 1 && points sine < 1200),
    ("sampler: a function defined nowhere gives nothing", nan.isEmpty),
    ("sampler: the budget bounds the evaluations, the first pieces' ends included",
      [2, 3, 10, 64, 65, 66, 100, 2000].all fun n =>
        (countedSamples (fun x => (1 / x).sin) 0.0001 1 1000 n).2 ≤ n &&
          (countedSamples id 0 1 100 n).2 ≤ n),
    ("sampler: a budget that is used up is used exactly",
      [10, 100, 2000].all fun n =>
        (countedSamples (fun x => (1 / x).sin) 0.0001 1 1000 n).2 == n),
    ("sampler: a budget below two points evaluates nothing and draws nothing",
      [0, 1].all fun n => countedSamples id 0 1 100 n == (#[], 0)),
    ("sampler: a budget of two points draws a straight line from its ends",
      countedSamples id 0 1 100 2 == (#[#[⟨0, 0⟩, ⟨1, 1⟩]], 2)),
    ("sampler: the monadic sampler gives the same samples",
      sampleFunction Float.sin 0 (2 * pi) 1000 1000 300 (-1) 1 ==
        (countedSamples Float.sin 0 (2 * pi) 1000 6000).1),
    ("sampler: an empty or non-finite interval gives nothing",
      (sampleFunction Float.sin 1 0 1 1 1 0 1).isEmpty &&
      (sampleFunction Float.sin 0 (1 / 0) 1 1 1 0 1).isEmpty)]

/-- The checks of histograms and the figure model. -/
def figures : Array (String × Bool) :=
  let bins := histogramBins (normals 7 2000) none
  -- the lettering writes SVG text, which these checks read
  let nanFig : Figure := { panels := #[{ series := #[.line "x" #[⟨0 / 0, 1⟩, ⟨1, 1 / 0⟩]] }],
                           style := { text := .lettering } }
  let huge : Figure := { panels := #[{ series := #[.line "x" #[⟨0, 1e300⟩, ⟨1, -1e300⟩]] }] }
  let one : Figure := { panels := #[{ series := #[.line "only" #[⟨0, 0⟩, ⟨1, 1⟩]] }] }
  let svg := functions.toSvg
  #[("histogram: every value in a bin", bins.foldl (· + ·.2.2) 0 == 2000),
    ("histogram: bins are contiguous", (List.range (bins.size - 1)).all fun i =>
      match bins[i]?, bins[i + 1]? with
      | some (_, b, _), some (a, _, _) => (a - b).abs < 1e-9
      | _, _ => false),
    ("histogram: empty and non-finite input", (histogramBins #[] none).isEmpty &&
      (histogramBins #[0 / 0, 1 / 0] none).isEmpty),
    ("histogram: decimal values on the edges of the bins are in the bin on their right",
      [0, 11, 12340].all fun a => [1, -1].all fun sign =>
        let vs := (List.range 10).toArray.map fun k => sign * ((a + k).toFloat / 10)
        (histogramBins vs (some 10)).map (·.2.2) == Array.replicate 10 1),
    ("histogram: uniform decimal data has bars of one height by default",
      let vs := (List.range 120).toArray.map fun k => (k % 10).toFloat / 10
      (histogramBins vs none).map (·.2.2) == Array.replicate 10 12),
    ("histogram: a value near an edge and not on it stays in its bin",
      (histogramBins #[0, 0.2999999999, 0.3, 0.3000000001, 0.9] (some 10)).map (·.2.2) ==
        #[1, 0, 1, 2, 0, 0, 0, 0, 0, 1]),
    ("figure: non-finite data shows the note", has nanFig.toSvg "No data"),
    ("figure: huge values give finite output", !has huge.toSvg "NaN" && !has huge.toSvg "inf"),
    ("figure: one series has no legend", !one.showsLegend && functions.showsLegend),
    ("figure: deterministic", svg == functions.toSvg),
    ("figure: text is escaped", has ({ title := "a<b & c", style := { text := .lettering } } :
      Figure).toSvg "a&lt;b &amp; c"),
    ("figure: the dark style's page", has (dark functions).toSvg "#16181c"),
    ("figure: an empty figure", has ({} : Figure).toSvg "<svg"),
    ("figure: legend entries of grouped bars", groupedBars.legendEntries.size == 3)]

/-- The horizontal coordinates of the commands of the filled paths that a series draws on a
laid-out panel (`fill`), or of its stroked paths (`!fill`), one array for each path. -/
def drawnXs (l : PanelLayout) (s : Series) (fill : Bool) : Array (Array Float) :=
  (drawSeries Style.light l s 0).filterMap fun
    | .path p f ln _ _ =>
      if (fill && f.isSome && ln.isNone) || (!fill && f.isNone && ln.isSome) then
        some (p.cmds.filterMap fun | .move q | .line q => some q.x | _ => none)
      else none
    | _ => none

/-- The laid-out panel of a figure with the one series `s`. -/
def layoutOf (s : Series) : Option PanelLayout :=
  ({ panels := #[{ series := #[s] }] } : Figure).layout[0]?

/-- The pixel abscissa of the data abscissa `x` on the panel `l`. -/
def pxOf (l : PanelLayout) (x : Float) : Float := ((l.toPx ⟨x, 0⟩).map (·.x)).getD (0 / 0)

/-- True if the band over `xs` from `lo` to `hi` fills exactly one region for each list of
indices of `want`: the upper curve through those abscissae from left to right, then the lower
curve back. -/
def bandFills (xs lo hi : Array Float) (want : List (List Nat)) : Bool :=
  match layoutOf (.band "b" xs lo hi) with
  | none => false
  | some l =>
    let px := fun (i : Nat) => pxOf l (xs[i]?.getD 0)
    drawnXs l (.band "b" xs lo hi) true ==
      (want.map fun is => (is.map px ++ (is.map px).reverse).toArray).toArray

/-- The checks of bands, areas and lines with values that are not finite: each is split into the
runs where its values are finite. An area with a base that is not finite draws its line. The ticks
of an interval whose length overflows are finite and few. -/
def gaps : Array (String × Bool) :=
  let nan : Float := 0 / 0
  let inf : Float := 1 / 0
  let xs : Array Float := #[0, 1, 2, 3, 4]
  let lo : Array Float := #[0, 0, 0, 0, 0]
  let hi : Array Float := #[1, 1, 1, 1, 1]
  let area := Series.area "a" #[⟨nan, 1⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 1⟩, ⟨4, nan⟩, ⟨5, 1⟩, ⟨6, 2⟩]
  let line := Series.line "l" #[⟨0, 1⟩, ⟨1, 2⟩, ⟨2, nan⟩, ⟨3, 1⟩, ⟨4, 2⟩]
  #[("band: finite values fill one region", bandFills xs lo hi [[0, 1, 2, 3, 4]]),
    ("band: a value that is not a number at the start is left out",
      bandFills xs (lo.set! 0 nan) hi [[1, 2, 3, 4]]),
    ("band: an upper value that is not a number in the middle splits the band",
      bandFills xs lo (hi.set! 2 nan) [[0, 1], [3, 4]]),
    ("band: a lower value that is not a number in the middle splits the band",
      bandFills xs (lo.set! 2 nan) hi [[0, 1], [3, 4]]),
    ("band: an abscissa that is not a number splits the band",
      bandFills (xs.set! 2 nan) lo hi [[0, 1], [3, 4]]),
    ("band: an infinite value at the end is left out",
      bandFills xs lo (hi.set! 4 inf) [[0, 1, 2, 3]] &&
        bandFills xs (lo.set! 4 (-inf)) hi [[0, 1, 2, 3]]),
    ("band: a finite triple alone between two gaps fills nothing",
      bandFills xs (lo.set! 2 nan) (hi.set! 4 nan) [[0, 1]] &&
        bandFills xs (lo.set! 1 nan) (hi.set! 3 inf) []),
    ("band: values that are all not finite fill nothing",
      bandFills xs (lo.map fun _ => nan) hi [] && bandFills xs lo (hi.map fun _ => inf) []),
    ("band: the values go as far as the shortest array",
      bandFills xs lo (hi.pop) [[0, 1, 2, 3]]),
    ("area: a region for each run of finite points, also when the first is not finite",
      match layoutOf area with
      | none => false
      | some l =>
        let px := pxOf l
        drawnXs l area true == #[#[px 1, px 1, px 2, px 3, px 3], #[px 5, px 5, px 6, px 6]]),
    ("line: a line for each run of finite points",
      match layoutOf line with
      | none => false
      | some l => drawnXs l line false == #[#[pxOf l 0, pxOf l 1], #[pxOf l 3, pxOf l 4]]),
    ("area: a base that is not finite gives the line without the region",
      [nan, inf, -inf].all fun b =>
        let a := Series.area "a" #[⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩] (base := b)
        match layoutOf a with
        | none => false
        | some l => drawnXs l a true == #[] &&
          drawnXs l a false == #[#[pxOf l 0, pxOf l 1, pxOf l 2]]),
    ("ticks: an interval whose length overflows is clamped to finite ticks",
      let t := niceTicks (-1e308) 1e308
      t.lo.isFinite && t.hi.isFinite && t.lo ≥ -maxAxisMagnitude * 2 &&
        t.hi ≤ maxAxisMagnitude * 2 && 0 < t.values.size && t.values.size ≤ 20 &&
        t.values.all Float.isFinite),
    ("ticks: a fixed interval whose length overflows is clamped to finite ticks",
      let t := niceTicks (-1.7e308) 1.7e308 (snap := false)
      t.lo == -maxAxisMagnitude && t.hi == maxAxisMagnitude && t.values.size ≤ 20 &&
        t.values.all Float.isFinite)]

/-- The spans across of the filled paths of the bars of a figure with one panel, one array for each
series. -/
def barSpans (series : Array Series) : Array (Array (Float × Float)) := Id.run do
  let some l := ({ panels := #[{ series }] } : Figure).layout[0]? | return #[]
  let total := series.foldl (fun n s => n + s.columns) 0
  let mut before := 0
  let mut out := #[]
  for s in series do
    out := out.push ((drawSeries Style.light l s 0 (some (before, total))).filterMap fun
      | .path p (some _) .. =>
        let xs := p.cmds.filterMap fun | .move q | .line q => some q.x | _ => none
        some (xs.foldl min (1 / 0), xs.foldl max (-1 / 0))
      | _ => none)
    before := before + s.columns
  return out

/-- The checks of several series of bars in one panel, of points alone between two gaps, and of
given domains that an axis cannot have. -/
def awkward : Array (String × Bool) :=
  let nan : Float := 0 / 0
  let g : Series := .bars #["a", "b"] #[("g", #[1, 2])]
  let h : Series := .bars #["c", "d"] #[("h", #[3, 4])]
  let k : Series := .bars #["b", "a", "e"] #[("k", #[5, 6, 7]), ("l", #[1, 1, 1])]
  let cats := fun (ss : Array Series) => ({ series := ss } : Panel).categories
  let disjoint := fun (series : Array Series) =>
    let spans := (barSpans series).flatten
    spans.size > 0 && (List.range spans.size).all fun i => (List.range i).all fun j =>
      let (a, b) := spans[i]!
      let (c, d) := spans[j]!
      decide (b ≤ c + 1e-6) || decide (d ≤ a + 1e-6)
  let dots := fun (s : Series) => match layoutOf s with
    | none => 0
    | some l => ((drawSeries Style.light l s 0).filter fun
        | .path _ (some _) none _ _ => true
        | _ => false).size
  let axis := fun (d : Float × Float) (scale : ScaleKind) (y : Array Float) =>
    ({ checks := .ignore
       panels := #[{ y := { scale, domain := some d }
                     series := #[.line "l" (y.mapIdx fun i v => ⟨i.toFloat, v⟩)] }] } : Figure)
  -- the axis goes past its domain by the padding of the plot
  let reaches := fun (f : Figure) (lo hi : Float) => match f.layout[0]? with
    | none => false
    | some l =>
      let past := fun (v : Float) => (l.toPx ⟨0, v⟩).any fun q =>
        ((q.y - l.area.y0).abs - Style.light.plotPadding).abs < 1e-6 ||
          ((q.y - l.area.y0 - l.area.height).abs - Style.light.plotPadding).abs < 1e-6
      past lo && past hi
  let kinds := fun (f : Figure) => f.dataProblems.map (·.kind)
  #[("bars: series with other categories get their own places on the axis",
      cats #[g, h] == #["a", "b", "c", "d"] && cats #[g, k] == #["a", "b", "e"] &&
        cats #[g] == #["a", "b"] && cats #[.bars #["x", "x"] #[("", #[1, 2])]] == #["x", "x"]),
    ("bars: no bar of several series covers another one", disjoint #[g, h] && disjoint #[g, k] &&
      disjoint #[g, .bars #["a", "b"] #[("s", #[1, 1]), ("t", #[1, 1])] (colors := #[]), h]),
    ("bars: each bar stands at the place of its category",
      match ({ panels := #[{ series := #[g, k] }] } : Figure).layout[0]? with
      | none => false
      | some l =>
        let band := l.area.width / 3
        let at_ := fun (x : Float × Float) => ((x.1 - l.area.x0) / band).floor
        (barSpans #[g, k]).map (·.map at_) == #[#[0, 1], #[1, 1, 0, 0, 2, 2]]),
    ("line: a point alone between two gaps is a dot, and a point of a longer run is not",
      dots (.line "l" #[⟨0, 1⟩, ⟨1, nan⟩, ⟨2, 3⟩, ⟨3, nan⟩, ⟨4, 5⟩, ⟨5, 6⟩]) == 2 &&
        dots (.line "l" #[⟨0, 1⟩]) == 1 && dots (.line "l" #[⟨0, 1⟩, ⟨1, 2⟩]) == 0 &&
        dots (.step "s" #[⟨0, 1⟩]) == 1 && dots (.area "a" #[⟨0, 1⟩, ⟨1, nan⟩]) == 1),
    ("line: a value before one without a place on a logarithmic axis is a dot",
      let s : Series := .line "l" #[⟨0, 1⟩, ⟨1, -3⟩, ⟨2, 10⟩, ⟨3, 100⟩]
      match ({ panels := #[{ y := { scale := .log }, series := #[s] }] } : Figure).layout[0]? with
      | none => false
      | some l => (drawSeries Style.light l s 0).size == 2),
    ("band: a triple alone between two gaps is a line from its lower to its upper value",
      let s := Series.band "b" #[0, 1, 2] #[0, nan, 0] #[1, 1, 2]
      match layoutOf s with
      | none => false
      | some l => drawnXs l s false == #[#[pxOf l 0, pxOf l 0], #[pxOf l 2, pxOf l 2]]),
    ("domain: a logarithmic axis from 0 starts at the least positive value, and is reported",
      let f := axis (0, 100) .log #[1, 3, 10, 100]
      reaches f 1 100 && kinds f == #[.badDomain]),
    ("domain: a reversed, an empty and a domain that is not finite are reported, in a sentence \
        and also when the checks are off",
      [(2, 0), (1, 1), (nan, 1), (0, 1 / 0)].all fun d =>
        let f := axis d .linear #[1, 2]
        kinds f == #[.badDomain] && f.checkMessages.size == 1 &&
          f.checkMessages.all (has · "the vertical axis cannot have its given domain")),
    ("domain: a domain that the axis can have is kept, and is not reported",
      let f := axis (-3, 7) .linear #[1, 2]
      reaches f (-3) 7 && (kinds f).isEmpty && (kinds (axis (0.5, 7) .log #[1, 2])).isEmpty),
    ("domain: a domain across for bars is reported",
      kinds { panels := #[{ x := { domain := some (0, 1) }, series := #[g] }] } == #[.badDomain])]

/-- The checks of the canvas. -/
def canvas : Array (String × Bool) :=
  let g : Shape := .group #[.path (rect 0 0 10 10) (some (.solid ⟨255, 0, 0, 255⟩))]
    (Affine.translate 5 5) 0.5 (some (rect 0 0 5 5))
  let svg := g.toSvg 20 20 "sans-serif"
  let grad : Shape := .path (rect 0 0 10 10)
    (some (.paint (.linear ⟨0, 0⟩ ⟨10, 0⟩ #[⟨0, ⟨255, 0, 0, 255⟩⟩, ⟨1, ⟨0, 0, 255, 255⟩⟩])))
  #[("canvas: transformations are applied to the geometry",
      has svg "M5 5 L15 5" && !has svg "transform"),
    ("canvas: clips become clip paths with numbered ids",
      has svg "clipPath id=\"c0\"" && has svg "clip-path=\"url(#c0)\""),
    ("canvas: opacity on the group", has svg "opacity=\"0.5\""),
    ("canvas: gradients are defined once and referenced",
      has (grad.toSvg 10 10 "x") "linearGradient id=\"p0\""),
    ("canvas: the image has the drawing", ((g.toImage 20 20 TextEngine.lettering).getpixel 7 7).r
      > 100),
    ("canvas: text as SVG text or as shapes",
      has ((Shape.text "Hi" ⟨1, 10⟩ 10 ⟨0, 0, 0, 255⟩).toSvg 20 20 "serif") "<text")]

/-- The checks of the animation model. -/
def animation : Array (String × Bool) :=
  let a := Animations.wave
  let svg := a.toSvg
  let dots := fun (t : Float) => Shape.group
    ((List.range (1 + (t * 4).toUInt64.toNat)).toArray.map fun i =>
      .path (circle ⟨5 + 8 * i.toFloat, 15⟩ 3) (some (.solid ⟨0, 0, 0, 255⟩)))
  let sw : Animation :=
    { width := 40, height := 30, fps := 4, duration := 1, frame := dots,
      text := TextEngine.lettering }
  #[("animation: frame count from duration and rate", a.frameCount == 60),
    ("animation: same-shaped frames are interpolated", has svg "calcMode=\"linear\"" &&
      !has svg "attributeName=\"visibility\""),
    ("animation: changing shapes switch frames", has sw.toSvg "attributeName=\"visibility\""),
    ("animation: no script", !has svg "<script" && !has sw.toSvg "<script"),
    ("animation: the graph build interpolates opacities, every frame the same shape",
      let gb := (Animations.graphBuild).toSvg
      has gb "calcMode=\"linear\"" && !has gb "attributeName=\"visibility\"" &&
        has gb "attributeName=\"opacity\""),
    ("animation: a poster for reduced motion",
      has svg "prefers-reduced-motion: reduce" && has svg "class=\"pilean-motion-poster\""),
    ("animation: GIF and APNG decode to every frame",
      match sw.toGif, sw.toApng with
      | .ok g, .ok p => match Anim.readGif g, Anim.readApng p with
        | .ok fg, .ok fp => fg.frames.size == 4 && fp.frames.size == 4
        | _, _ => false
      | _, _ => false),
    ("animation: deterministic", sw.toSvg == sw.toSvg && sw.toGif.toOption == sw.toGif.toOption)]

/-- True if values ascend strictly and lie in `[lo, hi]` (up to a relative 1e-9). -/
def ordered (vs : Array Float) (lo hi : Float) : Bool :=
  let eps := 1e-9 * max 1 (max lo.abs hi.abs)
  vs.all (fun v => v ≥ min lo hi - eps && v ≤ max lo hi + eps) &&
    (List.range (vs.size - 1)).all fun i => (vs[i]?.getD 0) < (vs[i + 1]?.getD 0)

/-- On every axis of every gallery figure, the ticks ascend strictly and lie in the axis's
range. -/
def galleryTicks : Array (String × Bool) :=
  gallery.map fun (name, fig) =>
    (s!"ticks of {name}: ascending, inside the axes",
      fig.layout.all fun l => ordered l.sx.major l.sx.lo l.sx.hi &&
        ordered l.sy.major l.sy.lo l.sy.hi && ordered l.sy.minor l.sy.lo l.sy.hi)

/-- Times a 120-frame animation (the travelling wave, 640 × 360, four seconds at 30 frames a
second) in each format: animated SVG, APNG and GIF, and drawing the frames alone; prints the
times and sizes with the load average. -/
def animBench : IO Unit := do
  let a : Animation := { Animations.wave with duration := 4 }
  let load ← try (IO.Process.output { cmd := "sysctl", args := #["-n", "vm.loadavg"] })
    catch _ => pure { exitCode := 1, stdout := "", stderr := "" }
  let t0 ← IO.monoNanosNow
  let frames : FrameSeq ← IO.lazyPure fun _ => a.frameSeq
  let t1 ← IO.monoNanosNow
  let svg : String ← IO.lazyPure fun _ => a.toSvg
  let t2 ← IO.monoNanosNow
  let apng ← IO.lazyPure fun _ => frames.toApng
  let t3 ← IO.monoNanosNow
  let gif ← IO.lazyPure fun _ => frames.toGif
  let t4 ← IO.monoNanosNow
  let ms := fun (a b : Nat) => (b - a) / 1000000
  let (tf, ts, ta, tg) := (ms t0 t1, ms t1 t2, ms t2 t3, ms t3 t4)
  IO.println s!"{a.frameCount} frames of {a.width} × {a.height} (load {load.stdout.trimAscii}):"
  IO.println s!"  draw the frames {tf} ms; SVG {ts} ms, {svg.utf8ByteSize} bytes"
  IO.println s!"  APNG encode {ta} ms, {(apng.toOption.map ByteArray.size).getD 0} bytes"
  IO.println s!"  GIF encode {tg} ms, {(gif.toOption.map ByteArray.size).getD 0} bytes"

/-- All the checks. -/
def checks : Array (String × Bool) :=
  scales ++ sampler ++ figures ++ gaps ++ awkward ++ canvas ++ animation ++ galleryTicks

end PILeanTest.Plots
