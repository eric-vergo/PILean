/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import PILean.Plot.Figure

/-!
# Labeling checks of plots

Some plots are not readable: a reader must ask what their axes or their curves are. These plots are
reported as a list of problems, one panel at a time. This is in the manner of the layout checks of
plane figures (`PILean.Plane.Check`):

* `noXLabel`, `noYLabel`: the panel's horizontal or vertical axis has no label (`Axis.label`).
* `unnamedSeries`: the panel has two or more series, and not every one of them is named. Each group
  of a bar series counts as one series. A series is named in one of two ways:

  * by the legend. A figure's legend is drawn, and lists a series by its label, when the figure has
    more than one labeled series.
  * by a direct label in the panel: an annotation `text` or `point` whose text is the series' label.

* `darkThemeClash`: a page that shows the plot inline in its dark theme restyles each color by its
  light value. It uses `Style.darkColourPairs`, with the first pairing of a light color kept. Thus a
  fixed color equal to a color of the style comes out as that color's dark twin. A fixed color is a
  series', a bar group's or a band's `color`. The same occurs for the fixed colors of plane figures
  (`PILean.Plane.Check`). A style has a dark twin only when its colors are the default light ones.
  Each of their light values has one dark twin, so a plot's own colors do not clash.

* `beyondAxis`: a finite value of the panel's data, or an end of a fixed domain, lies beyond
  `maxAxisMagnitude`. The axis is clamped there, so that its ticks are finite, and such data is not
  drawn where it lies.

* `baseOffAxis`: an axis is logarithmic, and a part of a series starts at or below zero, which has
  no place on the axis, so this part is not drawn. On the vertical axis these are bars (in a stacked
  chart, the lowest bar of each stack), the bars of a histogram, the region of an area whose base is
  not positive, a band where one of its two edges is not positive, and a point whose error bar ends
  at or below zero. On the horizontal axis it is the bar of a bin that starts at or below zero, and
  the graph of a function whose interval starts there, unless the axis has a given domain.

* `badDomain`: an axis cannot have its given domain (`Axis.domain`) as it is given, and has another
  one: the domain is not finite, does not go from a lower to a higher value, or starts at or below
  zero on a logarithmic axis; or the axis has the categories of bars.

* `sharedAxis`: the panels are to share an axis (`Figure.shareX`, `Figure.shareY`), and they give
  different domains or kinds of axis, or equal units put their ticks out of line
  (`Figure.sharingFault?`). Each panel then has its own axis with tick labels.

A panel that is bare on purpose (`Panel.bare`) is not checked for labels. A figure's `checks` level
(`CheckLevel`) says what occurs to the problems, as for plane figures. They are reported (`warn`,
the default), stop its rendering (`fail`) or are not looked for (`ignore`). A clamped axis is never
silent. Neither is a part that has no place on a logarithmic axis, a domain that an axis cannot
have, or an axis that the panels cannot share: the level `ignore` reports `beyondAxis`,
`baseOffAxis`, `badDomain` and `sharedAxis` too (`Figure.checkMessages`).

## Main definitions

* `ProblemKind`, `Problem`, `Panel.seriesNames`, `Panel.fixedColours`, `Figure.problems`,
  `Figure.checkMessages`.
-/

namespace PILean.Plot

/-- The kinds of problem (see the module docstring). -/
inductive ProblemKind where
  /-- The horizontal axis has no label. -/
  | noXLabel
  /-- The vertical axis has no label. -/
  | noYLabel
  /-- Several series, not all of them named. -/
  | unnamedSeries
  /-- A color comes out other than its dark twin's in the dark theme of a page that shows
  the plot inline. -/
  | darkThemeClash
  /-- Finite data or a fixed domain lies beyond `maxAxisMagnitude`, where the axis is clamped. -/
  | beyondAxis
  /-- A part of a series that starts at or below zero on a logarithmic axis. -/
  | baseOffAxis
  /-- A given domain (`Axis.domain`) that the axis cannot have as it is given: it is not finite, it
  does not go from a lower to a higher value, it starts at or below zero on a logarithmic axis, or
  the axis has categories. -/
  | badDomain
  /-- An axis that the panels are to share but whose domains, kinds or tick positions differ. -/
  | sharedAxis
  deriving BEq, Inhabited, Repr

/-- A problem: its kind, the panel's position in `Figure.panels` and a message. -/
structure Problem where
  /-- The kind. -/
  kind : ProblemKind
  /-- The panel, by position. -/
  panel : Nat
  /-- What is wrong, in words. -/
  message : String
  deriving Inhabited, Repr

/-- The names of a panel's series as a legend lists them: one for each series, and one for each
group of a bar series. The name is empty for a series without a label. -/
def Panel.seriesNames (p : Panel) : Array String :=
  p.series.flatMap fun s => match s with
    | .bars _ groups .. => groups.map (·.1)
    | .line l .. | .scatter l .. | .step l .. | .area l .. | .band l .. | .histogram l ..
    | .function l .. | .errorBars l .. => #[l]

/-- The texts of a panel's direct labels: its `text` and `point` annotations. -/
def Panel.directLabels (p : Panel) : Array String :=
  p.notes.filterMap fun a => match a with
    | .text _ s _ | .point _ s => some s
    | _ => none

/-- The colors a panel's series and bands fix (`color`, a bar series' `colors`), in order. -/
def Panel.fixedColours (p : Panel) : Array Rgba :=
  (p.series.flatMap fun s => match s with
    | .bars _ _ _ cs => cs
    | .line _ _ c .. | .scatter _ _ c .. | .step _ _ c .. | .area _ _ _ c | .band _ _ _ _ _ c
    | .histogram _ _ _ _ c | .function _ _ _ _ c .. | .errorBars _ _ _ c => c.toArray) ++
  p.notes.flatMap fun a => match a with
    | .hband _ _ _ c | .vband _ _ _ c => c.toArray
    | _ => #[]

/-- How a panel is named in a message: its title, or its position. -/
def Panel.name (p : Panel) (i : Nat) : String :=
  if p.title.isEmpty then s!"panel {i}" else s!"panel {i} (“{p.title}”)"

/-- True if an interval reaches beyond `maxAxisMagnitude` on either side. -/
def beyondAxis : Option (Float × Float) → Bool
  | some (lo, hi) => lo.abs > maxAxisMagnitude || hi.abs > maxAxisMagnitude
  | none => false

/-- The axes of a panel that are clamped (`beyondAxis`): its data's extents (`Panel.extents`,
`Panel.yExtent`) and its fixed domains, as `horizontal` and `vertical`. A domain that is not finite
is not one of these: the axis has another one (`Axis.badDomain?`). -/
def Panel.clampedAxes (p : Panel) : List String :=
  let (ex, _) := p.extents
  let ey := p.yExtent (ex.getD (0, 1))
  let given := fun (a : Axis) => a.domain.filter fun d => d.1.isFinite && d.2.isFinite
  (if beyondAxis ex || beyondAxis (given p.x) then ["horizontal"] else []) ++
    (if beyondAxis ey || beyondAxis (given p.y) then ["vertical"] else [])

/-- The problems `beyondAxis` of a figure: one for each panel with a clamped axis. -/
def Figure.clampProblems (fig : Figure) : Array Problem := Id.run do
  let mut out : Array Problem := #[]
  for h : i in [0:fig.panels.size] do
    let p := fig.panels[i]
    let axes := p.clampedAxes
    unless axes.isEmpty do
      out := out.push ⟨.beyondAxis, i, s!"{p.name i}: data or a fixed domain lies beyond ±1e300 \
        (maxAxisMagnitude) on the {" and ".intercalate axes} axis; the axis stops there and such \
        data is not drawn where it lies"⟩
  return out

/-- What a series has below a logarithmic vertical axis, so that a part of the series is not drawn:
the base of its bars (0) or of its region, one of the two curves of a band where the other one is
positive, or an end of the error bar of a positive value. In a stacked bar chart, only the lowest
bar of a stack stands on 0. -/
def Series.belowLogAxis? : Series → Option String
  | .bars cats groups stacked _ =>
    if groups.any fun g => (g.2.extract 0 cats.size).any fun v => v.isFinite && v != 0 then
      some (if stacked then "the lowest bar of a stack starts at 0" else "bars start at 0")
    else none
  | .histogram _ vs .. =>
    if vs.any Float.isFinite then some "the bars of a histogram start at 0" else none
  | .area _ ps base _ =>
    if !ps.isEmpty && base ≤ 0 then some "an area has a base that is not positive" else none
  | .band _ xs lo hi .. =>
    if (xs.zip (lo.zip hi)).any fun (x, a, b) =>
        x.isFinite && a.isFinite && b.isFinite && decide (a > 0) != decide (b > 0) then
      some "a band has an edge that is not positive" else none
  | .errorBars _ ps err _ =>
    if (ps.zip err).any fun (p, dl, dh) => p.isFinite && dl.isFinite && dh.isFinite &&
        p.y > 0 && (p.y - dl ≤ 0 || p.y + dh ≤ 0) then
      some "an error bar has an end that is not positive" else none
  | _ => none

/-- True if a bar of a histogram is not drawn on a logarithmic horizontal axis, because its bin
starts at or below zero and ends above it. -/
def Series.binBelowLogAxis : Series → Bool
  | .histogram _ vs bins .. => (histogramBins vs bins).any fun (a, b, k) => k != 0 && a ≤ 0 && b > 0
  | _ => false

/-- The problems `baseOffAxis` of a figure: one for each series of a panel with a logarithmic
vertical axis and a part below it (`Series.belowLogAxis?`), and one for each histogram with such a
bin on a logarithmic horizontal axis (`Series.binBelowLogAxis`) and for each function whose interval
starts at or below zero there, when the axis has no given domain (`Series.fromBelowZero`). -/
def Figure.baseProblems (fig : Figure) : Array Problem := Id.run do
  let mut out : Array Problem := #[]
  for h : i in [0:fig.panels.size] do
    let p := fig.panels[i]
    for s in p.series do
      if p.y.scale == .log then
        if let some what := s.belowLogAxis? then
          out := out.push ⟨.baseOffAxis, i, s!"{p.name i}: {what}, which has no place on the \
            logarithmic vertical axis, so this part is not drawn; use a linear axis, or data and a \
            base that are positive"⟩
      if p.x.scale == .log && s.binBelowLogAxis then
        out := out.push ⟨.baseOffAxis, i, s!"{p.name i}: a bin of a histogram starts at or below \
          0, which has no place on the logarithmic horizontal axis, so its bar is not drawn; use a \
          linear axis, or more bins"⟩
      if p.x.scale == .log && p.x.domain.isNone && s.fromBelowZero then
        out := out.push ⟨.baseOffAxis, i, s!"{p.name i}: the interval of a function starts at or \
          below 0, which has no place on the logarithmic horizontal axis, so its graph starts at \
          the start of the axis; use a linear axis, an interval above 0, or a given domain"⟩
  return out

/-- Why the axis `a` cannot have its given domain, and what it has instead; `categories` is true for
an axis with the categories of bars. -/
def Axis.badDomain? (a : Axis) (categories : Bool := false) : Option String :=
  a.domain.bind fun (lo, hi) =>
    let num (x : Float) : String :=
      if !x.isFinite then toString x
      else if x != 0 && (x.abs < 1e-5 || x.abs > 1e9) then eNotation x
      else fmtNum x 6
    let given := s!"its given domain ({num lo}, {num hi})"
    if categories then
      some s!"has the categories of bars, so {given} is not used"
    else if !lo.isFinite || !hi.isFinite then
      some s!"cannot have {given}, which is not finite; it has another one"
    else if hi ≤ lo then
      some s!"cannot have {given}: a domain goes from a lower to a higher value; it has another one"
    else if a.scale == .log && lo ≤ 0 then
      some s!"cannot have {given}: a logarithmic axis starts above 0; it starts at the least \
        positive value of the data, or a tenth of its end"
    else none

/-- The problems `badDomain` of a figure: one for each axis that cannot have its given domain. -/
def Figure.domainProblems (fig : Figure) : Array Problem := Id.run do
  let mut out : Array Problem := #[]
  for h : i in [0:fig.panels.size] do
    let p := fig.panels[i]
    if let some why := p.x.badDomain? (!p.categories.isEmpty) then
      out := out.push ⟨.badDomain, i, s!"{p.name i}: the horizontal axis {why}"⟩
    if let some why := p.y.badDomain? then
      out := out.push ⟨.badDomain, i, s!"{p.name i}: the vertical axis {why}"⟩
  return out

/-- The problems `sharedAxis` of a figure: one for each axis that the panels are to share and cannot
(`Figure.sharingFault?`), at the first panel that differs from one before it. -/
def Figure.sharingProblems (fig : Figure) : Array Problem :=
  #[(fig.shareX, true, "horizontal"), (fig.shareY, false, "vertical")].filterMap
    fun (share, horizontal, axis) =>
      if !share then none
      else (fig.sharingFault? horizontal).map fun (i, what) =>
        let name := ((fig.panels[i]?).map (·.name i)).getD ""
        ⟨.sharedAxis, i, s!"{name}: the panels are to share the {axis} axis and give {what}, so \
          each panel has its own axis with its own tick labels"⟩

/-- The problems of a figure that no level of checks makes silent: its clamped axes
(`Figure.clampProblems`), the parts that have no place on a logarithmic axis
(`Figure.baseProblems`), the domains that an axis cannot have (`Figure.domainProblems`), and the
axes that its panels cannot share (`Figure.sharingProblems`). -/
def Figure.dataProblems (fig : Figure) : Array Problem :=
  fig.clampProblems ++ fig.baseProblems ++ fig.domainProblems ++ fig.sharingProblems

/-- The labeling problems of a figure (see the module docstring), then those of its data and its
axes (`Figure.dataProblems`). -/
def Figure.problems (fig : Figure) : Array Problem := Id.run do
  let mut out : Array Problem := #[]
  let legend := fig.showsLegend
  for h : i in [0:fig.panels.size] do
    let p := fig.panels[i]
    if p.bare then continue
    if p.x.label.isEmpty then
      out := out.push ⟨.noXLabel, i, s!"{p.name i}: the horizontal axis has no label \
        (Axis.label; Panel.bare for a panel bare on purpose)"⟩
    if p.y.label.isEmpty then
      out := out.push ⟨.noYLabel, i, s!"{p.name i}: the vertical axis has no label \
        (Axis.label; Panel.bare for a panel bare on purpose)"⟩
    let names := p.seriesNames
    let named := legend && names.all (!·.isEmpty)
    let direct := names.all fun n => !n.isEmpty && p.directLabels.contains n
    if names.size ≥ 2 && !named && !direct then
      out := out.push ⟨.unnamedSeries, i, s!"{p.name i}: {names.size} series, which neither \
        the legend nor direct labels with their labels name (Figure.legend, Annotation.text)"⟩
  -- colours the dark theme of an inline picture would restyle wrongly
  let pairs := fig.style.darkColourPairs
  for h : i in [0:fig.panels.size] do
    for c in fig.panels[i].fixedColours do
      if let some (_, shown) := pairs.find? (·.1 == c.rgbHex) then
        if shown != c.rgbHex then
          out := out.push ⟨.darkThemeClash, i, s!"{fig.panels[i].name i}: the fixed color \
            {c.rgbHex} equals a color of the style and comes out {shown} in the dark theme of \
            an inline picture; choose a color the style does not have"⟩
  return out ++ fig.dataProblems

/-- The messages of the figure's problems. Under the `checks` level `ignore`, only those of its data
and its axes (`Figure.dataProblems`), so that these are never silent. -/
def Figure.checkMessages (fig : Figure) : Array String :=
  if fig.checks == .ignore then fig.dataProblems.map (·.message)
  else fig.problems.map (·.message)

end PILean.Plot
