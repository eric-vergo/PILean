/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import PILean.Trust.Motion

/-!
# Samples for a publication review

Check a rendered canvas at a measured display width. The comparison removes one path or
text at a time from the original tree. It preserves the layout, clipping, group opacity,
text engine and color space. A solid page background is context.
In a plane figure the background ring of a point stays with the point. A clipped
plot may intentionally continue beyond an axis. Its marks still need visible ink inside it.

A report is evidence about this raster only. It does not establish a theorem, the meaning
of a label, the bytes of a file, the browser's layout or visibility between samples.
-/

namespace PILeanTest.Publication

open PILean PILean.Canvas PILean.Picture

/-- A single named drawing, before browser scaling. -/
structure Frame where
  /-- Rendition and time, or a static figure name. -/
  name : String
  /-- Canvas geometry and ink. -/
  shape : Shape
  /-- Unscaled width. -/
  width : Float
  /-- Unscaled height. -/
  height : Float
  /-- Background that surrounds the drawing. -/
  background : Rgba
  /-- Raster text engine. -/
  engine : TextEngine
  /-- Color space of the source renderer. -/
  space : Raster.Space
  /-- Findings from the source figure. -/
  problems : Array String := #[]

/-- The measurements and all refusals for one frame at one display size. -/
structure Report where
  /-- The frame's name. -/
  name : String
  /-- Measured width in pixels. -/
  width : Float
  /-- One sample per required path or text, including a point with its ring as one mark. -/
  marks : Array (String × Visibility.Evidence) := #[]
  /-- Missing evidence, layout problems or failed measurements. -/
  problems : Array String := #[]
  /-- Emitted data shapes by panel and series, excluding the legend. -/
  series : Array (String × Nat) := #[]
  /-- Measurements for contextual plot gridlines, separate from the axes and data. -/
  grid : Array (String × Visibility.Evidence) := #[]
  /-- Gridlines with measurable ink in isolation but insufficient contribution in context. -/
  obscuredGrid : Array String := #[]
  /-- Empty plain or point nodes that supply a location only. -/
  anchors : Array String := #[]
  deriving Repr

/-- The comparison tree of a shape. The indices are in document order. -/
private structure Parts where
  ink : Array (String × Bool × Option Box) := #[]
  problems : Array String := #[]
  select : (Nat → Bool) → Shape := fun _ => .group #[]

/-- The ink bounds of the glyphs under the placement used by `Canvas.renderAt`. -/
private def textBox (e : TextEngine) (m : Affine) (s : String) (p : Point) (size : Float)
    (anchor : Svg.Anchor) (weight rot : Float) : Option Box :=
  let q := m.apply p
  let sz := size * m.maxScale
  let dx := anchorOffset anchor (e.width s sz weight)
  let place := ((Affine.translate q.x q.y).comp (Affine.rotate rot)).comp (Affine.translate dx 0)
  let g := e.shape s sz weight
  let ink : Array Shape := #[.path g.fill,
    .path g.strokes none (some { ink := ⟨0, 0, 0, 255⟩, width := g.strokeWidth })]
  Impl.shapeBox (.group ink place)

/-- The single selectable leaf at index `i`, with its unclipped bounds. -/
private def leaf (i : Nat) (name : String) (sh : Shape) (b : Option Box)
    (w h : Float) (intentionalClip : Bool) : Parts :=
  let id := s!"{i} {name}"
  let problems := match b with
    | none => #[s!"{id} has no measurable ink"]
    | some r =>
      if !intentionalClip && (r.x0 < -0.5 || r.y0 < -0.5 || r.x1 > w + 0.5 || r.y1 > h + 0.5) then
        #[s!"{id} leaves the page"]
      else #[]
  { ink := #[(id, true, b)], problems
    select := fun keep => if keep i then sh else .group #[] }

/-- A point with a halo has two paths, identified by position and both exact outlines.
No other pair may be treated as one mark, even if it has the same color. -/
private abbrev Pairs := Array (Option (Outline × Outline))

/-- One entry per output mark, with both outlines only for a declared marker halo. -/
private def entries (l : Plane.Leaf) (cs : Array Shape) : Pairs :=
  match l.geom, cs with
  | .point _, #[.path a .., .path b ..] =>
    if l.look.halo then #[some (a, b)] else #[none, none]
  | _, _ => Array.replicate cs.size none

/-- Follow the painter's order and transformations of the baker. A marker's coordinates
can change during a morph, so use the exact outlines for this instant. -/
private def livePairs (p : Plane.MotionPlan) (t : Float) : Pairs :=
  p.runs.flatMap fun run => run.flatMap fun sub => sub.flatMap fun i =>
    let layer := p.layers.getD i default
    let base := layer.version.items.getD 0 default
    base.leaves.zipIdx.flatMap fun (l, j) =>
      match p.leafShapes layer t j l with
      | #[.group cs ..] => entries l cs
      | _ => #[]

/-- Reserve a slot for each title, in the order of the panel report. -/
private def titleSlots (r : Plane.MotionPanelsReport) : Pairs :=
  Array.replicate (r.figure.panels.filter (!·.title.isEmpty)).size none

/-- Exact marker pairs of the panel key, in its own page environment. -/
private def stillPairs (r : Plane.MotionPanelsReport) (k : Nat) : Pairs :=
  titleSlots r ++ r.panels.flatMap fun pr =>
    (pr.keys.figure k).leaves.flatMap fun l => entries l (Plane.drawGeom pr.env l.look l.geom)

/-- Select leaves while keeping all ancestor transforms and compositing groups. -/
private def parts (pairs : Pairs) (f : Frame) (w h : Float) (plot : Bool) :
    Nat → Nat → String → Affine → Bool → Float → Shape → Parts
  | 0, _, _, _, _, _, _ => { problems := #["group depth exceeds the renderer limit"] }
  | fuel + 1, i, name, m, clip, alpha, .tagged info c =>
    parts pairs f w h plot fuel i (name ++ " " ++ info.title ++ " " ++ info.id) m clip alpha c
  | fuel + 1, i, name, m, clip, alpha, .group cs t op cp rule => Id.run do
    if !op.isFinite || op < 0 || op > 1 then
      return { problems := #[s!"{name} has invalid opacity"] }
    let mut out : Parts := {}
    let mut children := #[]
    if cp.isSome && !plot then
      out := { out with problems := #[s!"{name} has a clip that needs review"] }
    let mut skip := false
    let u := m.comp t
    for (c, j) in cs.zipIdx do
      if skip then
        skip := false
        continue
      let k := i + out.ink.size
      let mut pair := none
      if let some (a, b) := pairs[k]?.join then
        if let .path x .. := c then
          if let some y@(Shape.path z ..) := cs[j + 1]? then
            if a == x && b == z then
              let sh := Shape.group #[c, y]
              pair := some (leaf k name sh (Impl.shapeBox (.group #[sh] u)) w h false)
              skip := true
      let r := match pair with
        | some mark => mark
        | none => parts pairs f w h plot fuel k name u (clip || cp.isSome) (alpha * op) c
      children := children.push r.select
      out := { out with ink := out.ink ++ r.ink, problems := out.problems ++ r.problems }
    return { out with select := fun keep => .group (children.map (· keep)) t op cp rule }
  | _, i, name, m, clip, _, sh@(.path ..) =>
    let b := Impl.shapeBox (.group #[sh] m)
    leaf i name sh b w h (plot && clip)
  | _, i, name, m, _, alpha, sh@(.text s p size ink a weight rot) => Id.run do
    let b := textBox f.engine m s p size a weight rot
    let r := leaf i (name ++ " " ++ s) sh b w h false
    let mut ps := r.problems
    if size * m.maxScale < 9 then ps := ps.push s!"{i} text {s} is smaller than 9 pixels"
    let c := { ink with a := (ink.a.toFloat * alpha).round.toUInt8 }
    let shown := match f.space with
      | .srgb => Plane.srgbOver c f.background
      | .linear => c.over f.background
    if contrast shown f.background < 4.5 then
      ps := ps.push s!"{i} text {s} has low contrast with the page"
    return { r with problems := ps }

/-- Remove only the renderer's first full-page rectangle. Preserve all data paths, even
another path of the page color. -/
private def body (f : Frame) : Shape := Id.run do
  let sh := match f.shape with | .tagged _ c => c | c => c
  let .group cs t op cp rule := sh | return sh
  let some (Shape.path p (some (Fill.solid bg)) none opacity _) := cs[0]? | return sh
  unless opacity == 1 && bg == f.background && t == Affine.id && op == 1 && cp.isNone do return sh
  let some b := p.bounds | return sh
  unless p == rect 0 0 b.width b.height && (f.width - b.width).abs ≤ 0.5 &&
      (f.height - b.height).abs ≤ 0.5 do return sh
  return .group (cs.extract 1) t op cp rule

/-- Keep each marker and its background ring together. Retain even a leaf that draws
nothing so that it cannot silently disappear from the comparisons. -/
private def planeParts (g : Plane.Figure) (f : Frame) (w h : Float) (t : Affine) :
    Parts := Id.run do
  let e := g.env
  let mut out : Parts := {}
  let mut children := #[]
  for l in g.leaves do
    let cs := Plane.drawGeom e l.look l.geom
    let name := l.info.title
    let i := out.ink.size
    -- The frame truncates infinite lines and rays by construction. Keep separate
    -- arrowheads under the ordinary bounds check.
    let clipped := match l.geom with
      | .line .. => true
      | .ray .. => !l.look.arrowHead
      | _ => false
    let part :=
      if cs.isEmpty || clipped || l.geom matches .point _ then
        let sh := Shape.group cs
        leaf i name sh (Impl.shapeBox (.group #[sh] t)) w h clipped
      else parts #[] f w h false 256 i name t false 1 (.group cs)
    children := children.push part.select
    out := { out with ink := out.ink ++ part.ink, problems := out.problems ++ part.problems }
  return { out with select := fun keep => .group (children.map (· keep)) }

/-- Collect every sample with its mark identity and preserve all refusals. -/
private def collect (d : Drawing) (bad : Report) (bg : Rgba) (engine : TextEngine)
    (space : Raster.Space) (gridSlots : Array Nat := #[]) : Report := Id.run do
  let mut ps := bad.problems
  match d.evidence bg 1 engine space with
  | .error why => return { bad with problems := ps.push why }
  | .ok es =>
    let mut marks := #[]
    let mut grid := #[]
    let mut obscuredGrid := #[]
    for ((id, e), i) in es.zipIdx do
      match e with
      | none =>
        unless bad.anchors.contains id do ps := ps.push s!"{id} had no sample"
      | some v =>
        if gridSlots.contains i then
          grid := grid.push (id, v)
          if v.alone ≥ Visibility.minPixels && v.total ≥ Visibility.minSignal then
            unless Drawing.sufficient v do obscuredGrid := obscuredGrid.push id
            continue
        else marks := marks.push (id, v)
        unless Drawing.sufficient v do
          ps := ps.push s!"{id}: {v.left} pixels vs {v.alone}, luma {v.retained} of \
            {v.total}, {v.dominant} dominant pixels"
    return { bad with marks, grid, obscuredGrid, problems := ps }

/-- Compare a frame at one measured width. An unsupported, blank or oversized frame fails. -/
private def inspect (f : Frame) (width : Float) (plot : Bool)
    (g : Option Plane.Figure := none) (pairs : Option Pairs := none)
    (gridSlots : Array Nat := #[]) : Report := Id.run do
  let k := width / f.width
  let height := f.height * k
  let bad : Report := { name := f.name, width, problems := f.problems }
  if !k.isFinite || k ≤ 0 || !height.isFinite || height ≤ 0 ||
      width.ceil * height.ceil > Visibility.maxPixels.toFloat then
    return { bad with problems := bad.problems.push "invalid or oversized display" }
  if let .error why := Visibility.checkShape f.shape then
    return { bad with problems := bad.problems.push why }
  let t := Affine.scale k k
  let p := match g with
    | some fig => planeParts fig f width height t
    | none => parts (pairs.getD #[]) f width height plot 256 0 "" t false 1 (body f)
  let d : Drawing := { width, height, markInk := p.ink
                       select := fun keep => .group #[p.select keep] t }
  let mut ps := f.problems ++ p.problems ++ Canvas.textProblems f.engine #[f.shape]
  if let some plan := pairs then
    if p.ink.size != plan.size then ps := ps.push "mark order differs from the motion plan"
  if p.ink.isEmpty then ps := ps.push "no marks to check"
  return collect d { bad with problems := ps } f.background f.engine f.space gridSlots

/-- Review a picture at a measured display width. The audit handles the kernel reconstruction
and high resolution separately. Here each label must also reach the display size threshold. -/
def picture {K : Type} [Scalar K] [Approx K] (pic : Picture K) (th : Theme)
    (width : Float) : Report := Id.run do
  let d := pic.drawing { theme := th }
  let mut ps := (d.errors ++ d.inkProblems ++ d.warnings).toArray
  let some view := d.atWidth? width |
    return { name := "picture", width, problems := ps.push "invalid display width" }
  if !d.errors.isEmpty then return { name := "picture", width, problems := ps }
  let cx : Impl.Cx := { th, engine := TextEngine.tex, m := default }
  if view.markInk.size > 4096 then
    return { name := "picture", width, problems := ps.push "more than 4096 comparisons" }
  let ms := pic.marks default
  let mut anchors := #[]
  for (id, drawn, _) in view.markInk do
    if drawn then continue
    -- An ambiguous name must never excuse another mark without a sample.
    if let [sourceMark] := ms.filter (·.id == id) then
      if let .node _ _ shape "" _ := sourceMark.shape then
        if shape == .plain || shape == .point then anchors := anchors.push id
  for (text, size, _) in Impl.markTexts cx ms do
    if size * view.toCanvas.maxScale < 9 then
      ps := ps.push s!"text {repr text} is smaller than 9 pixels"
  return collect view { name := "picture", width, anchors, problems := ps } th.page
    TextEngine.lettering .linear

/-- Review a rendered frame. Each clip requires separate review. -/
def Frame.review (f : Frame) (width : Float) : Report := inspect f width false

/-- Review the plane figure at its resolved layout, including problems at any check level. -/
def plane (fig : Plane.Figure) (width : Float) : Report :=
  let g := fig.autoPlaced
  let f : Frame := ⟨"plane", g.draw, g.frame.width.round, g.frame.height.round,
    g.style.background, g.style.text, .srgb, fig.problems.map (·.message)⟩
  inspect f width false (some g)

/-- The number of the points of a line that stand alone between two gaps, each drawn as a dot. -/
private def lonePoints (l : Plot.PanelLayout) (ps : Array Point) : Nat :=
  (Plot.singles (ps.toList.map l.pos) []).length

/-- Finite vertices must survive projection, and belong to a drawn run or be a dot. Nonfinite
coordinates may separate runs. A marked line shows each point by its marker. -/
private def completeLine (l : Plot.PanelLayout) (ps : Array Point) (markers := false) : Bool :=
  let count := (ps.filter Point.isFinite).size
  if markers then (ps.filterMap l.pos).size == count
  else (l.polylines ps).foldl (fun n run => n + run.size) 0 + lonePoints l ps == count

/-- Compare the data to the geometry the series projects. Check each component of
compound series so a surviving marker or middle line cannot mask missing data. -/
private def projected (l : Plot.PanelLayout) (n : Nat) : Plot.Series → Bool
  | .scatter _ ps .. => n == ps.size
  | .errorBars _ ps errs .. => ps.size == errs.size && n == 2 * ps.size
  | .line _ ps _ markers _ =>
    completeLine l ps markers &&
      n == (l.polylines ps).size +
        (if markers then (ps.filter Point.isFinite).size else lonePoints l ps)
  | .step _ ps _ at_ =>
    let steps := Plot.stepPoints ps at_
    completeLine l ps && completeLine l steps &&
      n == (l.polylines steps).size + lonePoints l steps
  | .area _ ps base _ =>
    completeLine l ps &&
      n == (l.polylines ps).size * (if base.isFinite then 2 else 1) + lonePoints l ps
  | .band _ xs lo hi mid _ =>
    let regions := l.bandRegions xs lo hi
    let lone := (Plot.singles (l.bandPlaces xs lo hi) []).length
    let triples := (xs.zip (lo.zip hi)).filter fun (x, a, b) =>
      x.isFinite && a.isFinite && b.isFinite
    let middle := (xs.zip (mid.getD #[])).map fun (x, y) => (⟨x, y⟩ : Point)
    xs.size == lo.size && xs.size == hi.size && !mid.any (·.size != xs.size) &&
      !triples.isEmpty &&
      regions.foldl (fun k r => k + r.size) 0 + 2 * lone == 2 * triples.size &&
      completeLine l middle && (mid.isNone || n > regions.size + lone) &&
      n == regions.size + lone + (l.polylines middle).size + lonePoints l middle
  | .histogram _ vs bins .. =>
    let buckets := Plot.histogramBins vs bins
    buckets.foldl (fun k b => k + b.2.2) 0 == vs.size && n == (buckets.filter (·.2.2 > 0)).size
  | .bars cats groups .. =>
    cats == l.categories && groups.all fun (_, vs) => vs.all Float.isFinite
  | .function _ _ x y .. => x.isFinite && y.isFinite && x < y && n > 0

/-- Compare each annotation separately, including its label and any non-text geometry.
A repeated label elsewhere on the page cannot supply the evidence. -/
private def noteProblems (st : Style) (panel : Nat) (p : Plot.Panel)
    (l : Plot.PanelLayout) : Array String := Id.run do
  let mut ps := #[]
  for (note, i) in p.notes.zipIdx do
    let one := { p with notes := #[note] }
    let shapes := Plot.drawBands st l one ++ Plot.drawNotes st l one
    let (paths, label) : Nat × String := match note with
      | .text _ s .. => (0, s)
      | .point _ s | .hline _ s | .vline _ s | .hband _ _ s .. | .vband _ _ s .. => (1, s)
    let labels := shapes.filterMap fun sh => match sh with
      | .text s .. => some s
      | _ => none
    let expected := if label.isEmpty then #[] else #[label]
    if labels != expected || shapes.size != paths + expected.size then
      ps := ps.push s!"panel {panel} annotation {i} {repr label} was not fully drawn"
  return ps

/-- A shared axis must represent the same projected domain in both panels. -/
private def sameDomain (a b : Plot.Scale) : Bool :=
  a.kind == b.kind && a.lo == b.lo && a.hi == b.hi

/-- Count the emitted shapes of each series in its actual panel layout. A legend entry
does not count. Each bar group needs its own bars. A missing projected bar is a refusal
even if other groups have bars. -/
private def seriesCounts (fig : Plot.Figure) : Array (String × Nat) × Array String := Id.run do
  let mut counts := #[]
  let mut ps := #[]
  let layout := fig.layout
  let cols := max 1 (min fig.columns fig.panels.size)
  let legend := fig.legendEntries
  if layout.size != fig.panels.size then ps := ps.push "missing plot panel layout"
  for ((p, l), panel) in (fig.panels.zip layout).zipIdx do
    let mut idx := 0
    ps := ps ++ noteProblems fig.style panel p l
    if !l.xLabels then
      let bottom := panel + ((layout.size - 1 - panel) / cols) * cols
      let shared := fig.panels[bottom]!
      if p.categories != shared.categories || !sameDomain l.sx layout[bottom]!.sx ||
          (!p.x.label.isEmpty && p.x.label != shared.x.label) then
        ps := ps.push s!"panel {panel} has different shared horizontal labels"
    if !l.yLabels then
      let left := panel - panel % cols
      if !sameDomain l.sy layout[left]!.sy ||
          (!p.y.label.isEmpty && p.y.label != fig.panels[left]!.y.label) then
        ps := ps.push s!"panel {panel} has a different shared vertical label"
    let names := p.seriesNames
    if fig.showsLegend then
      let entries := { fig with panels := #[p] }.legendEntries
      if names.filter (!·.isEmpty) != entries.map Prod.fst || !entries.all legend.contains then
        ps := ps.push s!"panel {panel} has missing or inconsistent legend keys"
    for s in p.series do
      let n := (Plot.drawSeries fig.style l s idx).size
      if !projected l n s then
        ps := ps.push s!"panel {panel} series {idx} {names.getD idx ""} lost data in projection"
      let amounts : Array Nat := match s with
        | .bars cats groups .. => groups.map fun (_, vs) =>
          ((vs.extract 0 cats.size).filter fun (v : Float) => v.isFinite && v != 0).size
        | _ => #[n]
      if amounts.isEmpty || amounts.sum != n then
        ps := ps.push s!"panel {panel} series {idx} has missing bar data"
        idx := idx + amounts.size
        continue
      for amount in amounts do
        let name := s!"panel {panel} series {idx} {names.getD idx ""}"
        if amount == 0 then ps := ps.push s!"{name} emitted no data shapes"
        counts := counts.push (name, amount)
        idx := idx + 1
  return (counts, ps)

/-- Texts emitted at one level of a plot, in painting order. -/
private def texts (cs : Array Shape) : Array String :=
  cs.filterMap fun sh => match sh with
    | .text s .. => some s
    | _ => none

/-- Identify the text between the previous data clip and the next grid. Before
the first grid it must give the title and legend. Within each panel the categories
precede numeric ticks, and explicit axis labels, titles and notes follow them. -/
private def labelsMatch (fig : Plot.Figure) (prev : Option (Plot.Panel × Plot.PanelLayout))
    (cs : Array Shape) : Bool := Id.run do
  let actual := texts cs
  let some (p, l) := prev | do
    let title := if fig.title.isEmpty then #[] else #[fig.title]
    let legend := if fig.showsLegend then fig.legendEntries else #[]
    let swatches := legend.foldl (fun n e => n + (Plot.swatchShapes fig.style 0 0 e).size) 0
    return actual == title ++ legend.map Prod.fst && cs.size == actual.size + swatches
  let cats := if l.xLabels then l.categories else #[]
  let tail := #[if l.xLabels then p.x.label else "", if l.yLabels then p.y.label else "",
    p.title, if l.hasData then "" else "No data"].filter (!·.isEmpty) ++
    texts (Plot.drawNotes fig.style l p)
  return actual.size ≥ cats.size + tail.size && actual.take cats.size == cats &&
    actual.extract (actual.size - tail.size) == tail

/-- Match the exact grid paths preceding each panel's bands and clipped data. The
renderer emits one leaf per top-level title, swatch, axis, band and note, and one per
child of the clipped group. Refuse unfamiliar structure instead of guessing indices. -/
private def grids (fig : Plot.Figure) (f : Frame) (counts : Array (String × Nat)) :
    Except String (Array Nat) := do
  let err := "plot structure differs from its panel layout"
  let .group cs .. := body f | throw err
  let layout := fig.panels.zip fig.layout
  let mut panel := 0
  let mut slots := #[]
  let mut idx := 0
  let mut prev := none
  let mut k := 0
  let mut start := 0
  for (sh, j) in cs.zipIdx do
    match sh with
    | .path .. | .text .. => k := k + 1
    | .group data _ _ (some _) _ =>
      let some (p, l) := layout[panel]? | throw err
      unless data.all (fun c => c matches .path ..) do throw err
      let stop := idx + p.seriesNames.size
      let expected := (counts.extract idx stop).foldl (fun k b => k + b.2) 0
      if data.size != expected then throw s!"panel {panel} has an unexpected data shape count"
      idx := stop
      let grid := (Plot.drawFrame fig.style l p).1
      let bands := Plot.drawBands fig.style l p
      let n := grid.size + bands.size
      if j < start + n then throw err
      if !labelsMatch fig prev (cs.extract start (j - n)) ||
          texts (cs.extract (j - bands.size) j) != texts bands then
        throw s!"missing or misplaced labels before panel {panel} data"
      prev := some (p, l)
      for (g, i) in grid.zipIdx do
        let .path a none (some x) .. := g | throw err
        let some (.path b none (some y) ..) := cs[j - n + i]? | throw err
        unless a == b && x.ink == y.ink && x.width == y.width do throw err
        slots := slots.push (k - n + i)
      k := k + data.size
      start := j + 1
      panel := panel + 1
    | _ => throw err
  if panel != layout.size || idx != counts.size then throw err
  if !labelsMatch fig prev (cs.extract start) then throw "missing or misplaced final panel labels"
  return slots

/-- Reject ragged series before layout supplies zeroes or discards surplus values. -/
private def barProblems (fig : Plot.Figure) : Array String := Id.run do
  let mut ps := #[]
  for (p, panel) in fig.panels.zipIdx do
    for (s, i) in p.series.zipIdx do
      if let .bars cats groups .. := s then
        if cats != p.categories then
          ps := ps.push s!"panel {panel} series {i} has different category names or order"
        if cats.isEmpty || cats.any String.isEmpty || cats.toList.eraseDups.length != cats.size then
          ps := ps.push s!"panel {panel} series {i} needs distinct nonempty categories"
        for ((name, vs), j) in groups.zipIdx do
          if vs.size != cats.size then
            ps := ps.push s!"panel {panel} series {i} group {j} {name} has a count of {vs.size} \
              for {cats.size} categories"
  return ps

/-- Review a plot. Its series are clipped to the plotted domain by the plot renderer. -/
def plot (fig : Plot.Figure) (width : Float) : Report := Id.run do
  let problems := barProblems fig
  unless problems.isEmpty do return { name := "plot", width, problems }
  let (series, ps) := seriesCounts fig
  let f : Frame := ⟨"plot", fig.draw, fig.width, fig.height, fig.style.background,
    fig.style.text, .linear, fig.problems.map (·.message) ++ ps⟩
  if let .error why := Visibility.checkShape f.shape then
    return { name := "plot", width, series, problems := f.problems.push why }
  match grids fig f series with
  | .error why => return { name := "plot", width, series, problems := f.problems.push why }
  | .ok slots => return { inspect f width true (gridSlots := slots) with series }

/-- Review a graph in the layout and with the text engine used by its outputs. -/
def graph (f : Trust.GraphFigure) (width : Float) : Report := Id.run do
  if let some why := f.graph.textBudgetProblem? f.options f.style then
    return { name := "graph", width, problems := #[why] }
  let st := f.graph.prepared f.style #[1, f.scale]
  let l := f.graph.layout f.options st
  return Frame.review ⟨"graph", l.draw st, l.width, l.height, st.background, st.text, .linear,
    #[]⟩ width

/-- Timing and roles that must agree across the two themes, independently of frame count. -/
inductive Schedule where
  /-- A still or list of stills identified by their report names. -/
  | still
  /-- An explorer indexed by the same axes and steps, with the same poster. -/
  | explorer (axis : String) (values : Array String) (step : String) (steps : Array String)
      (poster : Nat)
  /-- Animation clock, including the exact segment schedule for a motion. -/
  | animation (fps : Nat) (duration poster : Float) (plays svgKeys : Nat)
      (segments : Array (Anim.SegKind × Rat × Rat × Anim.Easing))
  deriving BEq

/-- One rendition. Delaying each sample keeps only one rendered frame in memory. -/
structure Sequence where
  /-- Problems that affect the whole rendition. -/
  problems : Array String := #[]
  /-- Each frame's check, as a function of its measured width. -/
  samples : Array (Float → Report) := #[]
  /-- Open intervals in seconds between clock samples. Interpolation is unverified there. -/
  gaps : Array (Rat × Rat) := #[]
  /-- Timing, poster and explorer parameters of this rendition. -/
  schedule : Schedule := .still

/-- All intervals between distinct sample times. -/
private def intervals (ts : Array Rat) : Array (Rat × Rat) :=
  let sorted := ts.qsort (· < ·)
  (sorted.zip (sorted.extract 1)).filter fun (a, b) => a < b

/-- Every explorer frame, including the poster. -/
def explorer (x : Explorer) : Sequence where
  schedule := .explorer x.axisName x.axisValues x.stepName x.stepCaptions x.poster
  problems := if x.valid then x.problems else #["invalid explorer"]
  samples := if !x.valid then #[] else x.frames.mapIdx fun i f => fun width =>
    Frame.review ⟨s!"frame {i}", f.drawing, f.width, f.height, f.style.background, f.style.text,
      if f.srgb then .srgb else .linear, f.problems ()⟩ width

/-- A frame of a sampled animation, in its own color space. -/
private def sample (pairing : Option (Float → Pairs)) (a : Animation) (name : String)
    (t width : Float) : Report :=
  inspect ⟨name, a.frame t, a.width.toFloat, a.height.toFloat,
    a.background, a.text, a.space, #[]⟩ width false none (pairing.map (· t))

/-- The exact declared duration can extend past a rounded or capped raster clock. -/
private def duration (a : Animation) : Rat :=
  if !a.duration.isFinite || a.duration ≤ 0 then 0 else
  let (f, k) := a.duration.frExp
  let shift := k - 53
  ((f.scaleB 53).toUInt64.toNat : Rat) * 2 ^ shift.toNat / 2 ^ (-shift).toNat

/-- The animation settings of a rendition, with the exact segment roles when available. -/
private def clock (a : Animation) (segments : Array Anim.Segment := #[]) : Schedule :=
  .animation a.fps a.duration a.poster a.loops a.svgKeyframes
    (segments.map fun s => (s.kind, s.start, s.dur, s.easing))

/-- All raster frames and the poster. Interpolation by the browser needs separate evidence. -/
private def frames (a : Animation) (pairing : Option (Float → Pairs)) : Sequence where
  problems := a.problems () ++
    if a.fps == 0 || !a.duration.isFinite || a.duration ≤ 0 then #["invalid clock"] else #[]
  schedule := clock a
  gaps := intervals (((Array.range (a.frameCount + 1)).map a.exactTime).push (duration a))
  samples := ((Array.range a.frameCount).map fun i =>
    sample pairing a s!"frame {i}" (a.time i)).push (sample pairing a "poster" a.poster)

/-- All frames and the poster of a general animation, with no assumed halo pairs. -/
def animation (a : Animation) : Sequence := frames a none

/-- Sample each boundary and three interior positions of every segment, including fades.
Include the times expressed by the SVG clock when they differ from the source clock. -/
def times (tl : Anim.Timeline) : Array Rat := Id.run do
  let mut ts := tl.boundaries
  for q in Anim.Smil.times tl do
    let t := q * tl.cycle
    if !ts.contains t then ts := ts.push t
  for s in tl.segments do
    for i in [1:4] do ts := ts.push (s.start + s.dur * (i : Rat) / 4)
  return ts

/-- Include the endpoint drawings, all keys and any requested raster frames.
An unsupported schedule has a blocking diagnostic. -/
private def onClock (a : Animation) (tl : Anim.Timeline) (keys : Array (Float → Report))
    (ps : Array String) (rasters : Bool) (pair : Float → Pairs) : Sequence := Id.run do
  let pairing := some pair
  if tl.cycle ≤ 0 || tl.segments.size > 2000 || keys.isEmpty then
    return { problems := ps.push "missing keys, invalid cycle or over 2000 segments" }
  let ts := times tl
  let live := ts.map fun t => sample pairing a s!"time {t} s" (Exact.toFloat t)
  let extra := if rasters then frames a pairing else
    ({ samples := #[sample pairing a "poster" a.poster] } : Sequence)
  let rasterTimes := if rasters then (Array.range a.frameCount).map a.exactTime else #[]
  return { problems := ps ++ extra.problems, samples := keys ++ live ++ extra.samples
           schedule := clock a tl.segments, gaps := intervals (ts ++ rasterTimes) }

/-- The resolved keys of a motion, its sampled clock, and the raster sequence if exported. -/
def motion (m : Plane.Motion) (fps : Option Nat := none) : Sequence := Id.run do
  let r := m.report
  let ps := r.problems.map (·.message)
  if r.problemsFail then return { problems := ps ++ r.stopErrors }
  let keys := r.keys.figs.mapIdx fun i f => fun width =>
    { plane f width with name := s!"key {i}" }
  return onClock (r.toAnimationUnchecked (fps.getD 30)) r.plan.timeline keys ps fps.isSome
    (livePairs r.plan)

/-- Keys and samples in the composed page of the panels. Run each rendition separately.
Each key is included even if it has no published still. -/
def panels (p : Plane.MotionPanels) (fps : Option Nat := none) : Sequence := Id.run do
  let r := p.report
  let ps := r.problems.map (·.message)
  if r.problemsFail then return { problems := ps ++ r.stopErrors }
  let keys := (Array.range p.keyCount).map fun i => fun width =>
    inspect ⟨s!"key {i}", r.stillShape i, r.layout.width.round, r.layout.height.round,
      r.style.background, r.style.text, .srgb, #[]⟩ width false none (some (stillPairs r i))
  return onClock (r.toAnimationUnchecked (fps.getD 30)) r.timeline keys ps fps.isSome
    (fun t => titleSlots r ++ r.panels.flatMap fun pr => livePairs pr.plan t)

/-- Fail a publication run on missing samples or any reported problem. Check both theme
renditions at every supplied pair of measured widths. Emit evidence for every frame, including
those after the first failure. The caller must supply the actual themed drawings. -/
def check (name : String) (light dark : Sequence) (widths : Array (Float × Float))
    (emit : String → Report → IO Unit) : IO Unit := do
  if name.isEmpty || widths.isEmpty || light.samples.isEmpty ||
      light.samples.size != dark.samples.size then
    throw <| IO.userError "missing figure, display sizes or corresponding light and dark frames"
  let mut failures := 0
  if light.schedule != dark.schedule || light.gaps != dark.gaps then
    IO.eprintln s!"{name} has different schedules or intervals across themes"
    failures := failures + 1
  let mut roles : Array String := #[]
  for (theme, series) in #[("light", light), ("dark", dark)] do
    for (a, b) in series.gaps do
      IO.println s!"{name} {theme}: open interval ({a}, {b}) s has no interpolation check"
    for why in series.problems do
      IO.eprintln s!"{name} {theme}: {why}"
      failures := failures + 1
    for pair in widths do
      let mut i := 0
      let width := if theme == "light" then pair.1 else pair.2
      for run in series.samples do
        let report ← IO.lazyPure fun _ => run width
        emit s!"{name} {theme}" report
        if i == roles.size then roles := roles.push report.name
        if report.name.isEmpty || roles[i]? != some report.name then
          IO.eprintln s!"{name} {theme} sample {i} has a missing or mismatched role"
          failures := failures + 1
        i := i + 1
        if report.marks.isEmpty || !report.problems.isEmpty || report.width != width ||
            !width.isFinite || width ≤ 0 || !report.marks.all (Drawing.sufficient ·.2) then
          failures := failures + 1
  unless failures == 0 do throw <| IO.userError s!"{name}: {failures} publication checks failed"

end PILeanTest.Publication
