/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Plane.MotionOutput

/-!
# More than one motion as panels of one picture, on one clock

A `MotionPanels` value puts more than one motion of plane figures side by side, or one above
another. Each motion (`Motion`) is a *panel* with its own key figures, steps, moves and view. The
panels are in one `<svg>` and on one timeline. Step `k` of the picture is step `k` of each panel.
Thus what the panels show at a key is shown at the same moment. The captions, the pacing, the
title and the description are those of the picture.

* **One timeline.** All panels have the same number of keys.
  * Step `j` of the picture is idle when step `j` of each panel is idle. If not, it takes the
    duration of the longest kind of move that a panel makes in it. Or it takes the own duration
    of the picture for the step (`MotionPanels.timing`). A panel without moves in a step is idle
    while the others move. The step of a panel does not set a duration or an easing of its own.
  * A morph sampled in one panel (`Motion.between`) divides the step for each panel at the same
    times (`sampledSegments`). The turns of the other panels then follow their eased motion
    piecewise linearly there, as in a single motion.
  * Each panel can have fades in part of a step or of a rest. These fades cut that step or rest
    for each panel, at the ends of their windows (`divideSegments`). Each part of a step is eased as
    that part of the step is.
  * The rest of a key, and the flag that tells if it is a still, are those of the picture
    (`MotionPanels.keyOptions`). The fades belong to the keys of the panels.
  * Panels can sample one step in different numbers of intervals. Then the step is sampled in
    their least common multiple, when the figures of each panel between its keys answer at its
    fractions (`Motion.stepSamples`). If not, the step is drawn unsampled. Each morph is then
    interpolated directly between its keys, or crossfaded where it cannot be. This is an error
    under `.fail`, and a note under `.warn`.
  * Each panel is laid out on this timeline (`Motion.planOn`). Thus each animation element of the
    picture has its timing (`MotionPanelsReport.panel_anim_eq`).
* **The layout.**
  * Each panel gets a share of the width (`beside`, proportional to its content, or the shares
    given), or the whole width (`stacked`). It gets a title above it, and a frame of its own.
  * Under `PanelScale.common`, all panels have one scale: the smallest of the scales at which each
    panel fits its share. Each panel is centered again at that scale. Thus a unit length is as
    long in each panel.
  * Under `PanelScale.independent`, each panel has its own scale, for a panel that zooms in.
  * The extent of a panel includes what its turns sweep (`Motion.sweptItems`), so that nothing
    turns out of it.
  * The panels are placed by a shift of the origin of the frame of each panel on the page. No
    `transform` is written.
  * A title is made smaller, down to `titleFloor` of its size, to fit the width of its panel
    (`titleFit`).
  * The narrow rendition (`MotionPanels.narrow`) stacks the panels at the narrow width.
* **Ids.** Each id, each reference to an id, and each `data-pilean-actor` of panel `i` carries the
  prefix `p{i + 1}-` (`panelPrefix`). The poster has `poster-p{i + 1}-`. Thus two panels can use
  the same actor ids. Prefixed ids of different panels differ (`panelPrefix_append_ne`), and the
  report checks that the ids of the document are distinct (`idProblems`). The own prefix of the
  picture (`MotionPanels.idPrefix`) comes before them, so that one page can have more than one
  picture inline.
* **Stills.** Key `k` of the picture (`MotionPanelsReport.stillShape`, `keyStillSvg`,
  `keyStillPng`) is the composition of the stills of key `k` of the panels. Each still is
  `Motion.keyFigure` of a panel as laid out (`MotionPanelsReport.panelKeyFigure?`). Each still is
  drawn in the shifted frame of its panel, under the titles.
* **Checks.** `MotionPanels.report` gives each problem of each panel as a motion, labeled with the
  panel, then the problems of the picture.
  * The problems of a panel are all on the shared timeline. They are the arrival and step checks,
    the layout checks of its keys, and the stacking order. They also include the rest check of
    its whole drawing against its stills, and its writer against its baker. Another check finds
    what leaves its panel while it moves.
  * The problems of the picture are these:
    * unequal numbers of keys, or captions that are not one for each key
    * sampling on which the panels disagree
    * a rest that is not longer than zero, or a poster that is not a still
    * fades declared by the keys of the picture
    * a key of a panel that sets its own rest or still
    * windows of one rest that overlap across the panels but are not the same
    * a step whose easing cannot be divided exactly
    * two panels with one title, or a gap below zero
    * a panel whose content or title does not fit its share
    * the own step timing of a panel
    * a line or a ray in a panel, which is drawn to the edge of the whole page
    * panels on different backgrounds, or an id two times in the document
    * the own rest check, and the writer against baker, of the composed picture.
  * Those last two checks run only when nothing else is an error. A note says when they did not
    run.
  * By default, `checks := .fail`. Then `svg?` and `animation?` write nothing for a picture with
    errors. The routes that write the output for all problems end in `Unchecked`.

## Main definitions

* `MotionPanel`, `PanelTiming`, `PanelScale`, `PanelArrangement`, `MotionPanels`,
  `MotionPanels.WellFormed`, `MotionPanels.narrow`, `panelPrefix`.
* `MotionPanels.stepAt`, `MotionPanels.animSteps`, `MotionPanels.baseTimeline`,
  `MotionPanels.timelineOf`, `MotionPanels.timelineOn`, `MotionPanels.keyOption`,
  `MotionPanels.isStill`, `MotionPanels.stillKeys`, `MotionPanels.stillCaptions`,
  `MotionPanels.restPacing`.
* `PanelPlace`, `PanelsLayout`, `titleFit`, `MotionPanels.layout`, `MotionPanels.panelMotion`.
* `PanelReport`, `MotionPanelsReport`, `MotionPanels.report`, `MotionPanelsReport.svg?`,
  `MotionPanelsReport.animation?`, `MotionPanelsReport.svgRootUnchecked`,
  `MotionPanelsReport.figureAtUnchecked`, `MotionPanelsReport.stillShape`,
  `MotionPanelsReport.keyStillSvg`, `MotionPanelsReport.keyStillPng`,
  `MotionPanelsReport.stepRows`, `MotionPanelsReport.idProblems`, `SamplingConflict`.

## Main results

* `MotionPanels.timelineOf_keys`, `MotionPanels.timelineOn_keys`,
  `MotionPanelsReport.timeline_keys`: the shared timeline has the number of keys of the picture.
* `MotionPanels.report_timeline`: the plans of each panel are laid out on the shared timeline.
* `MotionPanelsReport.panel_anim_eq`: each animation element that the plan of a panel builds has
  the timing of the shared timeline.
* `panelPrefix_append_ne`: ids prefixed for different panels differ.
-/

namespace PILean.Plane

open Canvas Anim Svg

/-! ### The model -/

/-- How the panels are scaled. -/
inductive PanelScale where
  /-- One unit length for all panels: the smallest of the scales at which each fits its share. -/
  | common
  /-- Each panel fitted to its share on its own (a panel that zooms in). -/
  | independent
  deriving Inhabited, Repr, DecidableEq

/-- How the panels are arranged. -/
inductive PanelArrangement where
  /-- Side by side, from left to right. -/
  | beside
  /-- One above another, from top to bottom, each the whole width. -/
  | stacked
  deriving Inhabited, Repr, DecidableEq

/-- A panel: a motion with a title shown above it. The motion's own captions, pacing, title,
description, level of checks and poster are not used: those of the picture are. -/
structure MotionPanel where
  /-- The title shown above the panel (none when empty). -/
  title : String := ""
  /-- The motion. -/
  motion : Motion
  deriving Inhabited

/-- The timing of a step of the picture, where it is not the pacing's. -/
structure PanelTiming where
  /-- The duration in seconds. -/
  duration : Option Rat := none
  /-- The easing. -/
  easing : Option Easing := none
  deriving Inhabited

/-- Several motions as panels of one picture on one clock (see the module docstring). -/
structure MotionPanels where
  /-- The panels, in order (from left to right, or from top to bottom). -/
  panels : Array MotionPanel
  /-- One caption for each key, for the whole picture. It is written without a counter, because a
  page shows each caption as `Step 3 of 5: …`. -/
  captions : Array String := #[]
  /-- The durations, easing and seam. -/
  pacing : Pacing := {}
  /-- The timing of each step where it is not the pacing's: empty, or one per step. -/
  timing : Array PanelTiming := #[]
  /-- The title and description of the whole picture. -/
  info : ShapeInfo := {}
  /-- How the problems apply when the picture is rendered: by default an error stops it. -/
  checks : CheckLevel := .fail
  /-- The key shown as the still, under reduced motion and as the poster. It must be a still. -/
  poster : Nat := 0
  /-- The rest of each key and whether it is a still (`MotionKey.rest`, `MotionKey.still`), for
  the whole picture: empty, or one per key. The fades during a rest belong to the panels' keys
  (their motions' `Motion.keyOptions`, which set no rest and no still of their own). -/
  keyOptions : Array MotionKey := #[]
  /-- The room between two panels, in pixels. -/
  gap : Float := 24
  /-- How the panels are scaled. -/
  scale : PanelScale := .common
  /-- How the panels are arranged. -/
  arrangement : PanelArrangement := .beside
  /-- The width of the picture in pixels. -/
  width : Float := 720
  /-- A narrower width at which the picture is also rendered with its panels stacked. -/
  narrowWidth : Option Float := none
  /-- The shares of the width of the panels side by side: any positive numbers, one for each panel.
  When empty, the shares are proportional to the content of the panels. Under `common`, this is
  at one scale. Under `independent`, this is the width of key `0` of each panel. -/
  shares : Array Float := #[]
  /-- A prefix for each id, each reference to an id, and each `data-pilean-actor` of the SVG and
  stills of the picture. It comes before the own prefix of each panel (`panelPrefix`). Thus one
  page can have more than one picture inline. It is none when empty. -/
  idPrefix : String := ""
  deriving Inhabited

/-- The id of panel `i` in the picture's SVG: `p1`, `p2`, …. -/
def panelId (i : Nat) : String := "p" ++ toString (i + 1)

/-- The prefix of the ids of panel `i`: `p1-`, `p2-`, …. -/
def panelPrefix (i : Nat) : String := panelId i ++ "-"

private theorem digits_dash {a b x y : List Char} (ha : ∀ c ∈ a, c.isDigit = true)
    (hb : ∀ c ∈ b, c.isDigit = true) (h : a ++ '-' :: x = b ++ '-' :: y) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c b =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := hb c (by simp)
      rw [← h.1] at this
      exact absurd this (by decide)
  | cons c a ih =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := ha c (by simp)
      rw [h.1] at this
      exact absurd this (by decide)
    | cons d b =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1, ih (fun c hc => ha c (by simp [hc])) (fun c hc => hb c (by simp [hc])) h.2]

/-- Ids prefixed for two different panels differ, for all ids. Thus the ids of a picture of panels
are unique when they are unique in each panel. -/
theorem panelPrefix_append_ne {i j : Nat} (h : i ≠ j) (x y : String) :
    panelPrefix i ++ x ≠ panelPrefix j ++ y := by
  intro e
  have e := congrArg String.toList e
  simp [panelPrefix, panelId, Nat.repr] at e
  have := digits_dash (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc) e
  apply h
  have hi := @Nat.ofDigitChars_toDigits 10 (i + 1) (by decide) (by decide)
  have hj := @Nat.ofDigitChars_toDigits 10 (j + 1) (by decide) (by decide)
  have : i + 1 = j + 1 := by rw [← hi, ← hj, this]
  omega

namespace MotionPanels

variable (P : MotionPanels)

/-- The number of keys of the picture: that of its first panel. -/
def keyCount : Nat := ((P.panels[0]?).map (·.motion.keys.size)).getD 0

/-- The number of steps of the picture: one fewer than its keys. -/
def stepCount : Nat := P.keyCount - 1

/-- The property that the picture is well formed. That is:

* The picture has a panel.
* Each panel has the number of keys of the picture and one step fewer. It has the options of no
  key or of each key.
* There is a caption for each key, and the poster is among the keys.
* There is the timing of no step or of each step, and the options of no key or of each key.
-/
def WellFormed : Prop :=
  0 < P.panels.size ∧
    (∀ p ∈ P.panels.toList, p.motion.keys.size = P.keyCount ∧
      p.motion.steps.size + 1 = P.keyCount ∧
      (p.motion.keyOptions.size = 0 ∨ p.motion.keyOptions.size = P.keyCount)) ∧
    P.captions.size = P.keyCount ∧ P.poster < P.keyCount ∧
    (P.timing.size = 0 ∨ P.timing.size = P.stepCount) ∧
    (P.keyOptions.size = 0 ∨ P.keyOptions.size = P.keyCount)

/-- Whether a picture of panels is well formed is decided by a comparison of sizes. -/
instance : Decidable P.WellFormed := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The options of key `k` of the picture (`MotionKey`, or the defaults when it gives none). -/
def keyOption (k : Nat) : MotionKey := P.keyOptions.getD k {}

/-- True if key `k` of the picture is a still. -/
def isStill (k : Nat) : Bool := (P.keyOption k).still

/-- The keys of the picture that are stills, in order. -/
def stillKeys : Array Nat := (Array.range P.keyCount).filter P.isStill

/-- The captions of the picture's stills, in order. -/
def stillCaptions : Array String := P.stillKeys.map (P.captions.getD · "")

/-- The pacing of the picture's timeline: its pacing, with the rest of every key that gives its own
(`MotionKey.rest`) in `Pacing.holds`. -/
def restPacing : Pacing :=
  if P.keyOptions.all (·.rest.isNone) then P.pacing
  else { P.pacing with holds := (Array.range P.keyCount).map fun k =>
    ((P.keyOptions[k]?).bind (·.rest)).orElse fun _ => (P.pacing.holds[k]?).join }

/-- The name of panel `i` in messages: its title, or its number from 1. -/
def name (i : Nat) : String :=
  let t := (P.panels.getD i default).title
  if t.isEmpty then toString (i + 1) else t

/-- The narrow rendition: the picture at its `narrowWidth`, its panels stacked (and scaled as
the picture asks), if it has one. -/
def narrow : Option MotionPanels :=
  P.narrowWidth.map fun w =>
    { P with width := w, arrangement := .stacked, narrowWidth := none, shares := #[] }

/-! ### The shared timeline -/

/-- The timing of step `j` of the picture.

* When step `j` of each panel is idle, it is idle. It takes the duration of the picture for the
  step, or the `idle` time of the pacing, and is not eased.
* If not, it takes the duration of the picture for the step, or the longest duration of the
  panels. Each panel times a step that moves as `Motion.animStep` does, and a panel idle in the
  step gives none. The step is eased with the easing of the picture for the step, or that of the
  pacing.
-/
def stepAt (j : Nat) : Step :=
  let o := P.timing.getD j {}
  let ss := P.panels.filterMap (·.motion.steps[j]?)
  if ss.all (·.kind == .idle) then
    { kind := .idle, dur := o.duration.getD P.pacing.idle, easing := o.easing.getD .linear }
  else
    let durs := (ss.filter (·.kind != .idle)).map fun s =>
      (Motion.animStep P.pacing { s with duration := none, easing := none }).dur
    { dur := o.duration.getD (durs.foldl max 0), easing := o.easing.getD P.pacing.easing }

/-- The steps of the picture's timeline. -/
def animSteps : Array Step := (Array.range P.stepCount).map P.stepAt

/-- The picture's timeline before any segment is divided (for a sampled morph, or a fade in part
of a step or of a rest). -/
def baseTimeline : Timeline := Timeline.build P.animSteps P.restPacing

/-- The picture's timeline with the move of each step `j` divided into `samples j` segments
(`sampledSegments`). -/
def timelineOf (samples : Nat → Nat) : Timeline :=
  { P.baseTimeline with segments := (sampledSegments P.baseTimeline samples).map (·.1) }

/-- The shared timeline has one key more than the picture has steps. -/
theorem timelineOf_keys (samples : Nat → Nat) :
    (P.timelineOf samples).keys = P.stepCount + 1 := by
  simp [timelineOf, baseTimeline, Timeline.build, animSteps]

/-- The shared timeline of a well-formed picture has as many keys as each of its panels. -/
theorem timelineOf_keys_panel (h : P.WellFormed) (samples : Nat → Nat) {p : MotionPanel}
    (hp : p ∈ P.panels.toList) : (P.timelineOf samples).keys = p.motion.keys.size := by
  have h2 := h.2.1 p hp
  rw [timelineOf_keys, h2.1, stepCount]
  omega

/-- The picture's timeline of the segments `segs` (its base timeline divided, `divideSegments`). -/
def timelineOn (segs : Array (Segment × MotionPhase × MotionPhase)) : Timeline :=
  { P.baseTimeline with segments := segs.map (·.1) }

/-- The picture's timeline of any segments has one key more than the picture has steps. -/
theorem timelineOn_keys (segs : Array (Segment × MotionPhase × MotionPhase)) :
    (P.timelineOn segs).keys = P.stepCount + 1 := by
  simp [timelineOn, baseTimeline, Timeline.build, animSteps]

end MotionPanels

/-! ### The layout -/

/-- Where a panel is. It has these data:

* its frame on a page of its own (origin at its top left corner)
* the page point of that corner
* the center of the baseline of its title, and the size of its title
* a flag that tells if its title fits its width at that size
* a flag that tells if its content fits its share at its scale.
-/
structure PanelPlace where
  /-- The frame on the panel's own page. -/
  frame : Frame
  /-- The page abscissa of the panel's top left corner. -/
  x : Float
  /-- The page ordinate of the panel's top left corner. -/
  y : Float
  /-- The center of the baseline of the title. -/
  titleAt : Point
  /-- The size of the title in pixels. -/
  titleSize : Float
  /-- True if the title fits the panel's width at its size. -/
  titleFits : Bool
  /-- True if the content fits the panel at its scale. -/
  fits : Bool
  deriving Inhabited

/-- The layout of a picture of panels: its size, the height of the band of titles, and each
panel's place. -/
structure PanelsLayout where
  /-- The width in pixels. -/
  width : Float
  /-- The height in pixels. -/
  height : Float
  /-- The height of the band of titles above each panel (`0` when no panel has a title). -/
  band : Float
  /-- The panels' places. -/
  places : Array PanelPlace
  deriving Inhabited

/-- The style of a motion: that of its key `0`. -/
private def motionStyle (m : Motion) : Style := ((m.keys[0]?).map (·.style)).getD {}

/-- The reaches of the keys of a motion (`Figure.frame`): the reaches of the items, or the corners
of the view of a key. When key `0` has no view of its own, they also include the reaches of what
its turns sweep (`Motion.sweptItems`). Thus a turning actor stays in its panel. The result is the
box `[-1, 1]²` when no reach is finite. -/
private def motionReaches (m : Motion) : Array Reach :=
  let rs := m.keys.flatMap fun f => match f.view with
    | some b => #[Reach.around ⟨b.x0, b.y0⟩ 0, Reach.around ⟨b.x1, b.y1⟩ 0]
    | none => f.items.flatMap (itemReaches f.style)
  let swept := match (m.keys[0]?).bind (·.view) with
    | some _ => #[]
    | none => m.sweptItems.flatMap (itemReaches (motionStyle m))
  let fin := (rs ++ swept).filter (·.finite)
  if fin.isEmpty then #[Reach.around ⟨-1, -1⟩ 0, Reach.around ⟨1, 1⟩ 0] else fin

/-- The padding of a motion: that of its key `0`. -/
private def motionPadding (m : Motion) : Float := ((m.keys[0]?).map (·.padding)).getD 12

/-- The least page width at which the reaches fit across at the scale `s` inside `pad`. -/
private def widthAt (rs : Array Reach) (s pad : Float) : Float :=
  rs.foldl (fun a r => max a (s * r.at_.x + r.off.x1)) (-1e300) -
    rs.foldl (fun a r => min a (s * r.at_.x + r.off.x0)) 1e300 + 2 * pad

/-- The least page height at which the reaches fit down at the scale `s` inside `pad`. -/
private def heightAt (rs : Array Reach) (s pad : Float) : Float :=
  2 * pad + rs.foldl (fun a r => max a (s * r.at_.y - r.off.y0)) (-1e300) +
    rs.foldl (fun a r => max a (r.off.y1 - s * r.at_.y)) (-1e300)

/-- True if the reaches fit across a page `w` wide at the scale `s` inside `pad`. -/
private def fitsAt (rs : Array Reach) (s w pad : Float) : Bool :=
  let (lo, hi) := originRange rs s w pad 1 (·.at_.x) (·.off.x0) (·.off.x1)
  lo ≤ hi + 1e-6

/-- The frame at the scale `s` of a page `w × h`, with the reaches centered in it across, as
`Frame.fit` centers them. Down, they are centered in the height that they must have
(`heightAt`). -/
private def frameAt (rs : Array Reach) (s w h pad : Float) : Frame :=
  let (lx, hx) := originRange rs s w pad 1 (·.at_.x) (·.off.x0) (·.off.x1)
  let ox := if lx ≤ hx then (lx + hx) / 2 else lx
  let top := rs.foldl (fun a r => max a (pad + s * r.at_.y - r.off.y0)) (-1e300)
  { scale := s, ox, oy := top + (h - heightAt rs s pad) / 2, width := w, height := h }

/-- The positive numbers `xs` scaled to add up to `total` (equal parts when they add up to no
more than zero). -/
private def toShares (xs : Array Float) (total : Float) : Array Float :=
  let sum := xs.foldl (· + ·) 0
  if sum > 0 then xs.map (· * total / sum) else xs.map fun _ => total / xs.size.toFloat

/-- The smallest size of a panel title, as a fraction of the style's `panelTitleSize`. -/
def titleFloor : Float := 0.75

/-- The size of the title `title` over a panel `w` pixels wide in the style `st`, and a flag that
tells if it fits.

* The size is the `panelTitleSize` of the style. Or it is smaller in proportion, until the title
  is as wide as the panel less 2 px on each side. The text engine of the style measures the width
  in the face that is drawn (`titleWeight`).
* The size is not below `titleFloor` of the `panelTitleSize`.
* The title fits when it is no wider than that width at the size chosen.
* A width that is negative is zero (`TextEngine.width`): such a title fits at the size of the style,
  and the size is never divided by a width that is not positive.
-/
def titleFit (st : Style) (title : String) (w : Float) : Float × Bool :=
  let size := st.panelTitleSize
  let text := labelText title
  let room := w - 4
  let wide := st.text.width text size st.titleWeight
  if text.isEmpty || wide ≤ room then (size, true)
  else if wide ≤ 0 then (size, false)
  else
    let s := max (titleFloor * size) (size * room / wide)
    (s, st.text.width text s st.titleWeight ≤ room)

namespace MotionPanels

variable (P : MotionPanels)

/-- The height of the band of titles. It is the largest title size and title gap of the styles of
the panels, rounded up to a whole pixel. It is `0` when no panel has a title. -/
def band : Float :=
  if P.panels.all (·.title.isEmpty) then 0
  else (P.panels.foldl (fun a p =>
    let st := motionStyle p.motion
    max a (st.panelTitleSize + st.titleGap)) 0).ceil

/-- The widths of the panels side by side, `avail` pixels in all.

* If shares are given, they are the widths.
* If not, under `common`, the widths are the least widths at which each panel fits at one scale.
  This is the largest scale at which they add up to no more than `avail`. Then they are scaled to
  add up to `avail`.
* Under `independent`, they are proportional to the width of key `0` of each panel.
-/
private def besideWidths (avail : Float) : Array Float :=
  let ms := P.panels.map (·.motion)
  if !P.shares.isEmpty && P.shares.size == ms.size then toShares P.shares avail
  else match P.scale with
    | .independent => toShares (ms.map fun m => ((m.keys[0]?).map (·.width)).getD 1) avail
    | .common =>
      let fits := ms.map fun m => (motionReaches m, motionPadding m)
      let ok := fun (s : Float) =>
        (fits.map fun (rs, pad) => widthAt rs s pad).foldl (· + ·) 0 ≤ avail
      let sMax := (fits.map fun (rs, pad) => (Frame.fit rs avail none pad).scale).foldl min 1e300
      let s := largestScale ok sMax
      toShares (fits.map fun (rs, pad) => widthAt rs s pad) avail

/-- The layout of the picture (see the module docstring). It has these data:

* The width of each panel: `besideWidths`, or the whole width when stacked.
* The scale of each panel: each scale fitted to the width of its panel (`Frame.fit`). The fit
  uses the reaches of its keys and of what its turns sweep. Under `common`, it is the smallest of
  them for all panels.
* Side by side, each panel is as tall as the tallest panel must be at its scale, with its content
  centered in it.
* Stacked, each panel is as tall as it must be.
* Each title is sized to its panel (`titleFit`).
-/
def layout : PanelsLayout := Id.run do
  let ms := P.panels.map (·.motion)
  let n := ms.size
  let band := P.band
  let g := P.gap
  let widths := match P.arrangement with
    | .stacked => ms.map fun _ => P.width
    | .beside => P.besideWidths (P.width - g * (n - 1).toFloat)
  let own := (ms.zip widths).map fun (m, w) =>
    (Frame.fit (motionReaches m) w none (motionPadding m)).scale
  let least := own.foldl min 1e300
  let scales := if P.scale == .common then own.map fun _ => least else own
  let heights := (ms.zip scales).map fun (m, s) =>
    (heightAt (motionReaches m) s (motionPadding m)).ceil
  let tallest := heights.foldl max 0
  let mut places : Array PanelPlace := #[]
  let mut x := 0
  let mut y := 0
  for i in [0:n] do
    let m := ms.getD i default
    let rs := motionReaches m
    let pad := motionPadding m
    let w := widths.getD i 0
    let s := scales.getD i 1
    let (ts, tf) := titleFit (motionStyle m) (P.panels.getD i default).title w
    match P.arrangement with
    | .stacked =>
      let h := heights.getD i 0
      let place : PanelPlace :=
        { frame := frameAt rs s w h pad, x := 0, y := y + band, titleAt := ⟨w / 2, y + ts⟩,
          titleSize := ts, titleFits := tf, fits := fitsAt rs s w pad }
      places := places.push place
      y := y + band + h + g
    | .beside =>
      let place : PanelPlace :=
        { frame := frameAt rs s w tallest pad, x, y := band, titleAt := ⟨x + w / 2, ts⟩,
          titleSize := ts, titleFits := tf, fits := fitsAt rs s w pad }
      places := places.push place
      x := x + w + g
  let height := match P.arrangement with
    | .stacked => max 0 (y - g)
    | .beside => band + tallest
  return { width := P.width, height, band, places }

/-- Panel `i` laid out as a motion on its own page. It has its keys in the frame of its place
(`view`, size, no padding), and the pacing, level of checks and poster of the picture. Its name is
its title and description. The title, description and captions of the picture are checked one
time, for the picture. -/
def panelMotion (L : PanelsLayout) (i : Nat) : Motion :=
  let m := (P.panels.getD i default).motion
  let f := (L.places.getD i default).frame
  { m with
    keys := m.keys.map fun k =>
      { k with view := some f.view, width := f.width, height := some f.height, padding := 0 },
    captions := m.keys.map fun _ => "", pacing := P.pacing, checks := P.checks,
    poster := if P.poster < m.keys.size then P.poster else 0, idPrefix := "",
    info := { title := P.name i, description := P.name i } }

end MotionPanels

/-- The environment `e` with the origin of its frame moved by `(x, y)` on the page. -/
private def shiftEnv (e : Env) (x y : Float) : Env :=
  { e with frame := { e.frame with ox := e.frame.ox + x, oy := e.frame.oy + y } }

/-! ### The report -/

/-- A panel of a picture, checked and laid out. It has these data:

* its motion as laid out (`panelMotion`) and its keys as drawn
* the prefix of its ids
* its environment on the page of the picture, that is, its frame shifted to its place
* its plan on the shared timeline in its own frame (for its checks), and its plan on the page.
-/
structure PanelReport where
  /-- The motion as laid out. -/
  motion : Motion
  /-- Its keys as drawn. -/
  keys : MotionKeys
  /-- The prefix of its ids (`panelPrefix`). -/
  idPrefix : String
  /-- Its environment on the picture's page. -/
  env : Env
  /-- Its plan on its own page. -/
  ownPlan : MotionPlan
  /-- Its plan on the picture's page. -/
  plan : MotionPlan
  deriving Inhabited

/-- A step that panels sample in different numbers of intervals, and that cannot be sampled in
their least common multiple. It has the step, the number of intervals of each panel (`1` for a
panel that does not sample it), and the least common multiple. -/
structure SamplingConflict where
  /-- The step. -/
  step : Nat
  /-- Each panel's number of intervals. -/
  counts : Array Nat
  /-- Their least common multiple. -/
  lcm : Nat
  deriving Inhabited

/-- A picture of panels with its layout, its shared timeline, its panels laid out on it, and its
problems, computed one time (`MotionPanels.report`). -/
structure MotionPanelsReport where
  /-- The picture. -/
  figure : MotionPanels
  /-- Its layout. -/
  layout : PanelsLayout
  /-- The number of intervals each step's move is divided into. -/
  samples : Array Nat
  /-- The steps whose sampling the panels disagree on and that are drawn unsampled. -/
  conflicts : Array SamplingConflict
  /-- The steps whose easing cannot be divided exactly at the ends of the windows of the panels'
  fades (`divideSegments`). -/
  inexact : Array Nat := #[]
  /-- The segments of the shared timeline divided unsoundly (`unsoundSegments`): they stop the
  picture at every level, and the shared timeline is then not divided (`MotionDivision.soundOn`). -/
  unsound : Array SegKind := #[]
  /-- The shared timeline. -/
  timeline : Timeline
  /-- The phase at each boundary of the shared timeline. -/
  phases : Array MotionPhase
  /-- The panels. -/
  panels : Array PanelReport
  /-- The problems. -/
  problems : Array MotionProblem

/-- The most intervals a step is divided into to sample the morphs of several panels alike. -/
def maxSharedSamples : Nat := 1024

namespace MotionPanels

variable (P : MotionPanels)

/-- The fades of the motion `m` of a panel (its keys `K`) in part of a step or of a rest. They are
on the shared timeline (`Motion.fadesOn`). This excludes those in a step that the picture samples
for a morph (`samples`, in any panel). The parts of such a step are the samples, not eased parts.
Thus a fade in it runs through the whole step, and `figureProblems` makes its window an error. -/
def panelFades (samples : Array Nat) (m : Motion) (K : MotionKeys) : MotionFades :=
  let F := m.fadesOn K P.baseTimeline
  { F with steps := F.steps.mapIdx fun j xs => if samples.getD j 1 > 1 then #[] else xs }

/-- Panel `i` with its motion `mK.1` and keys `mK.2`, placed as the layout `L` has it. It is laid
out on the timeline `tl` whose boundaries have the phases `phases`, with its fades as
`panelFades` keeps them. -/
private def panelReport (L : PanelsLayout) (tl : Timeline) (phases : Array MotionPhase)
    (samples : Array Nat) (i : Nat) (mK : Motion × MotionKeys) : PanelReport :=
  let (m, K) := mK
  let place := L.places.getD i default
  let e := shiftEnv K.env place.x place.y
  let F := P.panelFades samples m K
  { motion := m, keys := K, idPrefix := panelPrefix i, env := e,
    ownPlan := m.planOn K K.env F tl phases, plan := m.planOn K e F tl phases }

/-- The motion `m` with the morph of step `j` sampled in `n` intervals. -/
private def sampledIn (m : Motion) (j n : Nat) : Motion :=
  { m with stepSamples := fun i => if i == j then some n else m.stepSamples i }

/-- How step `j` is sampled for the panels laid out `mks`.

* When they agree, it is sampled in the number of intervals of each panel that samples a morph
  in it (`Motion.samplesOf`).
* If not, it is sampled in their least common multiple, when the figures between its keys
  (`Motion.between`) of each such panel answer at its fractions. The multiple must be at most
  `maxSharedSamples`.
* If not, it is not sampled, and the result has the conflict.
-/
private def stepSampling (mks : Array (Motion × MotionKeys)) (j : Nat) :
    Nat × Option SamplingConflict :=
  let own := mks.map fun (m, K) => m.samplesOf K j
  let ns := own.filter (· > 1)
  match ns[0]? with
  | none => (1, none)
  | some n =>
    if ns.all (· == n) then (n, none)
    else
      let l := ns.foldl Nat.lcm 1
      let answer := l ≤ maxSharedSamples && mks.all fun (m, K) =>
        !(m.samplesOf K j > 1) || ((sampledIn m j l).morphFigures K j).isSome
      if answer then (l, none) else (1, some { step := j, counts := own, lcm := l })

/-- The picture laid out, before its problems. It has its layout, and its panels as laid out with
the number of intervals of each sampled step set the same (`stepSampling`). It also has the shared
timeline, and the plans of each panel on it. -/
private def laidOut : MotionPanelsReport :=
  let L := P.layout
  let mks0 := (Array.range P.panels.size).map fun i =>
    let m := P.panelMotion L i
    (m, m.keysOf)
  let shared := (Array.range P.stepCount).map (stepSampling mks0)
  let samples := shared.map (·.1)
  let mks := mks0.map fun (m, K) =>
    ({ m with stepSamples := fun j =>
        if m.samplesOf K j > 1 then some (samples.getD j 1) else m.stepSamples j }, K)
  let base := P.baseTimeline
  let fs := mks.map fun (m, K) => P.panelFades samples m K
  let union := fun (xs : Array (Array (Array (String × Fade × Rat × Rat)))) (i : Nat) =>
    (xs.flatMap fun x => (x.getD i #[]).map fun (_, _, a, b) => (a, b)).toList
  let division : MotionDivision :=
    { samples := fun j => samples.getD j 1, stepWindows := union (fs.map (·.steps)),
      restWindows := union (fs.map (·.rests)), restEasing := P.pacing.easing }
  let (segs, inexact) := divideSegments base (division.soundOn base)
  let tl := P.timelineOn segs
  let phases := Motion.phasesOf segs
  { figure := P, layout := L, samples, conflicts := shared.filterMap (·.2),
    timeline := tl, phases, problems := #[], inexact,
    unsound := unsoundSegments base division,
    panels := mks.mapIdx (P.panelReport L tl phases samples) }

end MotionPanels

namespace MotionPanelsReport

variable (r : MotionPanelsReport)

/-- The panels' style: that of the first panel's key `0`. -/
def style : Style := ((r.panels[0]?).map (·.keys.env.style)).getD {}

/-- The text mode of the first panel. -/
def mode : TextMode := ((r.panels[0]?).map (·.keys.mode)).getD (.native "sans-serif")

/-- The page filled with the background color of the first panel. -/
def background : Shape :=
  .path (Canvas.rect 0 0 r.layout.width r.layout.height) (some (.solid r.style.background))

/-- The title of each panel that has one, as a shape centered above it at its size (`titleFit`).
It is in the panel title weight of its style and in its ink, with its text mode. -/
private def titles : Array (Shape × TextMode) :=
  (r.panels.zip r.figure.panels).zipIdx.filterMap fun ((pr, p), i) =>
    if p.title.isEmpty then none
    else
      let st := pr.keys.env.style
      let place := r.layout.places.getD i default
      some (.text (labelText p.title) place.titleAt place.titleSize st.plane.ink .middle
        st.titleWeight, pr.keys.mode)

/-- The ids of the picture's SVG with the picture's prefix (`MotionPanels.idPrefix`). -/
private def outer (ns : Array Node) : Array Node :=
  if r.figure.idPrefix.isEmpty then ns else ns.map (prefixNodeIds r.figure.idPrefix 256)

/-- The SVG nodes of the titles. -/
def titleNodes : Array Node := r.titles.flatMap fun (s, mode) => s.render mode

/-- Key `k` of panel `pr` drawn in its environment on the page, without its background. -/
private def panelStill (pr : PanelReport) (k : Nat) : Shape :=
  .group ((pr.keys.figure k).items.flatMap (drawItem pr.env))

/-- Key `k` of the picture: the background, the titles, then the still of key `k` of each panel.
That still is `Motion.keyFigure` of the panel as laid out, without its background. It is drawn
in its frame, shifted to its place. -/
def stillShape (k : Nat) : Shape :=
  .group (#[r.background] ++ r.titles.map (·.1) ++ r.panels.map (panelStill · k))

/-- The SVG nodes of key `k` of panel `pr`, its ids prefixed with `pre`. -/
private def panelStillNodes (pr : PanelReport) (k : Nat) (pre : String) : Array Node :=
  ((panelStill pr k).render pr.keys.mode).map (prefixNodeIds pre 256)

/-- The SVG nodes of key `k` of the picture (`stillShape`), each panel's ids prefixed with its
prefix (`panelPrefix`) and all with the picture's (`MotionPanels.idPrefix`). -/
def stillNodes (k : Nat) : Array Node :=
  r.background.render r.mode ++ r.titleNodes ++
    r.outer (r.panels.flatMap fun pr => panelStillNodes pr k pr.idPrefix)

/-- Key `k` of the picture as an SVG document (`stillNodes`). -/
def keyStillSvg (k : Nat) : String :=
  Svg.document r.layout.width.round r.layout.height.round (r.stillNodes k)

/-- The size of the picture in whole pixels. -/
def pixelSize : Nat × Nat :=
  (r.layout.width.round.toUInt64.toNat, r.layout.height.round.toUInt64.toNat)

/-- Key `k` of the picture as an RGB image of `scale` pixels to a pixel of the page, its text drawn
by each panel's text engine, composited in sRGB (as `Figure.toImage`). -/
def keyStillImage (k : Nat) (scale : Nat := Canvas.pngScale) : Image :=
  let nodes := fun (_ : Unit) => r.background.magnify scale r.style.text ++
    r.titles.flatMap (fun (s, _) => s.magnify scale r.style.text) ++
    r.panels.flatMap fun pr => (panelStill pr k).magnify scale pr.keys.env.style.text
  Canvas.imageOfNodes nodes r.layout.width.round r.layout.height.round scale r.style.background
    (space := .srgb)

/-- Key `k` of the picture as PNG bytes, of `scale` pixels to a pixel of the page, or `none` for an
image of no pixels (`keyStillImage`). -/
def keyStillPng (k : Nat) (scale : Nat := Canvas.pngScale) : Option ByteArray :=
  (r.keyStillImage k scale).writePng.toOption

/-- Key `k` of panel `i` as a figure on its own page (`Motion.keyFigure` of the panel as laid
out). -/
def panelKeyFigure? (i k : Nat) : Option Figure := (r.panels[i]?).map (·.keys.figure k)

/-- A row of the table of steps of the picture. It has the step (from key `step` to key
`step + 1`), and its kind and duration on the shared timeline. It also has each move of each panel
in it (the panel, the actor, the move). -/
structure _root_.PILean.Plane.PanelStepRow where
  /-- The step. -/
  step : Nat
  /-- Its kind: `move` if something moves in it, or else `idle`. -/
  kind : StepKind
  /-- Its duration in seconds. -/
  duration : Rat
  /-- The moves: the panel's position, the actor and its move. -/
  moves : Array (Nat × String × Move)
  deriving Inhabited

/-- The picture's table of steps (`PanelStepRow`), one row per step. -/
def stepRows : Array PanelStepRow :=
  r.figure.animSteps.mapIdx fun j s =>
    { step := j, kind := s.kind, duration := s.dur,
      moves := r.figure.panels.zipIdx.flatMap fun (p, i) =>
        (((p.motion.steps[j]?).map (·.moves)).getD #[]).map fun (id, mv) => (i, id, mv) }

/-- The text alternative of the picture: its description and the captions of its stills. -/
private def description : String :=
  " ".intercalate ((if r.figure.info.description.isEmpty then [] else
    [r.figure.info.description]) ++ r.figure.stillCaptions.toList)

/-- The moving picture. The content of each panel (`MotionPlan.contentNodes`) is in a group marked
`data-pilean-panel` with the id of the panel. Its ids have the prefix of the panel and the prefix
of the picture. All groups are inside the fades of the seam when there are some. These are
`MotionPlan.withSeam` of the plan of the first panel, on the shared timeline. -/
def liveNodes : Array Node :=
  let content := r.outer (r.panels.mapIdx fun i pr =>
    el "g" #[("data-pilean-panel", panelId i)]
      (pr.plan.contentNodes.map (prefixNodeIds pr.idPrefix 256)))
  match r.panels[0]? with
  | some pr => pr.plan.withSeam content
  | none => content

/-- The root of the animated SVG of the picture, for all problems. It has these parts:

* the title and the description with the captions
* the reduced-motion rule, the background and the titles
* the moving picture (`liveNodes`) in a group of class `pilean-motion-live`
* the poster key of the picture in a group of class `pilean-motion-poster`. This is the still of
  each panel. Its ids have the prefix `poster-`, the prefix of the panel, and that of the picture.

The root has `role="img"`. -/
def svgRootUnchecked : Node :=
  let w := r.layout.width.round
  let h := r.layout.height.round
  let poster := r.outer (r.panels.flatMap fun pr =>
    panelStillNodes pr r.figure.poster ("poster-" ++ pr.idPrefix))
  let head := (if r.figure.info.title.isEmpty then #[] else
      #[el "title" #[] #[.text r.figure.info.title]]) ++
    (if r.description.isEmpty then #[] else #[el "desc" #[] #[.text r.description]])
  el "svg" #[("xmlns", "http://www.w3.org/2000/svg"), ("width", fmtNum w),
    ("height", fmtNum h), ("viewBox", s!"0 0 {fmtNum w} {fmtNum h}"), ("role", "img")]
    (head ++ #[Animation.reducedMotionStyle] ++ r.background.render r.mode ++ r.titleNodes ++
      #[el "g" #[("class", Animation.liveClass)] r.liveNodes,
        el "g" #[("class", Animation.posterClass)] poster])

/-- The picture as an animated SVG document, whatever its problems. -/
def toSvgUnchecked : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++ Svg.render 0 r.svgRootUnchecked ++ "\n"

/-- The opacity of the seam at the time `t` (the first panel's, on the shared timeline). -/
private def seamAt (t : Float) : Float := ((r.panels[0]?).map (·.plan.seamAt t)).getD 1

/-- The picture at the time `t` (seconds) as a drawing, for all problems. It is the background
and the titles, then the moving picture of each panel (`MotionPlan.contentAt`) inside the opacity
of the seam. -/
def figureAtUnchecked (t : Float) : Shape :=
  .group (#[r.background] ++ r.titles.map (·.1) ++
    #[.group (r.panels.flatMap (·.plan.contentAt t)) Affine.id (r.seamAt t)])

/-- The marked points of each panel at the time `t` (`MotionPlan.markersAt`), in the order of the
document. The names of the actors have the prefix of their panel and that of the picture. -/
def markersAt (t : Float) : Array (String × Point × Float × Affine) :=
  r.panels.flatMap fun pr => (pr.plan.markersAt t).map fun (n, q, o, M) =>
    (if n.startsWith "actor " then
      "actor " ++ r.figure.idPrefix ++ pr.idPrefix ++ (n.drop 6).toString else n, q, o, M)

/-- The composed picture against its stills. At the middle of the rest of each key, the whole
baked drawing (`figureAtUnchecked`) must be the still of the picture for that key (`stillShape`).
The tolerance is the rest tolerance (`drawingDiff`). -/
def restProblems : Array MotionProblem :=
  (Array.range r.figure.keyCount).filterMap fun k =>
    let t := Exact.toFloat (r.timeline.restTime k)
    (drawingDiff (drawnOf 256 Affine.id 1 (r.figureAtUnchecked t))
        (drawnOf 256 Affine.id 1 (r.stillShape k))).map fun why =>
      { severity := .error, message := s!"at the rest on key {k} the picture {why}" }

/-- The composed writer against the composed baker. At the middle of each segment of the shared
timeline, the written moving picture (`liveNodes`) is read with `Smil.valueAt`. It must show what
the bakers of the panels draw (`markersAt`, `markersDiff`). It must have as many actors and
upright groups as the plans of the panels have (`MotionPlan.markerCounts`). -/
def writerProblems : Array MotionProblem :=
  let nodes := r.liveNodes
  let actors := r.panels.foldl (fun a pr => a + pr.plan.markerCounts.1) 0
  let ups := r.panels.foldl (fun a pr => a + pr.plan.markerCounts.2) 0
  match r.timeline.segments.findSome? fun s =>
      let t := Exact.toFloat (s.start + s.dur / 2)
      (markersDiff (r.markersAt t) actors ups nodes t).map fun why =>
        s!"at {fmtNum t 3} s the written picture {why}" with
  | some msg => #[{ severity := .error, message := msg }]
  | none => #[]

/-- The values of the `id` attributes of a tree, at most `fuel` deep, in document order. -/
private def idsOf : Nat → Node → Array String
  | 0, _ => #[]
  | _, .text _ => #[]
  | fuel + 1, .element _ attrs cs =>
    (Smil.attr? attrs "id").toArray ++ cs.flatMap (idsOf fuel)

/-- An id that the SVG of the picture (`svgRootUnchecked`) has more than one time. This is an
error. The panel prefixes (`panelPrefix_append_ne`) prevent it when the ids in each panel are
unique. -/
def idProblems : Array MotionProblem := Id.run do
  let ids := idsOf 256 r.svgRootUnchecked
  let mut seen : Std.HashSet String := {}
  for id in ids do
    if seen.contains id then
      return #[{ severity := .error, message := s!"the picture's SVG has the id {id} twice" }]
    seen := seen.insert id
  return #[]

/-- The problems of the picture as a whole (see the module docstring). -/
private def figureProblems : Array MotionProblem := Id.run do
  let P := r.figure
  let err := fun (s : String) => ({ severity := .error, message := s } : MotionProblem)
  let strict := fun (s : String) =>
    ({ severity := if P.checks == .fail then .error else .note, message := s } : MotionProblem)
  let mut out : Array MotionProblem := #[]
  if P.panels.isEmpty then return #[err "the picture has no panels"]
  let n := P.keyCount
  for (p, i) in P.panels.zipIdx do
    if i > 0 && p.motion.keys.size != n then
      out := out.push (err s!"panel {P.name i} has {p.motion.keys.size} keys where panel \
        {P.name 0} has {n}; all panels need the same number of keys")
  if P.captions.size != n then
    out := out.push (err s!"the picture has {P.captions.size} captions for {n} keys")
  if !(P.poster < n) then
    out := out.push (err s!"the poster is key {P.poster}, which the picture does not have")
  if P.timing.size != 0 && P.timing.size != P.stepCount then
    out := out.push (err s!"the picture gives the timing of {P.timing.size} steps; it has \
      {P.stepCount}")
  if P.keyOptions.size != 0 && P.keyOptions.size != n then
    out := out.push (err s!"the picture gives the options of {P.keyOptions.size} keys; it has {n}")
  if P.poster < n && !P.isStill P.poster then
    out := out.push (err s!"the poster is key {P.poster}, which is not a still; the poster is one \
      of the stills")
  for (o, k) in P.keyOptions.zipIdx do
    if let some d := o.rest then
      if !(d > 0) then
        out := out.push (err s!"key {k}: its rest ({d} s) is not longer than zero; a key is shown, \
          and checked, in the middle of its rest")
    if !o.still && !(P.captions.getD k "").isEmpty then
      out := out.push { severity := .note, message := s!"key {k} is not a still; its caption is \
        not shown" }
    if !o.fades.isEmpty then
      out := out.push (err s!"key {k} of the picture declares fades; the fades during a rest \
        belong to a panel's key (its motion's `keyOptions`)")
  for (p, i) in P.panels.zipIdx do
    if p.motion.keyOptions.size != 0 && p.motion.keyOptions.size != n then
      out := out.push (err s!"panel {P.name i} gives the options of {p.motion.keyOptions.size} \
        keys; the picture has {n}")
    for (o, k) in p.motion.keyOptions.zipIdx do
      if o.rest.isSome || !o.still then
        out := out.push (err s!"panel {P.name i}: key {k} sets its own rest or makes itself no \
          still; the rest of a key and whether it is a still are the picture's \
          (`MotionPanels.keyOptions`)")
  -- the windows of the fades in one rest, across the panels, must be apart or the same
  let fadesOf := r.panels.map fun pr => pr.motion.fadesOn pr.keys P.baseTimeline
  for k in [0:n] do
    let ws := fadesOf.flatMap fun F => (F.rests.getD k #[]).map fun (_, _, a, b) => (a, b)
    if ws.any fun (a, b) => ws.any fun (c, d) => a < d && c < b && !(a == c && b == d) then
      out := out.push (err s!"the rest on key {k}: the windows of the panels' fades overlap \
        without being the same; fades in one rest run one after another, or together")
  for j in r.inexact do
    out := out ++ inexactProblems #[j]
  out := out ++ unsoundProblems r.unsound
  if !P.shares.isEmpty then
    if P.shares.size != P.panels.size then
      out := out.push (err s!"the picture gives {P.shares.size} shares for {P.panels.size} \
        panels")
    else if P.shares.any fun s => !(s > 0) || !s.isFinite then
      out := out.push (err "a share of the width is not a positive number")
  if !(P.gap ≥ 0) || !P.gap.isFinite then
    out := out.push (err s!"the gap between the panels ({fmtNum P.gap 1} px) is not a number of \
      pixels at least zero; the panels would overlap")
  else if !(P.width - P.gap * (P.panels.size - 1).toFloat > 0) then
    out := out.push (err "the gaps leave no width for the panels")
  let mut titles : Array String := #[]
  for p in P.panels do
    if !p.title.isEmpty then
      if titles.contains p.title then
        out := out.push (err s!"two panels have the title {p.title}")
      titles := titles.push p.title
  let bg := r.style.background
  for (pr, i) in r.panels.zipIdx do
    let p := P.panels.getD i default
    let place := r.layout.places.getD i default
    for (s, j) in p.motion.steps.zipIdx do
      if !s.windows.isEmpty && r.samples.getD j 1 > 1 then
        out := out.push (err s!"panel {P.name i}: step {j + 1} has a fade in part of the step, \
          but the picture samples the step for a morph (`Motion.between`), whose parts are not \
          eased; a fade in part of a step cannot share it with a sampled morph in any panel")
      if s.duration.isSome || s.easing.isSome then
        out := out.push (err s!"panel {P.name i}: step {j + 1} sets its own duration or easing; \
          the timing of a step is the picture's (`MotionPanels.timing`)")
    for (fig, k) in p.motion.keys.zipIdx do
      if fig.items.any fun it => it.leaves.any (·.geom.clipped) then
        out := out.push (err s!"panel {P.name i}: key {k} has a line or a ray, which would be \
          drawn to the edge of the whole picture, not of the panel; draw a segment")
    if pr.keys.env.style.background != bg then
      out := out.push (err s!"panel {P.name i} is drawn on another background than panel \
        {P.name 0}")
    if !place.fits then
      out := out.push (err s!"panel {P.name i}: its content does not fit its share of the width \
        ({fmtNum place.frame.width 1} px) at its scale")
    if !place.titleFits then
      out := out.push (err s!"panel {P.name i}: its title is wider than the panel \
        ({fmtNum place.frame.width 1} px) even at the smallest title size \
        ({fmtNum place.titleSize 1} px); shorten it")
  for c in r.conflicts do
    out := out.push (strict s!"step {c.step + 1}: the panels sample a morph in different numbers \
      of intervals ({", ".intercalate (c.counts.toList.map toString)}), and a figure between the \
      keys (`Motion.between`) is missing at the fractions of their least common multiple \
      ({c.lcm}) or that is more than {maxSharedSamples}; the step is drawn unsampled: each morph \
      is interpolated directly between its keys, or crossfaded where it cannot be")
  if P.info.title.isEmpty then
    out := out.push (strict "the picture has no title (it has role=\"img\")")
  if P.info.description.isEmpty && P.captions.all (·.isEmpty) then
    out := out.push (strict "the picture has neither a description nor captions (it has \
      role=\"img\")")
  return out

/-- The problems of each panel as a motion, each labeled with its panel. These are
`Motion.keyProblems` and, for a well-formed picture, `Motion.restProblems`,
`Motion.writerProblems` and `boundsProblems`. The last three use the panel of its plan on its own
page, on the shared timeline. -/
private def panelProblems : Array MotionProblem :=
  let P := r.figure
  r.panels.zipIdx.flatMap fun (pr, i) =>
    let f := pr.keys.env.frame
    let own := pr.motion.keyProblemsOn P.baseTimeline ++
      (if !decide P.WellFormed || !r.unsound.isEmpty then #[] else
      pr.motion.restProblems pr.keys pr.ownPlan ++ Motion.writerProblems pr.ownPlan ++
        boundsProblems pr.ownPlan ⟨0, 0, f.width, f.height⟩ "its panel")
    own.map fun p => { p with message := s!"panel {P.name i}: {p.message}" }

/-- All the problems. These are the problems of the picture (`figureProblems`), of each panel
(`panelProblems`), and of the ids of its SVG (`idProblems`).
For a well-formed picture without errors up to this point, there are two more checks. These are
the rest check of the composed picture (`restProblems`), and its writer against baker
(`writerProblems`). When those
checks do not run, a note says so. A picture written under `warn` with errors was not checked as
a whole. -/
private def computeProblems : Array MotionProblem :=
  let base := r.figureProblems ++ r.panelProblems ++ r.idProblems
  if !decide r.figure.WellFormed || base.any (·.severity == .error) then
    base.push { severity := .note, message := "the composed picture was not checked against its \
      stills or its writer against its baker, because of the errors above" }
  else base ++ r.restProblems ++ r.writerProblems

end MotionPanelsReport

namespace MotionPanels

variable (P : MotionPanels)

/-- The picture checked (see the module docstring): laid out, with its problems. -/
def report : MotionPanelsReport := let r := P.laidOut; { r with problems := r.computeProblems }

/-- Each panel of the picture has its plans, on its own page and on the page of the picture, on
the shared timeline. Thus the panels have one clock by construction. -/
theorem report_timeline {pr : PanelReport} (h : pr ∈ P.report.panels) :
    pr.plan.timeline = P.report.timeline ∧ pr.ownPlan.timeline = P.report.timeline := by
  simp only [report, laidOut, Array.mem_mapIdx] at h ⊢
  obtain ⟨i, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The problems of the picture (`report`). -/
def problems : Array MotionProblem := P.report.problems

end MotionPanels

namespace MotionPanelsReport

variable (r : MotionPanelsReport)

/-- The messages of the problems a build reports (unless the level is `ignore`), each with its
severity. -/
def checkMessages : Array String :=
  if r.figure.checks == .ignore then #[]
  else r.problems.map fun p => match p.severity with
    | .error => p.message
    | .note => s!"note: {p.message}"

/-- True if the problems stop the rendering of the picture. This is true for an error under
`CheckLevel.fail` (the default). At each level, it is also true for a picture that is not well
formed (`MotionPanels.WellFormed`). It is also true for a segment of the shared timeline divided
unsoundly (`unsound`, a fault of the writer). -/
def problemsFail : Bool :=
  (r.figure.checks == .fail && r.problems.any (·.severity == .error)) ||
    !decide r.figure.WellFormed || !r.unsound.isEmpty

/-- The messages of the errors. -/
def errors : Array String := (r.problems.filter (·.severity == .error)).map (·.message)

/-- The messages of the errors that stop the picture (`problemsFail`). These are each error under
`CheckLevel.fail` or of a picture that is not well formed. At the other levels, they are the
errors of the segments divided unsoundly. -/
def stopErrors : Array String :=
  if r.figure.checks == .fail || !decide r.figure.WellFormed then r.errors
  else (unsoundProblems r.unsound).map (·.message)

/-- The picture's animated SVG, or, when its problems stop it (`problemsFail`), the messages of its
errors. -/
def svg? : Except (Array String) String :=
  if r.problemsFail then .error r.stopErrors else .ok r.toSvgUnchecked

/-- The picture as an `Animation` of its baked drawings, for all problems. The problems go with
it. It has one cycle at `fps` frames a second. The poster is at the middle of the rest of the
poster key. -/
def toAnimationUnchecked (fps : Nat := 30) : Animation :=
  let st := r.style
  let (w, h) := r.pixelSize
  { width := w, height := h, fps, duration := Exact.toFloat r.timeline.cycle,
    frame := r.figureAtUnchecked,
    posterTime := some (Exact.toFloat (r.timeline.restTime r.figure.poster)),
    background := st.background, fontFamily := st.fontFamily, text := st.text, srgb := true,
    textAsShapes := ((r.panels[0]?).bind fun pr => (pr.keys.figs[0]?).map (·.textAsShapes)).getD
      true,
    problems := fun _ => r.checkMessages, problemsFail := r.problemsFail }

/-- The picture as an `Animation` (`toAnimationUnchecked`), or the messages of the errors that stop
it. -/
def animation? (fps : Nat := 30) : Except (Array String) Animation :=
  if r.problemsFail then .error r.stopErrors else .ok (r.toAnimationUnchecked fps)

/-- The shared timeline is the base timeline of the picture, divided by `Timeline.divide` with
some parts. In the code, the fades and sampled morphs of the panels give these parts. The
timeline is not divided when that division is unsound (`MotionDivision.soundOn`). The theorem
states only that such parts exist. -/
theorem timeline_divide (P : MotionPanels) :
    ∃ f, P.report.timeline = P.baseTimeline.divide f := by
  simp only [MotionPanels.report, MotionPanels.laidOut, MotionPanels.timelineOn,
    divideSegments_fst]
  exact ⟨_, rfl⟩

/-- The segments of the shared timeline, whatever the panels' fades and sampled morphs, tile its
cycle, and none lasts less than zero. -/
theorem timeline_tiles (P : MotionPanels) :
    Timeline.Tiles 0 P.report.timeline.segments.toList P.report.timeline.cycle ∧
      ∀ s ∈ P.report.timeline.segments.toList, 0 ≤ s.dur := by
  obtain ⟨f, hf⟩ := timeline_divide P
  rw [hf]
  exact ⟨Timeline.divide_tiles _ _ _, Timeline.divide_dur_nonneg _ _ _⟩

/-- The shared timeline has one key more than the picture has steps. -/
theorem timeline_keys (P : MotionPanels) : P.report.timeline.keys = P.stepCount + 1 :=
  P.timelineOn_keys _

/-- Each animation element that the plan of a panel builds has the timing of the shared timeline
of the picture. These elements are built by `MotionPlan.anim`: the turns, slides,
counter-rotations, opacities and morphs of each panel, and the seam. Each element of the SVG of
the picture is built in this way. That this is true is how the writer is written, not a theorem.
Thus all of the elements run on one clock. -/
theorem panel_anim_eq (P : MotionPanels) {pr : PanelReport} (hp : pr ∈ P.report.panels)
    {tag : String} {head : Array (String × String)} {vals : Array String} {n : Node}
    (h : pr.plan.anim tag head vals = some n) :
    n = el tag (head ++ #[("values", ";".intercalate vals.toList)] ++
      Smil.smilTiming P.report.timeline) := by
  rw [MotionPlan.anim_eq pr.plan h, (P.report_timeline hp).1]

end MotionPanelsReport

namespace MotionPanels

variable (P : MotionPanels)

/-- The messages of the picture's problems (`MotionPanelsReport.checkMessages`). -/
def checkMessages : Array String := P.report.checkMessages

/-- True if the picture's problems stop it (`MotionPanelsReport.problemsFail`). -/
def problemsFail : Bool := P.report.problemsFail

/-- The picture's animated SVG, or the messages of the errors that stop it
(`MotionPanelsReport.svg?`). -/
def svg? : Except (Array String) String := P.report.svg?

/-- The picture as an `Animation`, or the messages of the errors that stop it
(`MotionPanelsReport.animation?`). -/
def animation? (fps : Nat := 30) : Except (Array String) Animation := P.report.animation? fps

/-- The picture's animated SVG, whatever its problems (`MotionPanelsReport.toSvgUnchecked`). -/
def toSvgUnchecked : String := P.report.toSvgUnchecked

end MotionPanels

end PILean.Plane
