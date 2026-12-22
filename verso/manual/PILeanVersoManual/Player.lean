/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Verso.Output.Html
import PILean.Trust.SceneFigure
import PILeanVersoManual.Inline

/-!
# The page player

An animated picture of a page (a *film*) has controls: play and pause, a scrub bar with the steps
marked, previous and next step, replay, and the caption of the current step. This module holds
what the player must know of a film, whichever source it has, and the player's markup, script and
stylesheet.

* **Data.** A `Film` is the moving picture (`InlineSvg`, with the colors of its dark theme) and its
  narrow rendition, the length of its cycle, the part of the cycle the scrub bar covers, its steps
  (`FilmStep`: name, time, start, caption, still) and its poster. Every animation of the picture
  runs on one clock, the clock of its `svg` element, and repeats after `duration`. All times are
  exact. `Film.ofMotion` is the film of a motion of plane figures, `Film.ofWeb` that of a scene.
  `FilmStep.ofPauses` makes the steps of a film that has pause points only.
* **Markup.** `playerHtml` writes the controls with the attribute `hidden`, so that a page without
  scripts shows none; the captions are text of the page, escaped by the page's writer. A caption
  of a scene can have formulas between dollar signs (`FilmStep.math`): LeAnTeX sets each as an
  outline in the color of the text (`formulaHtml`), so that it needs no script and no font.
* **Script.** `pilean-player.js` (`playerJs`, a file of the site, loaded deferred; no network, no
  `eval`, no `innerHTML`) shows the controls and moves the clock of the `svg` elements with
  `pauseAnimations`, `unpauseAnimations` and `setCurrentTime`. A film starts when half of it is in
  view and pauses when less than a quarter is. While motion is off (the root's
  `data-motion="reduce"` or the reader's `prefers-reduced-motion: reduce`) it waits on its poster,
  and moves only when the reader asks.

## Main definitions

* `FilmStep`, `FilmStep.ofPauses`, `Film`, `Film.problem?`, `Film.ofMotion`, `Film.ofWeb`
* `captionRuns?`, `captionHtml`, `captionWords`: a caption with formulas
* `playerHtml`, `playerJs`, `playerCss`
-/

namespace PILeanVerso

open PILean PILean.Trust
open Verso.Output (Html)

/-! ### What the player must know -/

/-- One step of a film: a moment at which the picture stands for something, with its caption. -/
structure FilmStep where
  /-- The name of the step, unique in the film if it is not empty (a scene's pause point). -/
  name : String := ""
  /-- The step's moment, in seconds from the start of the cycle: where its mark is on the scrub
  bar, and where the previous and next buttons stop. The picture there is the step's still. -/
  time : Rat
  /-- When the step begins, in seconds from the start of the cycle: just after it, and up to the
  start of the next step, its caption is shown. It may be the moment of the step before. -/
  start : Rat
  /-- The caption. It is text, not markup. -/
  caption : String := ""
  /-- True if the parts of the caption between dollar signs are formulas (`captionRuns?`). -/
  math : Bool := false
  /-- The suffix of the files of the step's still, without the leading `-` (`key-2` for
  `d-key-2.svg`, `d-key-2-dark.svg` and `d-narrow-key-2.svg`). -/
  still : String := ""
deriving Inhabited, Repr, BEq

/-- The steps of a film that has pause points only, each given by its name, time, caption and the
suffix of its still, in the order of the times: a step begins where the pause point before it is,
the first one at `first`. -/
def FilmStep.ofPauses (pauses : Array (String × Rat × String × String)) (first : Rat := 0) :
    Array FilmStep :=
  pauses.mapIdx fun i (name, time, caption, still) =>
    let start := if i = 0 then first else ((pauses[i - 1]?).map (·.2.1)).getD first
    { name, time, start, caption, still }

/-- What a page must have to show an animated picture with the player. -/
structure Film where
  /-- The moving picture, with the colors of its dark theme. -/
  wide : InlineSvg
  /-- Its rendition for small screens, on the same times. -/
  narrow : Option InlineSvg := none
  /-- The length of the cycle, in seconds: the `dur` of every animation of the picture. -/
  duration : Rat
  /-- The first moment that the scrub bar covers. The part of the cycle before it (a fade in) is
  played, but the film never stands there. -/
  first : Rat := 0
  /-- The last moment that the scrub bar covers, likewise. -/
  last : Rat := duration
  /-- The steps, in order. -/
  steps : Array FilmStep := #[]
  /-- The moment of the poster, in seconds from the start of the cycle. -/
  poster : Rat := 0
  /-- The suffix of the files of the poster's still, without the leading `-`. -/
  posterStill : String := "poster"
  /-- The number of decimals with which the page has the film's times. -/
  decimals : Nat := 4
deriving Inhabited

/-- The parts of a caption with formulas between dollar signs, in order: true with the source of a
formula, false with a text. `\$` is a dollar sign of the text. `none` when a formula is not closed
or is empty. -/
def captionRuns? (caption : String) : Option (Array (Bool × String)) :=
  -- a character that no caption has stands for `\$`
  let parts := ((caption.replace "\\$" "\x00").splitOn "$").toArray
  if parts.size % 2 = 0 then none
  else
    let runs := parts.mapIdx fun i p =>
      if i % 2 == 1 then (true, p.replace "\x00" "\\$") else (false, p.replace "\x00" "$")
    if runs.any fun (isMath, p) => isMath && p.trimAscii.isEmpty then none
    else some (runs.filter fun (_, p) => !p.isEmpty)

/-- The size, in the unit of its outline, at which `formulaHtml` sets a formula. -/
def formulaSize : Rat := 100

/-- The formula `tex` set by LeAnTeX at the size `formulaSize`, or why it cannot be set. -/
def setFormula (tex : String) : Except String TextSet :=
  match TextEngine.tex.set? with
  | some set => set ("$" ++ tex ++ "$") { size := formulaSize }
  | none => .error "the text engine sets no formulas"

/-- What is wrong with the caption of a step, if anything: a formula that is not closed, or that
LeAnTeX cannot set. -/
def FilmStep.captionProblem? (s : FilmStep) : Option String :=
  if !s.math then none
  else match captionRuns? s.caption with
    | none => some s!"the caption \"{s.caption}\" has a dollar sign that closes no formula"
    | some runs => runs.findSome? fun (isMath, t) =>
      if !isMath then none else match setFormula t with
        | .ok _ => none
        | .error e => some s!"the formula ${t}$ of the caption \"{s.caption}\" cannot be set: {e}"

/-- True if there is something to play: the scrub bar covers more than one moment. Without it a
page shows the picture without controls. -/
def Film.playable (f : Film) : Bool := f.first < f.last

/-- Why the player cannot show the film, if it cannot: the scrub bar must lie in the cycle, the
poster and the steps on the bar, each step's moment between its start and the start of the next
one, the names of the steps must differ, and the formulas of the captions must be set. -/
def Film.problem? (f : Film) : Option String := Id.run do
  if f.first < 0 || f.last < f.first || f.duration < f.last then
    return some s!"the scrub bar ({f.first} to {f.last}) is not in the cycle (0 to {f.duration})"
  if f.poster < f.first || f.last < f.poster then
    return some s!"the poster ({f.poster}) is not on the scrub bar ({f.first} to {f.last})"
  let mut names : Array String := #[]
  for h : i in [0:f.steps.size] do
    let s := f.steps[i]
    let stop := ((f.steps[i + 1]?).map (·.start)).getD f.last
    if s.start < f.first || s.time < s.start || stop < s.time || f.last < s.time then
      return some s!"step {i + 1} (from {s.start}, at {s.time}) is out of order"
    if !s.name.isEmpty then
      if names.contains s.name then return some s!"two steps are named {s.name}"
      names := names.push s.name
    if let some why := s.captionProblem? then return some why
  return none

/-- The film of a motion of plane figures (`main`, and `narrow` for its narrow rendition, on the
same timeline). Its steps are the keys that are stills. The moment of a step is the middle of the
part of its key's rest in which the key is shown still, after the rest's fades
(`Timeline.restTime`). A step begins when the rest on the still before it ends, so that its caption
is shown while the picture moves to its key. The scrub bar leaves out the fades of the seam: at
the ends of the cycle they show an empty picture. -/
def Film.ofMotion (main : MotionData) (narrow : Option MotionData := none) : Film := Id.run do
  let sum := fun (ds : Array Rat) => ds.foldl (· + ·) 0
  let cycle := main.summary.cycle
  let seam := max 0 ((cycle - sum (main.rests.map (·.duration)) -
    sum (main.steps.map (·.duration))) / 2)
  -- the moment and the end of the rest on each key
  let mut rests : Array (Rat × Rat) := #[]
  let mut t := seam
  for r in main.rests do
    let fades := r.fades.foldl (init := 0) fun a m => match m.window with
      | some (_, b) => max a b
      | none => a
    let stop := t + r.duration
    rests := rests.push ((t + fades + stop) / 2, stop)
    t := stop + ((main.steps[rests.size - 1]?).map (·.duration)).getD 0
  let key := fun (i : Nat) => main.stillKeys.getD i i
  let steps := main.stills.stepCaptions.mapIdx fun i caption =>
    let start := if i = 0 then seam else ((rests[key (i - 1)]?).map (·.2)).getD seam
    { time := ((rests[key i]?).map (·.1)).getD start, start, caption, still := s!"key-{key i}" }
  return {
    wide := main.live, narrow := narrow.map (·.live), duration := cycle, first := seam,
    last := cycle - seam, steps,
    poster := ((steps[main.stills.poster]?).map (·.time)).getD seam
    posterStill := s!"key-{key main.stills.poster}" }

/-- The time `t` rounded up to a hundredth of a millisecond, at most `last`: a time of a scene as a
page has it. The picture of a scene can jump at a pause point, where one clip ends and the next one
starts, and is then the new one, so the page's time must not be before it. Where a clip starts with
a jump just after the pause point, the file shows the picture of the pause point for
`Scene.startRest` more, five times as long as the rounding. -/
def seekTime (t last : Rat) : Rat := min last ((t * 100000).ceil / 100000)

/-- The film of a scene, from its web output: the picture that a page moves (`WebData.live`), on
the scene's own clock. The scrub bar covers the scene, from 0 to `WebData.dur`; the rest on the last
picture and the way back to the first one (`WebData.cycle`) are played, but the film never stands
there. The steps are the pause points, with their captions, whose formulas are between dollar
signs, and their stills `key-k`. The poster is that of the scene. The narrow rendition is left out:
a scene has none. -/
def Film.ofWeb (w : Scene.WebData) : Film :=
  let last := min w.cycle ((w.dur * 100000).ceil / 100000)
  let steps := FilmStep.ofPauses <| w.pauses.mapIdx fun i p =>
    (p.name, seekTime p.time last, p.caption, s!"key-{i}")
  { wide := InlineSvg.ofSheet w.sheet, duration := w.cycle, last
    steps := steps.map ({ · with math := true })
    poster := seekTime w.posterTime last, decimals := 6 }

/-! ### Markup -/

/-- What the page says of step `k` (from 0) of `n`: `Step 3 of 5: caption`. -/
def filmStepText (caption : String) (k n : Nat) : String := s!"Step {k + 1} of {n}: {caption}"

/-- A formula as a part of a line of text: the outline that LeAnTeX sets, in the color of the text
and at its size, with its source as its name. The box of the drawing ends at the baseline, and what
is below it is drawn outside of the box, so that the formula stands on the line without a style. -/
def formulaHtml (tex : String) : Html :=
  match setFormula tex with
  | .error _ => .text s!"${tex}$"
  | .ok t =>
    let w := Exact.toFloat t.width
    let h := Exact.toFloat t.height
    let em := fun (x : Float) => fmtNum (x / Exact.toFloat formulaSize) 4 ++ "em"
    let shape := t.shape.get
    .element "span" #[("class", "pilean-formula"), ("role", "math"), ("aria-label", tex)]
      (.element "svg" #[("aria-hidden", "true"), ("focusable", "false"), ("overflow", "visible"),
          ("viewBox", s!"0 {fmtNum (-h)} {fmtNum w} {fmtNum h}"), ("width", em w),
          ("height", em h)]
        (.element "path" #[("d", Svg.pathData shape.fill), ("fill", "currentColor")] .empty))

/-- The caption of a step as a part of the page, its formulas set (`formulaHtml`), after `lead`. -/
def FilmStep.captionHtml (s : FilmStep) (lead : String := "") : Html :=
  match if s.math then captionRuns? s.caption else none with
  | none => .text (lead ++ s.caption)
  | some runs =>
    if !runs.any (·.1) then .text (lead ++ String.join (runs.map (·.2)).toList) else
    .seq (#[Html.text lead] ++ runs.map fun (isMath, t) =>
      if isMath then formulaHtml t else .text t)

/-- The caption of a step as words, with the source of each formula. -/
def FilmStep.captionWords (s : FilmStep) : String :=
  match if s.math then captionRuns? s.caption else none with
  | none => s.caption
  | some runs => String.join (runs.map (·.2)).toList

/-- A time in seconds as an attribute, by default to a tenth of a millisecond. -/
def timeAttr (t : Rat) (decimals : Nat := 4) : String := fmtNum (Exact.toFloat t) decimals

/-- The controls of the film `f`, called `name` on the page (`Figure 2.1`): a group with the
attribute `hidden` (without scripts there is nothing to control), holding

* the buttons (play and pause, previous step, next step, replay) and the scrub bar, a slider over
  a drawing of the bar with one mark at the moment of every step;
* the captions of the steps, one shown at a time, each with the step's start and moment in
  seconds (`data-start`, `data-time`) and, if it has one, its name (`data-name`); a caption with
  formulas has its words too, for the status region (`data-say`);
* a status region, empty until the reader asks for a step.

The group carries the film's times (`data-duration`, `data-first`, `data-last`, `data-poster`).
Without steps there are no captions and no step buttons. -/
def playerHtml (f : Film) (name : String) : Html :=
  let timeAttr := fun (t : Rat) => PILeanVerso.timeAttr t f.decimals
  let button := fun (action label : String) (icon : String) =>
    Html.element "button" #[("type", "button"), ("data-action", action), ("aria-label", label),
      ("title", label)] (.raw icon)
  let across := fun (t : Rat) => fmtNum (Exact.toFloat ((t - f.first) / (f.last - f.first) * 100)) 3
  let marks := String.join (f.steps.toList.map fun s =>
    s!"<circle class=\"pilean-player-mark\" cx=\"{across s.time}%\" cy=\"50%\" r=\"3\"/>")
  let track := s!"<svg class=\"pilean-player-track\" aria-hidden=\"true\" focusable=\"false\">\
    <rect class=\"pilean-player-rail\" x=\"0\" y=\"50%\" width=\"100%\" height=\"2\" \
    transform=\"translate(0 -1)\"/>\
    <rect class=\"pilean-player-fill\" x=\"0\" y=\"50%\" width=\"0%\" height=\"2\" \
    transform=\"translate(0 -1)\"/>{marks}</svg>"
  let steps := if f.steps.isEmpty then Html.empty else .seq #[
    button "prev" "Previous step" (iconSvg "M3.5 3h1.8v10H3.5zM12.5 3v10L5.8 8z"),
    button "next" "Next step" (iconSvg "M10.7 3h1.8v10h-1.8zM3.5 3v10l6.7-5z")]
  let captions := if f.steps.isEmpty then Html.empty else
    .element "div" #[("class", "pilean-player-captions")] (.seq (f.steps.mapIdx fun i s =>
      .element "p" (#[("class", "pilean-player-caption"), ("data-start", timeAttr s.start),
          ("data-time", timeAttr s.time)] ++
          (if s.name.isEmpty then #[] else #[("data-name", s.name)]) ++
          if s.captionWords == s.caption then #[]
          else #[("data-say", filmStepText s.captionWords i f.steps.size)])
        (s.captionHtml (filmStepText "" i f.steps.size))))
  .element "div" #[("class", "pilean-player"), ("hidden", ""), ("role", "group"),
      ("aria-label", s!"{name}, controls"), ("data-duration", timeAttr f.duration),
      ("data-first", timeAttr f.first), ("data-last", timeAttr f.last),
      ("data-poster", timeAttr f.poster)] (.seq #[
    .element "div" #[("class", "pilean-player-bar")] (.seq #[
      button "play" "Play" (iconSvg "M4 2.5v11L13 8z" "pilean-icon-play" ++
        iconSvg "M3.5 2.5h3v11h-3zm6 0h3v11h-3z" "pilean-icon-pause"),
      .element "span" #[("class", "pilean-player-scrub")] (.seq #[.raw track,
        .element "input" #[("type", "range"), ("min", timeAttr f.first), ("max", timeAttr f.last),
          ("step", "any"), ("value", timeAttr f.first),
          ("aria-label", s!"Position in the animation of {name}")] .empty]),
      steps,
      button "replay" "Replay from the start"
        (iconSvg "M8 3a5 5 0 1 1-5 5h1.5A3.5 3.5 0 1 0 8 4.5zM8 .9v5.7L4.4 3.75z")]),
    captions,
    .element "span" #[("class", "pilean-player-status"), ("role", "status"),
      ("aria-live", "polite"), ("aria-atomic", "true")] .empty])

/-! ### Script and stylesheet -/

/-- The script of the player (see the module docstring), the file `pilean-player.js`. -/
def playerJs : String := include_str "../static/pilean-player.js"

/-- The stylesheet of the player: a quiet row of controls, as wide as a line of text at most,
with the caption of the current step below it. The captions lie over each other in one cell, so
that the page does not move when the step changes. -/
def playerCss : String := include_str "../static/pilean-player.css"

end PILeanVerso
