/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Verso.Output.Html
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
  exact. `Film.ofMotion` is the film of a motion of plane figures. `FilmStep.ofPauses` makes the
  steps of a film that has pause points only.
* **Markup.** `playerHtml` writes the controls with the attribute `hidden`, so that a page without
  scripts shows none; the captions are text of the page, escaped by the page's writer.
* **Script.** `pilean-player.js` (`playerJs`, a file of the site, loaded deferred; no network, no
  `eval`, no `innerHTML`) shows the controls and moves the clock of the `svg` elements with
  `pauseAnimations`, `unpauseAnimations` and `setCurrentTime`. A film starts when half of it is in
  view and pauses when less than a quarter is. While motion is off (the root's
  `data-motion="reduce"` or the reader's `prefers-reduced-motion: reduce`) it waits on its poster,
  and moves only when the reader asks.

## Main definitions

* `FilmStep`, `FilmStep.ofPauses`, `Film`, `Film.problem?`, `Film.ofMotion`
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
deriving Inhabited

/-- True if there is something to play: the scrub bar covers more than one moment. Without it a
page shows the picture without controls. -/
def Film.playable (f : Film) : Bool := f.first < f.last

/-- Why the player cannot show the film, if it cannot: the scrub bar must lie in the cycle, the
poster and the steps on the bar, each step's moment between its start and the start of the next
one, and the names of the steps must differ. -/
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

/-! ### Markup -/

/-- What the page says of step `k` (from 0) of `n`: `Step 3 of 5: caption`. -/
def filmStepText (caption : String) (k n : Nat) : String := s!"Step {k + 1} of {n}: {caption}"

/-- A time in seconds as an attribute, to a tenth of a millisecond. -/
def timeAttr (t : Rat) : String := fmtNum (Exact.toFloat t) 4

/-- The controls of the film `f`, called `name` on the page (`Figure 2.1`): a group with the
attribute `hidden` (without scripts there is nothing to control), holding

* the buttons (play and pause, previous step, next step, replay) and the scrub bar, a slider over
  a drawing of the bar with one mark at the moment of every step;
* the captions of the steps, one shown at a time, each with the step's start and moment in
  seconds (`data-start`, `data-time`) and, if it has one, its name (`data-name`);
* a status region, empty until the reader asks for a step.

The group carries the film's times (`data-duration`, `data-first`, `data-last`, `data-poster`).
Without steps there are no captions and no step buttons. -/
def playerHtml (f : Film) (name : String) : Html :=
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
          (if s.name.isEmpty then #[] else #[("data-name", s.name)]))
        (.text (filmStepText s.caption i f.steps.size))))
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
