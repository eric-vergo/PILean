/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanVersoManual.Common

/-!
# Scenes in a plain HTML page

A page that is not a Verso document shows a scene with the same player and the same markup
(`PILeanVersoManual.Player`, `filmHtml`):

* `sceneFigure` is the `figure` element of a scene: the moving picture, the controls and the
  stills, all inline, so that nothing is fetched;
* `sceneHead` is what the `head` of such a page needs once: the stylesheets and the player's
  script;
* `scenePage` is a whole page, one file, with a figure and a caption for each scene.

As in a Verso page, the stills with their captions are what a reader sees in print and with reduced
motion where scripts do not run, and they are below the moving picture where scripts are off.

Such a page needs a text for a reader who cannot see the scene: its description or its title.
`pageScene` refuses a scene that has neither, and a caption whose formulas cannot be set, before it
computes the film, which takes much longer than all the rest.

A plain page has no typesetter of formulas: LeAnTeX sets those of the captions as outlines
(`SetFormulas.outline`), so that they need no script and no font.

The page needs a content policy that allows its own `style` and `script` elements
(`'unsafe-inline'`, or the hash of each), or none.

## Main definitions

* `PageScene`: a scene of a page, with its caption and its text alternative; `pageScene` makes one
  from a scene.
* `formulaHtml`, `SetFormulas.outline`: the formulas of captions as outlines.
* `sceneFigure`, `sceneHead`, `scenePage`.
-/

namespace PILeanVerso

open PILean PILean.Trust
open Verso.Output (Html)

/-! ### Formulas as outlines -/

/-- The size, in the unit of its outline, at which `formulaHtml` sets a formula. -/
def formulaSize : Rat := 100

/-- The formula `tex` set by LeAnTeX at the size `formulaSize`, or why it cannot be set. -/
def setFormula (tex : String) : Except String TextSet :=
  match TextEngine.tex.set? with
  | some set => set ("$" ++ tex ++ "$") { size := formulaSize }
  | none => .error "the text engine sets no formulas"

/-- What is wrong with the caption of a step of a plain page, if anything: a formula that is not
closed, or that LeAnTeX cannot set. -/
def FilmStep.outlineProblem? (s : FilmStep) : Option String :=
  s.captionProblem? <|> s.runs.findSome? fun (isMath, t) =>
    if !isMath then none else match setFormula t with
      | .ok _ => none
      | .error e => some s!"the formula ${t}$ of the caption \"{s.caption}\" cannot be set: {e}"

/-- A formula as a part of a line of text: the outline that LeAnTeX sets, in the color of the text
and at its size, named by its words (`formulaWords`). The box of the drawing ends at the baseline,
and what is below it is drawn outside of the box, so that the formula stands on the line without a
style. -/
def formulaHtml (tex : String) : Html :=
  match setFormula tex with
  | .error _ => .text (formulaWords tex)
  | .ok t =>
    let w := Exact.toFloat t.width
    let h := Exact.toFloat t.height
    let em := fun (x : Float) => fmtNum (x / Exact.toFloat formulaSize) 4 ++ "em"
    let shape := t.shape.get
    .element "span" #[("class", "pilean-formula"), ("role", "math"),
        ("aria-label", formulaWords tex)]
      (.element "svg" #[("aria-hidden", "true"), ("focusable", "false"), ("overflow", "visible"),
          ("viewBox", s!"0 {fmtNum (-h)} {fmtNum w} {fmtNum h}"), ("width", em w),
          ("height", em h)]
        (.element "path" #[("d", Svg.pathData shape.fill), ("fill", "currentColor")] .empty))

/-- The formulas of a film as outlines (`formulaHtml`). -/
def SetFormulas.outline : SetFormulas := { html := fun _ tex => formulaHtml tex }

/-! ### The page -/

/-- The stills of the scene `w` inline, in the page's element `base`: each has both themes in its
own style sheet. -/
def FilmStills.inline (base : String) (w : Scene.WebData) : FilmStills :=
  { picture := fun still place _ =>
      let sheet := if still == "poster" then some w.poster else
        ((still.dropPrefix "key-").toString.toNat?.bind (w.pauses[·]?)).map (·.still)
      match sheet with
      | none => .empty
      | some s => .raw (inlineSvgText s!"{base}-{place}" (InlineSvg.ofSheet s) (fun _ => none) ""
          (attrs := #[("aria-hidden", "true")]))
    width := some w.width.round.toUInt64.toNat }

/-- A scene of a plain page. -/
structure PageScene where
  /-- The web output of the scene. -/
  web : Scene.WebData
  /-- The id of the figure, unique in the page. -/
  id : String
  /-- The caption of the figure, text whose formulas are between dollar signs. -/
  caption : String := ""
  /-- What a reader who cannot see the picture needs to know from it: by default the description of
  the scene, or its title when it has none. -/
  alt : String := if web.description.isEmpty then web.title else web.description
  /-- How the controls name the figure: by default the title of the scene. -/
  name : String := if web.title.isEmpty then "The animation" else web.title
deriving Inhabited

/-- What is wrong with a scene of a page, if anything, as far as it is known without the film: its
id is empty, it has no text alternative, or a caption has a formula that cannot be set. -/
def pageSceneProblem? (id alt : String) (captions : Array String) : Option String :=
  if (domSafe id).isEmpty then some "a scene of a page needs an id"
  else if alt.trimAscii.isEmpty then
    some s!"{id}: the scene has no text alternative: give it a title or a description"
  else
    let step (c : String) : FilmStep := { time := 0, start := 0, caption := c, math := true }
    (captions.findSome? fun c => (step c).outlineProblem?).map fun why =>
      s!"{id}: the player cannot show the scene: {why}"

/-- The scene `s` as a scene of a page, with its film (`Scene.web`), or why it cannot be one. What
the page would refuse without a look at the film is refused before the film is computed: a scene with
neither a description nor a title, and a caption, of the figure or of a pause point, with a formula
that cannot be set (`pageSceneProblem?`). -/
def pageScene {K : Type} [Picture.Scalar K] [Picture.Approx K] [DecidableEq K] (s : Scene K)
    (id : String) (caption : String := "")
    (alt : String := if s.description.isEmpty then s.title else s.description)
    (name : String := if s.title.isEmpty then "The animation" else s.title)
    (opts : Scene.WebOptions := {}) : Except String PageScene := do
  let captions := s.pauses.toArray.map fun (_, _, c) => c
  if let some why := pageSceneProblem? id alt (captions.push caption) then throw why
  let web ← s.web opts
  return { web, id, caption, alt, name }

/-- The `figure` element of a scene, or why there is none: a film that the player cannot show
(`Film.problem?`), a caption with a formula that cannot be set, or no text alternative. -/
def sceneFigure (p : PageScene) : Except String Html := do
  let base := domSafe p.id
  let film := Film.ofWeb p.web
  let caption : FilmStep := { time := 0, start := 0, caption := p.caption, math := true }
  if let some why := pageSceneProblem? p.id p.alt #[] then throw why
  if let some why := film.problem? then throw s!"{p.id}: the player cannot show the scene: {why}"
  if let some why := pageSceneProblem? p.id p.alt ((film.steps.map (·.caption)).push p.caption) then
    throw why
  return .element "figure" #[("class", "pilean-figure pilean-figure-has-motion"), ("id", base)]
    (.seq #[
      .element "div" #[("class", "pilean-figure-frame")]
        (filmHtml s!"{base}-motion" p.name p.alt film (.inline s!"{base}-motion" p.web)
          (fun _ => none) (marks := sceneMarks) (formulas := .outline)),
      if p.caption.isEmpty then .empty
      else .element "figcaption" #[("class", "pilean-figure-caption")]
        (caption.captionHtml "" .outline)])

/-- The rules for stills that are `svg` elements, beside those of `motionCss` for files. -/
def inlineStillCss : String :=
  ".pilean-motion-stage .pilean-motion-still svg{position:absolute;inset:0;display:block;\
    width:100%;height:100%}\
  .pilean-motion-keys .pilean-motion-key-pic svg{display:block;max-width:100%;height:auto;\
    margin:0 auto}"

/-- What the `head` of a plain page with scenes needs, once: the stylesheets of figures, inline
pictures, motions and the player, and the player's script. -/
def sceneHead : Html :=
  .seq #[.element "style" #[] (.raw ("\n".intercalate
      [figureCss, inlineCss, motionCss, inlineStillCss, playerCss])),
    .element "script" #[] (.raw playerJs)]

/-- The look of a whole page (`scenePage`): one column of text, in the reader's color scheme. -/
def scenePageCss : String :=
  ":root{color-scheme:light dark}\
  html[data-theme=\"light\"]{color-scheme:light}html[data-theme=\"dark\"]{color-scheme:dark}\
  body{max-width:60rem;margin:2rem auto;padding:0 1rem;font:1rem/1.5 Georgia,serif}"

/-- A whole page, one file that needs nothing else: the title, and a figure for each scene, in
order; or why there is none: a scene that has no figure (`sceneFigure`), or two with one id. -/
def scenePage (title : String) (scenes : Array PageScene) : Except String String := do
  let ids := (scenes.map (domSafe ·.id)).toList
  if let some i := ids.find? fun i => 1 < ids.count i then
    throw s!"two scenes of the page have the id {i}"
  let figures ← scenes.mapM sceneFigure
  let page : Html := .element "html" #[("lang", "en")] (.seq #[
    .element "head" #[] (.seq #[
      .element "meta" #[("charset", "utf-8")] .empty,
      .element "meta" #[("name", "viewport"), ("content", "width=device-width, initial-scale=1")]
        .empty,
      .element "title" #[] (.text title),
      .element "style" #[] (.raw scenePageCss), sceneHead]),
    .element "body" #[] (.element "main" #[] (.seq (#[.element "h1" #[] (.text title)] ++
      figures)))])
  return "<!DOCTYPE html>\n" ++ page.render ++ "\n"

end PILeanVerso
