/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Figure

/-!
# Scenes as figures

A scene (`PILean.Scene`) marked `@[figure]` is written to these files, all of them drawn from one
`WebData` (`Scene.web`):

* `""`: the animated SVG file (`WebData.svg`). It plays by itself, has both themes and shows the
  poster under reduced motion.
* `-live`: the animated picture for a page with a player (`WebData.live`), as the page has it
  (`InlineSvg.ofSheet`): without the poster and without the rule for reduced motion. A site check
  compares the page's picture with this file.
* `-poster` and `-poster-dark`: the still that stands for the scene where nothing moves.
* `-key-k` and `-key-k-dark`: the still of the pause point `k`, from 0.

The output `""` carries the `WebData` for a page (`Output.scenePage`). A scene that `Scene.web`
refuses has the same files, and each is the reason as an error.

`SceneFigure` is a scene with the options of its web output.

## Main definitions

* `InlineSvg.ofSheet`: a sheet as a picture that a page puts inline.
* `SceneFigure`, `sceneOutputs`, and the instances of `ToOutputs` for `SceneFigure` and `Scene`.
-/

namespace PILean.Trust

open Scene (Sheet WebData WebOptions)

/-- The sheet as a picture that a page puts inline: its style sheet, and its page, definitions and
drawing with the origin at the top left corner of the picture instead of its center. It has no
poster, and no title: the page gives the picture its text alternative. The picture has both themes
in its own style sheet (`Scene.Mode.auto`), so a page has no theme rules to add. -/
def InlineSvg.ofSheet (s : Sheet) (mode : Scene.Mode := .auto) : InlineSvg :=
  let kids := match ({ s with title := "", description := "" } : Sheet).root mode false with
    | .element _ _ kids => kids
    | .text _ => #[]
  let isStyle : Svg.Node → Bool := fun
    | .element "style" .. => true
    | _ => false
  { width := s.width, height := s.height
    nodes := kids.filter isStyle ++ #[Svg.el "g"
      #[("transform", s!"translate({fmtNum (s.width / 2)} {fmtNum (s.height / 2)})")]
      (kids.filter (!isStyle ·))] }

/-- A scene with the options of its web output. -/
structure SceneFigure (K : Type) where
  /-- The scene. -/
  scene : Scene K
  /-- The options. -/
  options : WebOptions := {}

/-- The files of a scene whose web output is `web` and which has `pauses` pause points (see the
module docstring), drawn with the text engine named `engine`. -/
def sceneOutputs (web : Except String WebData) (pauses : Nat) (engine : String) : Array Output :=
  let file := fun (name : String) (text : WebData → Option String) =>
    let made := web.bind fun w => match text w with
      | some t => .ok t.toUTF8
      | none => .error s!"the scene has no still {name}"
    ({ name, format := .svg, bytes := fun _ => made, textEngine := engine
       spec := match made with
        | .ok b => b
        | .error e => e.toUTF8 } : Output)
  let still := fun (name : String) (sheet : WebData → Option Sheet) =>
    #[file name fun w => (sheet w).map (·.toSvg .light),
      file (name ++ "-dark") fun w => (sheet w).map (·.toSvg .dark)]
  #[{ file "" fun w => some w.svg with scenePage := fun _ => web.toOption },
    file "-live" fun w => some (InlineSvg.ofSheet w.sheet).document] ++
  still "-poster" (some ·.poster) ++
  (Array.range pauses).flatMap fun k => still s!"-key-{k}" fun w => (w.pauses[k]?).map (·.still)

/-- Scenes with options: the files of `sceneOutputs`. -/
instance {K : Type} [Picture.Scalar K] [Picture.Approx K] [DecidableEq K] :
    ToOutputs (SceneFigure K) where
  outputs f :=
    sceneOutputs (f.scene.web f.options) f.scene.pauses.length f.options.engine.id

/-- Scenes: the files of `sceneOutputs`, with the default options. -/
instance {K : Type} [Picture.Scalar K] [Picture.Approx K] [DecidableEq K] :
    ToOutputs (Scene K) where
  outputs s := ToOutputs.outputs ({ scene := s } : SceneFigure K)

end PILean.Trust
