/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Svg.Inert
import PILean.Trust.SceneFigure
import PILeanTest.SceneWeb

/-!
# Checks of scenes as figures

The files of a scene marked `@[figure]` (`PILean.Trust.SceneFigure`): their names, that they are
inert SVG, that the picture for a page (`InlineSvg.ofSheet`) shows the scene at its boundaries in
both themes, and that a scene that cannot be drawn gives its reason in every file. Planted defects
of the picture for a page must be noticed.

## Main definitions

* `SceneFigure.checks`: the checks, with what each shows.
-/

namespace PILeanTest.SceneFigure

open PILean PILean.Picture PILean.Scene PILean.Trust

/-- A square that moves, with two pause points. -/
def moves : Scene Rat where
  title := "A square moves"
  stage := [box (-1, -1) (1, 1) |>.tint |>.named "square"]
  play := [pause "a" "One.", slide "square" (2, 0), pause "b" "Two.", slide "square" (0, 1)]

/-- A scene with a problem: no object has the name. -/
def broken : Scene Rat := { moves with play := [pause "a" "One.", slide "disk" (2, 0)] }

/-- What is wrong with the picture `i` of a page as the scene `s` at its boundaries. -/
def wrong (s : Scene Rat) (i : InlineSvg) : List String :=
  let root := Svg.el "svg" #[] #[Svg.el "g"
    #[("transform", s!"translate({fmtNum (-i.width / 2)} {fmtNum (-i.height / 2)})")] i.nodes]
  (s.boundaries.filter (· < s.dur)).flatMap fun t =>
    [(false, Theme.light), (true, Theme.dark)].filterMap fun (dark, theme) =>
      match SceneWeb.seenInFile root dark (Exact.toFloat t) with
      | .error e => some s!"at {t}: {e}"
      | .ok seen => (SceneWeb.difference? 100000 seen.toList
          (SceneWeb.seenInPicture (s.at t) theme).toList).map fun e => s!"at {t}: {e}"

/-- The checks. -/
def checks (_ : Unit) : Array (String × Bool) := Array.map (fun (ok, what) => (what, ok)) <|
  List.toArray <|
  let out := ToOutputs.outputs moves
  let text := fun (o : Output) => match o.bytes () with
    | .ok b => (String.fromUTF8? b).getD ""
    | .error _ => ""
  let names := ["", "-live", "-poster", "-poster-dark", "-key-0", "-key-0-dark", "-key-1",
    "-key-1-dark"]
  [(out.toList.map (·.name) == names, "scene figure: a scene has its files"),
   (out.all fun o => !(text o).isEmpty && (Svg.inertProblem? (text o)).isNone,
    "scene figure: every file is inert SVG"),
   ((out.map fun o => (o.scenePage ()).isSome).toList == true :: List.replicate 7 false,
    "scene figure: the first file has what a page needs"),
   ((ToOutputs.outputs broken).toList.map (·.name) == names.take 6 &&
      (ToOutputs.outputs broken).all fun o => (o.scenePage ()).isNone && match o.bytes () with
        | .ok _ => false
        | .error e => (e.splitOn "disk").length > 1,
    "scene figure: a scene with a problem gives the reason in every file")] ++
  match moves.web with
  | .error e => [(false, s!"scene figure: {e}")]
  | .ok w =>
    let i := InlineSvg.ofSheet w.sheet
    let styles := i.nodes.filter fun | .element "style" .. => true | _ => false
    let bare := { i with nodes := i.nodes.filter fun | .element "style" .. => false | _ => true }
    let unmoved := { i with nodes := i.nodes.map fun
      | .element "g" _ kids => .element "g" #[] kids
      | n => n }
    let start := match w.poster with | p => InlineSvg.ofSheet p
    [((wrong moves i).isEmpty, s!"scene figure: the page's picture is the scene ({wrong moves i})"),
     (i.width == w.width && i.height == w.height && styles.size == 1,
      "scene figure: the page's picture has the size of the scene and one style sheet"),
     (!(wrong moves bare).isEmpty, "scene figure: a picture without its style sheet is noticed"),
     (!(wrong moves unmoved).isEmpty, "scene figure: a picture that is not moved is noticed"),
     (!(wrong moves start).isEmpty, "scene figure: a still in place of the picture is noticed")]

end PILeanTest.SceneFigure
