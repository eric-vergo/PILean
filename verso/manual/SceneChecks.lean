/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import ManualExample.Scenes
import PILeanTest.SceneWeb
import PILeanVersoManual

/-!
# Checks of scenes in pages

What the web output of a scene (`Scene.WebData`) says must be what the page's player has
(`Film.ofWeb`, `filmHtml`). `rules` has one check for each part of that contract, on a scene as it
is shown (`Shown`): the ends of the bar, the clock, the loop, the pause points, the poster, the
pictures at the times that the page has, the captions and the stills. `defects` has planted defects,
at least one for each rule, and each must fail the rule that it names.

The pictures are compared without a browser, by the functions of `PILeanTest.SceneWeb`: the page's
picture at the time that the page's text has, read as a browser reads it (a single-precision
number), against the picture of the scene at the exact time.

## Main definitions

* `Shown`, `rules`, `defects`, `filmChecks`, `plainChecks`, `checks`.
* `sitePage`: what the page of a site that shows a scene must have.
* `writePlain`: a plain page with the scenes, for a browser.
-/

namespace SceneChecks

open PILean PILean.Picture PILean.Scene PILean.Trust PILean.Anim PILeanVerso
open PILeanTest.SceneWeb (seenInFile seenInPicture difference?)

/-- True if `t` contains `s`. -/
def has (t s : String) : Bool := (t.splitOn s).length > 1

/-- The number of places of `s` in `t`. -/
def count (t s : String) : Nat := (t.splitOn s).length - 1

/-- A scene whose pause points are at times that are no decimals, the first two at a jump: a change
that takes no time is over at the time of the pause point before it, so the large square is gone
at the first one, and at the second one it is back and the small one is gone. -/
def jumps : Scene Rat where
  title := "Jumps at thirds"
  stage := [box (-1, -1) (1, 1) |>.tint |>.named "square",
    box (2, 0) (3, 1) |>.tint |>.named "small"]
  poster := some (5 / 3)
  play :=
    [ wait (1 / 3),
      pause "one" "The small square, $\\frac{1}{3}$ of a second after the start.",
      vanish "square", wait (4 / 3),
      pause "two" "The large square.",
      vanish "small", appear "square", slide "square" (1, 0),
      wait (1 / 3), pause "end" "The \\$ is text." ]

/-- The same scene as a loop: its last picture gives way to the first one after its end. -/
def jumpsAround : Scene Rat := { jumps with loop := some (.crossfade 1) }

/-- A scene as a page shows it. -/
structure Shown where
  /-- The scene. -/
  scene : Scene Rat
  /-- Its web output. -/
  web : WebData
  /-- Its film. -/
  film : Film
  /-- The markup of the figure in a plain page. -/
  html : String

/-- The scene as a plain page shows it, with the film `film` in place of its own. -/
def Shown.of (s : Scene Rat) (w : WebData) (film : Film) : Shown :=
  { scene := s, web := w, film
    html := (filmHtml "f" "Figure 1" "alt" film (.inline "f" w) (fun _ => none)
      (marks := sceneMarks) (formulas := .outline)).render }

/-- The numbers of the attribute `name` in the markup, in order. -/
def Shown.numbers (x : Shown) (name : String) : List Float :=
  ((x.html.splitOn s!" {name}=\"").drop 1).filterMap fun p =>
    (Smil.numbers ((p.splitOn "\"").headD ""))[0]?

/-- The parts of the markup that are captions of the class `cls`. -/
def Shown.captions (x : Shown) (cls : String) : List String :=
  ((x.html.splitOn s!"<p class=\"{cls}\"").drop 1).map fun p =>
    let p := (p.splitOn "</p>").headD ""
    ">".intercalate ((p.splitOn ">").drop 1)

/-- The page's picture shows the picture of the scene at the exact time `t` when its clock is set
to the time `at_` of the page's text, in both themes. -/
def Shown.showsAt (x : Shown) (at_ : Float) (t : Rat) : Bool :=
  let i := x.film.wide
  let root := Svg.el "svg" #[] #[Svg.el "g"
    #[("transform", s!"translate({fmtNum (-i.width / 2)} {fmtNum (-i.height / 2)})")] i.nodes]
  [(false, Theme.light), (true, Theme.dark)].all fun (dark, theme) =>
    match seenInFile root dark at_.toFloat32.toFloat with
    | .error _ => false
    | .ok seen =>
      (difference? 100000 seen.toList (seenInPicture (x.scene.at t) theme).toList).isNone

/-- True if the page's time `a` is the exact time `t`, or at most `1/100000` s after it. -/
def onTime (a : Float) (t : Rat) : Bool :=
  let d := a - Exact.toFloat t
  d > -0.0000001 && d < 0.0000105

/-- The contract between the web output of a scene and the player, by the names of its rules. -/
def rules : List (String × (Shown → Bool)) :=
  [("the bar starts at 0", fun x =>
      x.film.first == 0 && x.numbers "data-first" == [0] && x.numbers "min" == [0]),
   ("the bar ends at the scene's duration, not at the end of the cycle", fun x =>
      onTime (Exact.toFloat x.film.last) x.web.dur &&
        (x.numbers "data-last").map (onTime · x.web.dur) == [true] &&
        (x.numbers "max").map (onTime · x.web.dur) == [true]),
   ("the player's cycle is that of every animation of the picture", fun x =>
      x.film.duration == x.web.cycle &&
        (x.numbers "data-duration").map (fmtNum · 6 ++ "s") == [Smil.durText x.web.cycle] &&
        let root := Svg.el "svg" #[] x.film.wide.nodes
        !(Smil.clocks 256 root).isEmpty &&
          (Smil.clocks 256 root).all (·[0]? == some (some (Smil.durText x.film.duration)))),
   ("the film starts again exactly when the scene loops", fun x =>
      let loops := x.scene.loop.isSome
      x.film.loops == loops && has x.html " data-once>" != loops &&
        (animations (.element "g" #[] x.film.wide.nodes)).all fun a =>
          a.contains ("repeatCount", if loops then "indefinite" else "1") &&
            a.contains ("fill", "freeze") != loops),
   ("the steps are the pause points, by name and time", fun x =>
      x.film.steps.map (·.name) == x.web.pauses.map (·.name) &&
        (x.numbers "data-time").length == x.web.pauses.size &&
        ((x.numbers "data-time").zip x.web.pauses.toList).all fun (a, p) => onTime a p.time),
   ("a step begins at the pause point before it, the first one at 0", fun x =>
      let starts := (0 : Rat) :: x.web.pauses.toList.map (·.time)
      (x.numbers "data-start").length == x.web.pauses.size &&
        ((x.numbers "data-start").zip starts).all fun (a, t) => onTime a t),
   ("the poster is that of the scene", fun x =>
      (x.numbers "data-poster").map (onTime · x.web.posterTime) == [true] &&
        x.film.posterStill == "poster"),
   ("at the time that the page has for a pause point, the poster or the end, the picture is the \
      scene's there", fun x =>
      ((x.numbers "data-time").zip x.web.pauses.toList).all (fun (a, p) => x.showsAt a p.time) &&
        (x.numbers "data-poster").all (x.showsAt · x.web.posterTime) &&
        ((x.web.loops && x.web.dur == x.web.cycle) ||
          (x.numbers "data-last").all (x.showsAt · x.web.dur))),
   ("the picture has no poster and no rule for reduced motion of its own", fun x =>
      let text := x.film.wide.document
      !has text Animation.posterClass && !has text "prefers-reduced-motion"),
   ("a caption is that of its pause point, its formulas set", fun x =>
      let formulas := (x.web.pauses.toList.map fun p =>
        (((captionRuns? p.caption).getD #[]).filter (·.1)).size)
      [("pilean-player-caption"), "pilean-motion-key-caption"].all fun cls =>
        let cs := x.captions cls
        cs.length == x.web.pauses.size &&
          (cs.zip (x.web.pauses.toList.zip formulas)).all fun (c, p, n) =>
            count c "<svg" == n && count c "role=\"math\"" == n &&
              ((captionRuns? p.caption).getD #[]).all fun (isMath, t) =>
                has c (if isMath then s!"aria-label=\"{escapeAttr (formulaWords t)}\""
                  else escapeText t)),
   ("the page lists the still of each pause point, or the poster when there is none", fun x =>
      let ids := (((x.html.splitOn "<ol ").getD 1 "").splitOn " id=\"f-key-").drop 1 |>.map fun p =>
        (p.splitOn "\"").headD ""
      (ids.filter fun i => i.all Char.isDigit) ==
          (List.range (max 1 x.web.pauses.size)).map toString &&
        has x.html "id=\"f-still\""),
   ("the player accepts the film, and the markup has its controls once, hidden", fun x =>
      x.film.problem?.isNone && count x.html "<div class=\"pilean-player\" hidden" == 1)]

/-- The film `f` with its step `i` changed. -/
def onStep (i : Nat) (g : FilmStep → FilmStep) (f : Film) : Film :=
  { f with steps := f.steps.modify i g }

/-- Planted defects of a film: a name, the words of the rule that must notice it, and the change. -/
def defects : List (String × String × (Film → Film)) :=
  [("the bar starts after the start", "the bar starts at 0", fun f => { f with first := 1 / 10 }),
   ("the bar covers the rest on the last picture", "the bar ends", fun f =>
      { f with last := f.duration }),
   ("the player repeats after the scene's duration", "the player's cycle", fun f =>
      { f with duration := f.last }),
   ("a pause point is left out", "the steps are the pause points", fun f =>
      { f with steps := f.steps.pop }),
   ("two steps have each other's names", "the steps are the pause points", fun f =>
      onStep 0 ({ · with name := "two" }) (onStep 1 ({ · with name := "one" }) f)),
   ("a step begins at its own pause point", "a step begins", onStep 1 fun s =>
      { s with start := s.time }),
   ("the poster is the start", "the poster is", fun f => { f with poster := 0 }),
   ("the times have two decimals", "at the time that the page has", fun f =>
      { f with decimals := 2 }),
   ("the times have four decimals", "the steps are the pause points", fun f =>
      { f with decimals := 4 }),
   ("the times are rounded up to a tenth of a millisecond", "the steps are the pause points",
      onStep 0 fun s => { s with time := (s.time * 10000).ceil / 10000 }),
   ("a caption shows the source of its formula", "a caption is", onStep 0
      ({ · with math := false })),
   ("a caption is that of another step", "a caption is", fun f =>
      onStep 1 ({ · with caption := (f.steps[0]!).caption }) f),
   ("a step has the still of another one's name", "the page lists the still", onStep 1
      ({ · with still := "key-9" })),
   ("a formula that is not closed", "the player accepts", onStep 1 ({ · with caption := "$x" })),
   ("a loop is played once", "the film starts again", fun f => { f with loops := false }),
   ("the poster is after the end", "the player accepts", fun f =>
      { f with poster := f.duration })]

/-- The rules that `x` breaks. -/
def broken (x : Shown) : List String := (rules.filter fun (_, r) => !r x).map (·.1)

/-- The scenes hold the rules, and each planted defect is noticed. -/
def filmChecks : List (Bool × String) :=
  let held := [("squareMoves", ManualExample.squareMoves),
      ("squareLoops", ManualExample.squareLoops), ("jumps", jumps),
      ("jumpsAround", jumpsAround)].flatMap fun (n, s) =>
    match s.web with
    | .error e => [(false, s!"scene {n}: {e}")]
    | .ok w =>
      let b := broken (.of s w (.ofWeb w))
      [(b.isEmpty, s!"scene {n}: the page has what the web output says ({b})"),
       ((Svg.inertProblem? (Film.ofWeb w).wide.document).isNone,
        s!"scene {n}: the picture of the page is inert")]
  held ++ match jumpsAround.web, { jumps with loop := some (.crossfade 2) : Scene Rat }.web with
    | .ok w, .ok slow =>
      let film := Film.ofWeb w
      let noticed := fun (n words : String) (f : Film) =>
        let b := broken (.of jumpsAround w f)
        (b.any (has · words), s!"scene defect: {n} is noticed ({b})")
      let poster := #[Svg.el "g" #[("class", Animation.posterClass)] #[]]
      defects.map (fun (n, words, f) => noticed n words (f film)) ++
        [noticed "a picture with a poster of its own" "no poster"
          { film with wide := { film.wide with nodes := film.wide.nodes ++ poster } },
         noticed "a picture on another clock" "the player's cycle"
          { film with wide := InlineSvg.ofSheet slow.sheet },
         (match jumps.web with
            | .ok w =>
              let b := broken (.of jumps w { Film.ofWeb w with loops := true })
              b.any (has · "the film starts again") && b.any (has · "the player accepts")
            | .error _ => false,
          "scene defect: a scene without a loop that is played again is noticed"),
         (rules.all fun (r, _) => has r "no poster" || defects.any fun (_, words, _) => has r words,
          "every rule has a planted defect")]
    | _, _ => [(false, "the scene of the defects has no web output")]

/-- A plain page with the scene, with a caption, or why there is none. -/
def onePage (s : Scene Rat) (caption : String := "") (ids : Array String := #["a"]) :
    Except String String :=
  s.web.bind fun w => scenePage "T" (ids.map fun id => { web := w, id, caption })

/-- True if the page is refused with a reason that has the words. -/
def refused (r : Except String String) (words : String) : Bool :=
  match r with
  | .ok _ => false
  | .error e => has e words

/-- A scene in which nothing happens. -/
def nothing : Scene Rat where
  title := "Nothing moves"
  stage := [box (0, 0) (1, 1)]
  play := []

/-- A scene without a title and a description whose film cannot be computed: a clip names an object
that is not on the stage. The reason of its refusal tells which of the two was found first. -/
def nameless : Scene Rat where
  stage := [box (0, 0) (1, 1) |>.named "square"]
  play := [slide "circle" (1, 0)]

/-- A plain page with the scene as `pageScene` makes it, or why there is none. -/
def scenedPage (s : Scene Rat) (id : String := "a") (caption : String := "") :
    Except String String := do
  scenePage "T" #[← pageScene s id caption]

/-- The checks of plain pages. -/
def plainChecks : List (Bool × String) :=
  [(refused (onePage { jumps with title := "" }) "no text alternative",
    "a scene without a title or a description is refused for a plain page"),
   (refused (scenedPage nameless) "no text alternative" &&
      refused (scenedPage { nameless with title := "T" }) "the scene is not written",
    "a scene without a title or a description is refused before its film is computed"),
   (refused (scenedPage { nameless with title := "T" } "a" "$x") "closes no formula" &&
      refused (scenedPage { nameless with title := "T" } "") "needs an id" &&
      refused (scenedPage { nameless with title := "T", play := pause "p" "$x" :: nameless.play })
        "closes no formula",
    "an open formula of a caption and an empty id are refused before the film is computed"),
   (match scenedPage jumps "a" "A caption.", onePage jumps "A caption." with
      | .ok a, .ok b => a == b
      | _, _ => false, "`pageScene` gives the page that the parts give"),
   (refused (onePage jumps "$x") "closes no formula" &&
      refused (onePage jumps "$\\frac{1$") "closes no formula",
    "a caption with an open formula is refused, also when a brace holds its last dollar sign"),
   (refused (onePage jumps "$\\frac{1}$") "cannot be set",
    "a caption with a formula that cannot be set is refused for a plain page"),
   (refused (onePage jumps "" #["a", "a"]) "have the id a",
    "two scenes with one id in a plain page are refused"),
   (match onePage nothing with
      | .ok t => !has t "<div class=\"pilean-player\"" && has t "class=\"pilean-motion-stage\""
      | .error _ => false, "a scene in which nothing happens is shown without controls"),
   (match onePage jumps "Where $x < y$ & more." with
      | .ok t => !has t "src=" && !has t "url(http" && count t "<script" == 1 &&
          count t "id=\"a-motion-mw\"" == 1 && has t " &amp; more." &&
          has t "role=\"math\" aria-label=\"x < y\""
      | .error _ => false,
    "a plain page fetches nothing, has the player's script only, and its captions are text")]

/-- The checks of scenes in pages, with what each shows. -/
def checks (_ : Unit) : List (Bool × String) := filmChecks ++ plainChecks

/-- What the page with the head `head` and the text `text` of a site that shows the two scenes of
the example must have. -/
def sitePage (head text : String) : List (Bool × String) :=
  [(count text "data-pilean-scene data-bp-motion" == 2 &&
      count text "<div class=\"pilean-player\" hidden" == 2,
    "both scenes have the player's controls, hidden"),
   (has text "squareMoves-live.svg\"" && has text "squareLoops-live.svg\"",
    "the page's picture names its file"),
   (has text "squareMoves-key-2-dark.svg" && has text "squareMoves-poster.svg" &&
      !has text "squareLoops-key" && has text "squareLoops-poster-dark.svg",
    "the page has the stills of the pause points, and the poster of a scene that has none"),
   (has text "data-name=\"turned\"" && has text "Step 3 of 3: Its diagonal has length" &&
      has text "<code class=\"math inline\">2\\sqrt{2}</code>\
        <span class=\"pilean-formula-text\">2√2</span>" && !has text "$",
    "the captions are those of the pause points, their formulas for the page's typesetter"),
   (count text " data-once>" == 1,
    "the scene without a loop is played once, the other one again and again"),
   (has head "<script src=\"-verso-data/pilean-player.js\" defer=\"defer\">",
    "the page has the player's script")]

/-- The text as a JSON string. -/
def jsonText (s : String) : String := (Lean.Json.str s).compress

/-- Writes a plain page with the scenes, `scenes.html`, into the folder `dir`, and for each scene
`id` and each step (then the poster and the end) the picture of the scene at the exact time, drawn
directly in both themes, as `id-k-light.svg`, with `scenes.json`, for
`tools/site/scene_page_browser.py`. -/
def writePlain (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let mut items : Array PageScene := #[]
  let mut entries : List String := []
  for (id, s) in [("squareMoves", ManualExample.squareMoves),
      ("squareLoops", ManualExample.squareLoops), ("jumps", jumps)] do
    match s.web { idPrefix := id } with
    | .error e => throw <| IO.userError e
    | .ok w =>
      items := items.push
        { web := w, id, caption := s!"The scene {id}, with $x^2$ in its caption." }
      -- the pause points, the poster and the end
      let times := w.pauses.toList.map (·.time) ++ [w.posterTime, w.dur]
      for (t, k) in times.zipIdx do
        for (suffix, theme) in [("light", Theme.light), ("dark", Theme.dark)] do
          match (s.at t).toSvg { theme } with
          | .ok x => IO.FS.writeFile (dir / s!"{id}-{k}-{suffix}.svg") x
          | .error e => throw <| IO.userError s!"{id} at {t}: {e}"
      let q := fun (t : Rat) => fmtNum (Exact.toFloat t) 8
      entries := entries ++ [s!"\{\"id\":\"{id}\",\"dur\":{q w.dur},\"cycle\":{q w.cycle},\
        \"poster\":{q w.posterTime},\"loops\":{w.loops},\"pauses\":[{",".intercalate
          (w.pauses.toList.map (q ·.time))}],\"captions\":[{",".intercalate
          ((Film.ofWeb w).steps.toList.map (jsonText ·.captionWords))}],\
          \"formulas\":{(Film.ofWeb w).steps.foldl (fun n s =>
            n + (s.runs.filter (·.1)).size) 0}}"]
  match scenePage "Scenes in a plain page" items with
  | .ok text => IO.FS.writeFile (dir / "scenes.html") text
  | .error e => throw <| IO.userError e
  IO.FS.writeFile (dir / "scenes.json") ("[" ++ ",\n".intercalate entries ++ "]\n")

end SceneChecks
