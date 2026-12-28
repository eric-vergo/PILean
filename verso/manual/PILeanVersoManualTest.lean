/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import ManualExample
import ManualExample.NoExplorer
import ManualExample.NoMotion
import PILeanVersoManual
import PILeanTest.Motion
import PILeanTest.MotionPanels
import SceneChecks

/-!
# The Manual-genre adapter's checks

`lake test` generates the example manual (`ManualExample`) twice into a scratch folder and
checks what a reader gets: the figure files and the manifest, every SVG inert, the pages' figures
(numbers, text alternatives, light and dark pictures, the source line, the theorem, a figure over
its backdrop, the reference), the figures page, the same bytes from both builds, and
`--check-figures` failing on a damaged copy. The checks of the argument values come first.

With `--motion-out DIR` it writes instead, for each motion of the example manual, the expectations
the browser checks of PILean's site checks read (`tools/site/motion_browser.py`): the animated
SVG, the keys' stills, the poster's PNG and `<decl>.json` (and `<decl>-narrow.json` for a narrow
rendition), with the writers of PILean's tests. With `--scenes-out DIR` it writes a plain page with
scenes and their pictures, for `tools/site/scene_page_browser.py`.
-/

open PILean PILean.Trust PILeanVerso Verso.Genre.Manual

-- Every theorem linked to a figure of the example by `figure_links` writes out the whole figure,
-- with every definition of the example it is built from (`PILean.Trust.figurePinProblem?`). The
-- three figures whose theorems are weak on purpose are linked by `figure_links_weak`, which this
-- check does not walk.
#assert_figures_pinned ManualExample

/-- A true statement about the points the plot uses, which does not name the plot. -/
theorem aboutPoints : ∀ p ∈ ManualExample.trianglePoints, 0 ≤ p.2 := by
  intro p hp
  simp only [ManualExample.trianglePoints, List.mem_map, List.mem_range] at hp
  obtain ⟨n, -, rfl⟩ := hp
  exact Int.natCast_nonneg _

-- The directive's check of `proves :=` accepts the theorems of the example and refuses a
-- statement that names only what a figure is built from, or another figure's theorem.
#guard_msgs in
open Lean Elab in
run_meta do
  let accepts (fig thm : Name) : CoreM Bool := do
    try discard <| PILeanVerso.checkTheorem fig (mkIdent thm); return true
    catch _ => return false
  for (f, t) in [(``ManualExample.trianglePlot, ``ManualExample.trianglePoints_spec),
      (``ManualExample.divisorGraph, ``ManualExample.covers_count)] do
    unless ← accepts f t do throwError "{t} was refused for {f}"
  for (f, t) in [(``ManualExample.trianglePlot, ``aboutPoints),
      (``ManualExample.trianglePlot, ``ManualExample.covers_count),
      (``ManualExample.trianglePlot, ``ManualExample.two_mul_triangle)] do
    if ← accepts f t then throwError "{t} was accepted for {f}"

/-- The example's configuration: its two backdrops. -/
def exampleConfig : RenderConfig :=
  let base : RenderConfig := {}
  let pic (bg : String) : ByteArray :=
    ("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"320\" height=\"200\">" ++
      s!"<rect width=\"320\" height=\"200\" fill=\"{bg}\"/></svg>\n").toUTF8
  { base with extraDataFiles := base.extraDataFiles.insertMany #[
      { filename := "backdrop-light.svg", contents := pic "#e8ecf0" },
      { filename := "backdrop-dark.svg", contents := pic "#2a3039" }] }

/-- Generates the example manual with `args`. -/
def generate (args : List String) : IO UInt32 :=
  PILeanVerso.Manual.withFigures (%doc ManualExample) site_figures% args fun doc args =>
    manualMain doc (options := args) (config := exampleConfig)

/-- Generates the example's manual without explorers (`ManualExample.NoExplorer`). -/
def generateWithoutExplorers (args : List String) : IO UInt32 :=
  PILeanVerso.Manual.withFigures (%doc ManualExample.NoExplorer) site_figures% args fun doc args =>
    manualMain doc (options := args) (config := exampleConfig)

/-- Generates the example's manual without motions (`ManualExample.NoMotion`). -/
def generateWithoutMotions (args : List String) : IO UInt32 :=
  PILeanVerso.Manual.withFigures (%doc ManualExample.NoMotion) site_figures% args fun doc args =>
    manualMain doc (options := args) (config := exampleConfig)

/-- A figure whose theorem names it but is not linked to it by `figure_links`. -/
@[figure]
def unlinked : Plot.Figure := ManualExample.trianglePlot

/-- A statement that names `unlinked`; no `figure_links` links the two. -/
theorem unlinked_self : unlinked = ManualExample.trianglePlot := rfl

-- `figure_links` refuses a theorem whose statement does not name the figure, so a figure whose
-- theorem was weakened that way stops building rather than keeps its standing.
#guard_msgs in
run_meta do
  let some _ ← PILean.Trust.figureTheoremProblem? `unlinked ``ManualExample.two_mul_triangle
    | throwError "a statement that does not name the figure was accepted"

-- Range metadata must not change the public constructor or the page data it decodes.
open Lean in
run_meta do
  let make : Nat → Nat → Nat → Nat → String → String → String → Nat → String → CodeDecl :=
    CodeDecl.mk "A.x" "A" "A.lean"
  let d : CodeDecl := ⟨"A.x", "A", "A.lean", 1, 0, 2, 4, "hash", "theorem", "True", 0, ""⟩
  unless d == make 1 0 2 4 "hash" "theorem" "True" 0 "" do
    throwError "declaration constructor disagrees with positional fields"
  let t : TheoremInfo := { decl := d, statement := "True", axioms := #[] }
  let p : FigurePageData := { decl := "A.f", roots := #["A"], figure := d, theorems := #[t] }
  let page : SiteFigures := ⟨#[], (toJson #[p]).compress⟩
  unless page.pages.isOk do throwError "ordinary page data failed to decode"
  let repeated : SiteFigures := ⟨#[], (toJson #[p, p]).compress⟩
  if repeated.pages.isOk then throwError "accepted duplicate figure pages"

-- The statement may contain assignments, even outside brackets. The proof never supplies
-- a delimiter for a missing statement, and stale ranges cannot select a different claim.
open Lean in
run_meta do
  let env ← getEnv
  for expected in ["theorem plain : True",
      "private theorem π : let x := f (n := 3); x = x",
      "theorem nested : a = { xs := #[1], ys := #[2], arrows := [] } ∧ a = b",
      "theorem words : \"π := β\" = /- := -/ \"π := β\""] do
    let source := "/-- π := -/\n" ++ expected ++ " -- :=\n  := by trivial"
    let some header := theoremHeader? env source
      | throwError "missing signature in {source}"
    -- Even if each assignment is tagged as the declaration value, the parser's range wins.
    let pieces := (source.splitOn ":=").map SubVerso.Highlighting.Highlighted.text
    let altered := SubVerso.Highlighting.Highlighted.seq <| (pieces.intersperse
      (.token ⟨.delim (some `Lean.Parser.Command.declValSimple) none none, ":="⟩)).toArray
    let actual := shownTheorem altered (some header)
    unless String.join (actual.toList.map leafText) == expected do
      throwError "an altered highlight annotation changed the statement"
    for leaves in [#[.text source], #[.text "/-- π := -/\n", .text expected,
        .text " -- :=\n  := by trivial"]] do
      let some shown := statementAtRange leaves (some header)
        | throwError "missing highlighted statement in {source}"
      unless String.join (shown.toList.map leafText) == expected do
        throwError "wrong statement in {source}"
      let (start, stop, digest) := header
      for bad in [none, some (start, stop - 1, digest), some (start, stop + 100, digest),
          some (start, stop, ""), some (start, start, digest)] do
        if (statementAtRange leaves bad).isSome then throwError "accepted invalid range"
  for bad in ["theorem x : True", "theorem x : := by trivial", "theorem x : True :=",
      "theorem x : let a := 1; a = a", "def x : Nat := 1"] do
    if (theoremHeader? env bad).isSome then throwError "accepted {bad}"
  for (expected, value) in [("theorem eq : ∀ n : Nat, n = n", "\n  | _ => rfl"),
      ("theorem localProof : True", " := h where h : True := trivial")] do
    let src := expected ++ value
    let some hs := statementAtRange #[.text src] (theoremHeader? env src)
      | throwError "missing statement in {src}"
    unless String.join (hs.toList.map leafText) == expected do throwError "wrong header in {src}"
  let head : Array SubVerso.Highlighting.Highlighted :=
    #[.token ⟨.keyword (some `Lean.Parser.Command.theorem) none none, "theorem"⟩,
      .text " x : let y ", .token ⟨.delim (some `Lean.Parser.Term.letDecl) none none, ":="⟩,
      .text " 0; y = y"]
  let full := head ++ #[.token ⟨.delim (some `Lean.Parser.Command.declValSimple) none none,
    ":="⟩, .text " rfl"]
  unless (statementPart full).map (·.map leafText) == some (head.map leafText) &&
      (statementPart head).isNone && (statementPart (full ++ full)).isNone do
    throwError "expected one declaration value"

/-- The table of figures of this module's environment, with the page data. -/
def table : SiteFigures := site_figures%

/-- A page cannot supply its own statement range or borrow one from another figure.
Check the publication and preview paths with the same edits to the real table. -/
def checkCompiledTable (site : SiteFigures) (figure : String) : IO Bool := do
  let .ok (pages, headers, false) ← site.displayData true | return false
  let some page := pages[figure]? | return false
  let some theoremInfo := page.theorems[0]? | return false
  let d := theoremInfo.decl
  let some (start, stop, _) := headers[(figure, d.name, d.sourceHash)]? | return false
  if headers.contains ("another", d.name, d.sourceHash) then return false
  let some fm ← moduleSource? d.module.toName | return false
  let source := d.source fm
  unless d.digest fm == d.sourceHash do return false
  let some statement := String.fromUTF8? (source.toUTF8.extract start stop) | return false
  let short := (statement.take 153).toString
  unless short.length < statement.length do return false
  let hash := fun text => Sha256.hex (Sha256.hashString text)
  let fake := (start, start + short.utf8ByteSize, hash short)
  let .ok (.arr rows) := Lean.Json.parse site.pagesJson | return false
  let some i := rows.findIdx? (fun row => row == Lean.toJson page) | return false
  let forged := (Lean.toJson page).setObjVal! "statementHeaders"
    (Lean.toJson #[(d.name, d.sourceHash, some fake)])
  let origin := (fm.ofPosition ⟨d.line, d.column⟩).byteIdx
  let first := fm.toPosition ⟨origin + start⟩
  let last := fm.toPosition ⟨origin + start + short.utf8ByteSize⟩
  let changed := { d with
    sourceHash := hash short, line := first.line, column := first.column,
    endLine := last.line, endColumn := last.column }
  unless changed.source fm == short && changed.digest fm == changed.sourceHash do return false
  let substitute := { page with theorems := page.theorems.set! 0 { theoremInfo with
    decl := changed } }
  for edited in [rows.set! i forged, rows.set! i (Lean.toJson substitute),
      rows.push ((Lean.toJson page).setObjVal! "decl" (.str "another")),
      (rows.set! i forged).push ((Lean.toJson page).setObjVal! "decl" (.str "another"))] do
    let other := { site with pagesJson := (Lean.Json.arr edited).compress }
    if (← other.displayData true).isOk then return false
    let .ok (shown, ranges, true) ← other.displayData false | return false
    unless shown.isEmpty && ranges.isEmpty do return false
  return true

/-- True if `s`, its white space collapsed, contains `t` with its white space collapsed. -/
def hasWords (s t : String) : Bool :=
  let words := fun (x : String) => " ".intercalate ((x.split Char.isWhitespace).toList.map
    (·.toString) |>.filter (!·.isEmpty))
  ((words s).splitOn (words t)).length > 1

/-- The text of the HTML `h`: without its tags, with the entities of the HTML writer decoded. -/
def textOf (h : String) : String := Id.run do
  let mut out := ""
  let mut inTag := false
  for c in h.toList do
    if c == '<' then inTag := true
    else if c == '>' && inTag then inTag := false
    else if !inTag then out := out.push c
  return ((((out.replace "&lt;" "<").replace "&gt;" ">").replace "&quot;" "\"").replace "&#39;"
    "'").replace "&amp;" "&"

/-- The files below `dir`, relative to it, sorted. -/
partial def filesBelow (dir : System.FilePath) (rel : String := "") : IO (Array String) := do
  let mut out := #[]
  for e in ← dir.readDir do
    let r := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
    if ← e.path.isDir then out := out ++ (← filesBelow e.path r) else out := out.push r
  return out.qsort (· < ·)

/-- True if `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The declarations of the first CSS rule of `css` whose selector ends with `sel`: the text
between `sel {` and the next `}`. -/
def cssRule (css sel : String) : String :=
  match (css.splitOn (sel ++ " {")).drop 1 with
  | rest :: _ => (rest.splitOn "}").headD ""
  | [] => ""

/-- The fallback colour (`#rrggbb`) of the custom property `name` in the declarations `decls`. -/
def fallbackHex (decls name : String) : Option String :=
  match (decls.splitOn (name ++ ":")).drop 1 with
  | rest :: _ =>
    let v := ((rest.splitOn ";").headD "").trimAscii.toString
    match (v.splitOn "#").drop 1 with
    | h :: _ => let h := (h.takeWhile Char.isAlphanum).toString
      if h.length == 6 then some ("#" ++ h) else none
    | [] => none
  | [] => none

/-- The relative luminance of the colour `#rrggbb` (WCAG 2). -/
def luminance (hex : String) : Float :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let cs := (hex.drop 1).toString.toList
  let chan (i : Nat) : Float :=
    let x := (16 * digit (cs.getD i '0') + digit (cs.getD (i + 1) '0')).toFloat / 255
    if x ≤ 0.03928 then x / 12.92 else Float.pow ((x + 0.055) / 1.055) 2.4
  0.2126 * chan 0 + 0.7152 * chan 2 + 0.0722 * chan 4

/-- The contrast ratio of two colours `#rrggbb` (WCAG 2). -/
def contrast (a b : String) : Float :=
  let (x, y) := (luminance a, luminance b)
  (max x y + 0.05) / (min x y + 0.05)

/-- The parts of `s` between the characters for which `sep` holds, without empty parts. -/
def wordsBy (s : String) (sep : Char → Bool) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  for c in s.toList do
    if sep c then
      if !cur.isEmpty then out := out.push cur
      cur := ""
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- `css` without its comments. -/
partial def cssWithoutComments (css : String) : String :=
  match css.splitOn "/*" with
  | [] => ""
  | first :: rest => first ++ "".intercalate (rest.map fun r => ((r.splitOn "*/").drop 1 |> "*/".intercalate))

/-- The declarations of the style sheet `css`: for each selector of each rule, its media
conditions (the preludes of the enclosing at-rules, joined), the selector with its white space
folded, and each property with its value. -/
partial def cssDeclarations (css : String) (media : String := "") :
    Array (String × String × String × String) := Id.run do
  let mut out := #[]
  let mut rest := css
  while true do
    let parts := rest.splitOn "{"
    let some prelude := parts.head? | break
    if parts.length < 2 then break
    -- the body runs to the brace that closes this one
    let after := "{".intercalate (parts.drop 1)
    let mut depth := 1
    let mut body := ""
    let mut tail := ""
    let mut i := 0
    let cs := after.toList
    for c in cs do
      i := i + 1
      if c == '{' then depth := depth + 1
      if c == '}' then depth := depth - 1
      if depth == 0 then
        tail := String.ofList (cs.drop i)
        break
      body := body.push c
    let prelude := " ".intercalate (wordsBy prelude Char.isWhitespace)
    if prelude.startsWith "@" then
      out := out ++ cssDeclarations body (media ++ prelude)
    else
      for sel in prelude.splitOn "," do
        let sel := sel.trimAscii.toString
        for d in body.splitOn ";" do
          match d.splitOn ":" with
          | p :: v => if !p.trimAscii.isEmpty then
              out := out.push (media, sel, p.trimAscii.toString.toLower, (":".intercalate v).trimAscii.toString)
          | [] => pure ()
    rest := tail
  return out

/-- The specificity of a selector without `:is`, `:where` or `:not` lists: the numbers of ids,
of classes, attributes and pseudo-classes, and of element names and pseudo-elements. -/
def selectorSpecificity (sel : String) : Nat × Nat × Nat := Id.run do
  let mut ids := 0
  let mut classes := 0
  let mut elems := 0
  let mut prev := ' '
  let cs := sel.toList
  for h : i in [0:cs.length] do
    let c := cs[i]
    if c == '#' then ids := ids + 1
    else if c == '.' || c == '[' then classes := classes + 1
    else if c == ':' then
      if prev == ':' then classes := classes - 1; elems := elems + 1
      else classes := classes + 1
    else if c.isAlpha && (prev == ' ' || prev == '>' || prev == '+' || prev == '~' || i == 0) then
      elems := elems + 1
    prev := c
  return (ids, classes, elems)

/-- The last compound selector of `sel`: what the rule applies to. -/
def selectorSubject (sel : String) : String :=
  (wordsBy sel fun c => c == ' ' || c == '>' || c == '+' || c == '~').getLast?.getD sel

/-- The pairs of rules of two different sheets of `sheets` whose result depends on the order of the
sheets: the same media conditions, the same subject, the same specificity, a property that both
set to different values. -/
def sheetOrderConflicts (sheets : List (String × String)) : List String := Id.run do
  let decls := sheets.map fun (name, css) => (name, cssDeclarations (cssWithoutComments css))
  let mut out := []
  for (n1, d1) in decls do
    for (n2, d2) in decls do
      if n1 < n2 then
        for (m1, s1, p1, v1) in d1 do
          for (m2, s2, p2, v2) in d2 do
            if m1 == m2 && p1 == p2 && v1 != v2 && selectorSubject s1 == selectorSubject s2 &&
                selectorSpecificity s1 == selectorSpecificity s2 then
              out := out ++ [s!"{n1}: {s1} \{{p1}: {v1}} / {n2}: {s2} \{{p2}: {v2}}"]
  return out

/-- True if `t` has an attribute that looks like an inline event handler (` on…=`). -/
def hasHandler (t : String) : Bool := ((t.splitOn " on").drop 1).any fun rest =>
  let name := (rest.takeWhile Char.isAlpha).toString
  !name.isEmpty && (rest.drop name.length).startsWith "="

/-! ### The page player -/

/-- The film of a checked motion, as a page has it. -/
def filmOf {α : Type} [ToCheckedMotion α] (a : α) : Film :=
  let c := ToCheckedMotion.checked a
  Film.ofMotion (c.page c.main) (c.narrow.map c.page)

/-- Whether the steps of a film are at the rests `rests` of its motion's timeline, given in order
for the keys that are stills. -/
def stepsAt (f : Film) (rests : Array Rat) : Bool :=
  f.steps.map (·.time) == rests && f.problem?.isNone && f.playable

/-- A film with pause points only, as a page may get one from another source than a motion: names,
times that are no short decimals, hostile strings. -/
def pausedFilm : Film where
  wide := default
  duration := 10 / 3
  last := 3
  steps := FilmStep.ofPauses #[("open", 1 / 3, "</p><script>alert(1)</script>", "key-0"),
    ("a\"onclick=\"x", 2, "$x < y$ & more", "key-1"), ("close", 3, "The end.", "key-2")]
  poster := 2
  posterStill := "key-1"

/-- Formulas with their words. -/
def formulaTests : List (String × String) :=
  [("x", "x"), ("(1, 0)", "(1, 0)"), ("x^2+y^2=1", "x² + y² = 1"), ("r_c", "r_c"), ("x_{12}", "x₁₂"),
    ("-x", "−x"), ("a=-b", "a = −b"), ("\\frac{2\\pi}{5}", "(2π)/5"),
    ("\\frac{a+b}{2}", "(a + b)/2"), ("\\sqrt{2}", "√2"), ("\\sqrt{1-x^2}", "√(1 − x²)"),
    ("\\sqrt[3]{x}", "³√x"), ("e^{i\\pi/5}", "e^(iπ/5)"), ("90^\\circ", "90°"), ("f'(x)", "f′(x)"),
    ("\\sin x", "sin x"), ("2\\cos\\theta", "2 cos θ"), ("\\cos(x)", "cos(x)"),
    ("\\sum_{i=1}^{n} i", "∑_(i = 1)ⁿ i"), ("\\lim_{x\\to 0} f", "lim_(x → 0) f"),
    ("\\mathbb{R}^2", "ℝ²"), ("\\left(\\frac{1}{2}\\right)^2", "(1/2)²"),
    ("\\binom{n}{k}", "(n over k)"), ("\\bar{x}", "x\u0305"), ("\\vec{v}", "v\u20d7"),
    ("x\\in A\\cup B", "x ∈ A ∪ B"), ("|x| \\le 1", "|x| ≤ 1"), ("n!", "n!"),
    ("\\{a, b\\}", "{a, b}"), ("x\\text{ if }y", "x if y"), ("P\\,Q", "PQ"),
    ("\\begin{matrix}a&b\\end{matrix}", "\\begin{matrix}a&b\\end{matrix}"),
    ("\\nosuch{x}", "\\nosuch{x}"), ("\\frac{", "\\frac{"), ("a<b", "a < b"),
    ("a \\not\\in B", "a ∉ B"), ("\\not", "\u0338"), ("\\text{\\&\\#x41;}", "&#x41;")]

/-- A caption whose formulas try to be more than text. -/
def hostileFormula : String :=
  "$\\href{javascript:alert(1)}{x}$ $\\text{<img src=x onerror=alert(1)>}$ $</code><script>$"

/-- The checks of the player's data and markup, with what each shows. -/
def playerChecks : List (Bool × String) :=
  let quarter := filmOf ManualExample.quarterTurn
  let slides := filmOf ManualExample.slidePanels
  let paused := (playerHtml pausedFilm "Figure 9").render
  let bare := (playerHtml { pausedFilm with steps := #[] } "Figure 9").render
  let bad := fun (f : Film) => f.problem?.isSome
  let step := fun (time start : Rat) (name : String) => ({ time, start, name } : FilmStep)
  [(stepsAt quarter ((Array.range 3).map ManualExample.quarterTurn.timeline.restTime) &&
      stepsAt slides
        ((Array.range 4).map ManualExample.slidePanels.report.timeline.restTime),
    "the player stops at the middle of every still's rest, as the timeline has it"),
   (quarter.duration == 59 / 10 && quarter.first == 1 / 5 && quarter.last == 57 / 10 &&
      quarter.poster == quarter.steps[0]!.time && quarter.posterStill == "key-0" &&
      quarter.narrow.isNone && slides.narrow.isSome,
    "the bar covers the cycle without the fades of its seam, the poster is its step"),
   (quarter.steps.map (·.start) == #[1 / 5, 7 / 5, 3],
    "a caption is shown from the end of the rest before its key's"),
   (pausedFilm.problem?.isNone && pausedFilm.steps.map (·.start) == #[0, 1 / 3, 2],
    "a film of pause points is accepted, each step from the pause point before it"),
   (let steps := FilmStep.ofPauses #[("a", 1, "one", "key-0"), ("b", 1, "two", "key-1"),
      ("c", 3, "three", "key-2")]
    { pausedFilm with steps }.problem?.isNone &&
      steps.map (fun s => (s.start, s.time)) == #[(0, 1), (1, 1), (1, 3)],
    "two pause points at one time are two steps"),
   ([{ pausedFilm with last := 4 }, { pausedFilm with first := -1 }, { pausedFilm with poster := 5 },
      { pausedFilm with steps := #[step 2 1 "a", step 1 2 "b"] },
      { pausedFilm with steps := #[step 1 2 "a"] },
      { pausedFilm with steps := #[step (16 / 5) 1 "a"] },
      { pausedFilm with steps := #[step 1 0 "a", step 2 1 "a"] }].all bad,
    "a film whose bar, poster or steps are out of order, or with a name twice, is refused"),
   (has paused "Step 1 of 3: &lt;/p&gt;&lt;script&gt;alert(1)&lt;/script&gt;" &&
      !has paused "<script" && has paused "data-name=\"a&quot;onclick=&quot;x\"" &&
      has paused "$x &lt; y$ &amp; more",
    "captions and names are text"),
   (has paused "data-duration=\"3.3333\"" && has paused "data-time=\"0.3333\"" &&
      has paused "cx=\"11.111%\"" && has paused "aria-label=\"Figure 9, controls\"" &&
      has paused "<div class=\"pilean-player\" hidden" &&
      has paused "aria-label=\"Position in the animation of Figure 9\"",
    "the controls carry the times, have names and are hidden"),
   (!has bare "data-action=\"next\"" && !has bare "pilean-player-caption" &&
      has bare "data-action=\"play\"",
    "a film without steps has no step buttons and no captions"),
   (formulaTests.all fun (tex, words) => formulaWords tex == words,
    "formulas as words: " ++ String.intercalate ", " (formulaTests.filterMap fun (tex, words) =>
      if formulaWords tex == words then none else some s!"{tex} gives {formulaWords tex}")),
   (captionRuns? "a $x$, \\$5 and $\\$y$" ==
        some #[(false, "a "), (true, "x"), (false, ", $5 and "), (true, "\\$y")] &&
      captionRuns? "$x \\text{ if $y$ holds}$ b" ==
        some #[(true, "x \\text{ if $y$ holds}"), (false, " b")] &&
      captionRuns? "no \\frac" == some #[(false, "no \\frac")] && captionRuns? "" == some #[] &&
      ["a $x", "$$", "$ $ b", "a $x$ $"].all fun s => (captionRuns? s).isNone,
    "the formulas of a caption are between dollar signs, and closed"),
   (let said := fun s => (codeMarksHtml s).render
    has (said "The value `a < b` of `f`.") "<code>a &lt; b</code>" &&
      has (said "`f` is") "<code>f</code>" && !has (said "The value `a` of `f`.") "`" &&
      has (said "`<b>`") "&lt;b&gt;" &&
      ["a `b", "a `` b", "`"].all fun s => !has (said s) "<code" && has (said s) s,
    "the code marks of a doc string are code in a caption, and a mark without a partner is text"),
   (let words := quarter.steps.map (·.captionWords)
    words == #["P on the unit circle at (1, 0).", "P turned a quarter about O, to (0, 1).",
        "Nothing moves."] && quarter.steps.map (·.hasFormula) == #[true, true, false] &&
      quarter.formulas == #["P", "(1, 0)", "O", "(0, 1)"],
    "the formulas of a motion's captions are its film's"),
   (let film := { pausedFilm with steps := FilmStep.ofPauses #[("a", 1, hostileFormula, "")]
                                  poster := 1 }
    let math := { film with steps := film.steps.map ({ · with math := true }) }
    let html := (playerHtml math "Figure 9" (base := "x")).render
    let setTex := fun tex => browserFormula #[("class", "math inline")] tex (formulaWords tex)
    let typeset := (math.steps[0]!.captionHtml "" { html := fun _ => setTex }).render
    -- inside the quotation marks of an attribute a `<` begins nothing
    let said := " data-say=\"Step 1 of 1: href <img src=x onerror=alert(1)> </code > <script >\""
    has html said && [html.replace said "", typeset].all (fun s => !has s "<img" &&
        !has s "<script" && !has s "<a ") &&
      has typeset "<code class=\"math inline\">\\href{javascript:alert(1)}{x}</code>" &&
      has typeset "&lt;img src=x onerror=alert(1)&gt;" &&
      has (playerHtml film "Figure 9").render "$\\href{javascript:alert(1)}{x}$" &&
      bad { math with steps := math.steps.map ({ · with caption := "a $x" }) } &&
      !bad { film with steps := film.steps.map ({ · with caption := "a $x" }) },
    "a formula is text for the typesetter, inert as words and as source, and must be closed"),
   (let once := { pausedFilm with loops := false, last := 10 / 3 }
    !bad once && has (playerHtml once "Figure 9").render " data-once" && !has paused "data-once" &&
      quarter.loops && slides.loops && bad { once with last := 3 },
    "a film played once says so and ends with its animations"),
   (let moving := fun (as : List (String × String × String)) => ({ (default : InlineSvg) with
      nodes := #[.element "g" #[] (as.toArray.map fun (dur, count, fill) => .element "animate"
        #[("dur", dur), ("begin", "0s"), ("repeatCount", count), ("fill", fill)] #[])] })
    let film := fun (loops : Bool) as =>
      { pausedFilm with loops, last := 10 / 3, wide := moving as }
    let always := ("3.333333s", "indefinite", "")
    let once := ("3.333333s", "1", "freeze")
    !bad (film true [always, always]) && !bad (film false [once, once]) &&
      [film true [always, once], film false [once, always], film false [always], film true [once],
        film false [("3.333333s", "1", "")], film false [("3.333333s", "2", "freeze")],
        film true [("3s", "indefinite", "")],
        { film true [always] with narrow := some (moving [once]) }].all bad,
    "every animation of a film loops, or every one is played once and freezes, as the film says"),
   (!(["eval(", "innerHTML", "fetch(", "XMLHttp", "import(", "setAttribute(\"style", "http"].any
        (has playerJs)),
    "the player's script writes no markup and no style, and asks for nothing")]

/-- Writes the files of the example manual's motions for the browser checks. -/
def writeMotions (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let m := ManualExample.quarterTurn
  let name := "ManualExample.quarterTurn"
  IO.FS.writeFile (dir / s!"{name}.svg") m.toSvgUnchecked
  for k in [0:m.keys.size] do
    IO.FS.writeFile (dir / s!"{name}-key{k}.svg") (m.keyFigure k).toSvg
  IO.FS.writeBinFile (dir / s!"{name}-poster.png") ((m.keyFigure m.poster).toPng.getD .empty)
  IO.FS.writeFile (dir / s!"{name}.json") (PILeanTest.MotionChecks.expectations name m)
  let P := ManualExample.slidePanels
  let all := #[("ManualExample.slidePanels", P)] ++
    (P.narrow.map fun n => #[("ManualExample.slidePanels-narrow", n)]).getD #[]
  for (file, Q) in all do
    let r := Q.report
    IO.FS.writeFile (dir / s!"{file}.svg") r.toSvgUnchecked
    for k in [0:Q.keyCount] do
      IO.FS.writeFile (dir / s!"{file}-key{k}.svg") (r.keyStillSvg k)
    IO.FS.writeBinFile (dir / s!"{file}-poster.png") ((r.keyStillPng Q.poster).getD .empty)
    IO.FS.writeFile (dir / s!"{file}.json") (PILeanTest.MotionPanelsChecks.expectations file r)

/-- Runs the checks (exit status 0 when every one holds), or, with `--motion-out DIR`, writes the
files of the example manual's motions. -/
def main (args : List String) : IO UInt32 := do
  if let ["--motion-out", dir] := args then
    writeMotions dir
    IO.println s!"motion files written to {dir}"
    return 0
  if let ["--scenes-out", dir] := args then
    SceneChecks.writePlain dir
    IO.println s!"a plain page with scenes written to {dir}"
    return 0
  let check (ok : Bool) (what : String) : StateT (Nat × Nat) IO Unit := do
    modify fun (f, k) => (if ok then f else f + 1, k + 1)
    IO.println s!"{if ok then "ok" else "FAIL"}: {what}"
  let run : StateT (Nat × Nat) IO Unit := do
    check (validBackdrop "shots/window-{theme}.png") "a themed backdrop is accepted"
    check (!validBackdrop "../x.png" && !validBackdrop "/x.png" && !validBackdrop "a//b" &&
      !validBackdrop "a b.png" && !validBackdrop "") "unsafe or empty backdrops are refused"
    check (backdropUrl "s/w-{theme}.png" "dark" == "s/w-dark.png") "a backdrop's dark address"
    check (isCssLength "60%" && !isCssLength "60") "widths are CSS lengths"
    -- a figure whose SVG is refused gets that error alone, not one about how it is used
    let hostile : Plane.Figure :=
      { items := #[(Plane.point ⟨0, 0⟩).declRef (.mkSimple "javascript:x"),
        Plane.point ⟨1, 1⟩] }
    let src : Trust.SourceData :=
      { module := "M", decl := "M.hostile", file := "M.lean", line := 1, column := 0,
        sourceHash := "" }
    let entry : Trust.FigureEntry :=
      { src with outputs := fun _ => Trust.ToOutputs.outputs hostile }
    let refusals := fun (u : FigureUse) => match renderSite #[entry] #[u] {} with
      | .ok _ => #[]
      | .error e => (e.splitOn "\n").toArray
    check (#[({ decl := "M.hostile", explorer := true } : FigureUse),
        { decl := "M.hostile", inline := true }].all fun u =>
        let es := refusals u
        !es.isEmpty && es.all (has · "is not inert") && !es.any (has · "not an explorer") &&
          !es.any (has · "no inline picture"))
      "a refused SVG is the only error of its figure, shown as an explorer or inline"
    -- a motion that its checks did not stop, built at `warn`, is refused by default
    let keyAt (x : Float) : Plane.Figure :=
      { items := #[Plane.point ⟨-3, -3⟩, Plane.point ⟨3, 3⟩, (Plane.point ⟨x, 0⟩).actor "X"] }
    let motionOf (x : Float) (checks : CheckLevel) : Plane.Motion :=
      { keys := #[keyAt 0, keyAt x], captions := #["Before.", "After."],
        steps := #[{ moves := #[("X", .slide ⟨1, 0⟩)] }], checks,
        info := { title := "A slide", description := "The point X slides." } }
    let motionOutputs (m : Plane.Motion) : Array Trust.Output :=
      Trust.withStandingUnchecked (.illustration true) (Trust.ToOutputs.outputs m)
    let motionEntry (decl : String) (m : Plane.Motion) : Trust.FigureEntry :=
      { src with decl := decl, outputs := fun _ => motionOutputs m }
    let siteError (decl : String) (m : Plane.Motion) : String :=
      match renderSite #[motionEntry decl m] #[(decl : FigureUse)] {} with
      | .ok _ => ""
      | .error e => e
    check (has (siteError "M.missed" (motionOf 1.5 .warn))
        "is a motion built at the check level warn with 1 error left")
      "a site build refuses a motion built at warn with an error left"
    check (siteError "M.landed" (motionOf 1 .fail) == "")
      "a site build accepts a motion checked strictly"
    let rendered := fun (opts : SiteOptions) (decl : String) (m : Plane.Motion) =>
      match renderSite #[motionEntry decl m] #[(decl : FigureUse)] opts with
      | .ok r => (r.figures[decl]?).bind fun f => motionOf? f.files
      | .error _ => none
    check ((rendered {} "M.landed" (motionOf 1 .fail)).map (·.1.unchecked) == some false)
      "a motion checked strictly is shown inline: the site keeps its page data, checked strictly"
    check (((rendered { allowUnchecked := true } "M.draft" (motionOf 1.5 .warn)).map
        fun (d, _) => (d.unchecked, d.checkWords.isSome)) == some (true, true))
      "with allowUnchecked (for drafts) a motion built at warn is rendered, and its page data \
        says it was not checked strictly"
    check ((parseWrapperArgs {} ["--figure-allow-unchecked", "--output", "o"]).toOption.map
        (fun w => (w.options.allowUnchecked, w.rest)) == some (true, ["--output", "o"]) &&
      figureFlags { allowUnchecked := true } == #["--figure-allow-unchecked"])
      "--figure-allow-unchecked is taken by the wrapper and repeated in the pages' commands"
    check (generatorName none "my-site" == "my-site" &&
        generatorName none "my-site.exe" == "my-site" &&
        generatorName none "lean" == "" && generatorName none "lean.exe" == "" &&
        generatorName (some "my-site") "lean" == "my-site")
      "a generator that Lean's interpreter runs is not called lean, and the project gives its name"
    check ((parseWrapperArgs {} ["--figure-generator", "my-site", "--output", "o"]).toOption.map
          (fun w => (w.options.generator, w.rest)) == some (some "my-site", ["--output", "o"]) &&
        (parseWrapperArgs {} ["--figure-generator"]).toOption.isNone &&
        (SiteOptions.validate { generator := some "a; rm b" }).toOption.isNone &&
        (SiteOptions.validate { generator := some "../b.lean" }).toOption.isNone &&
        (SiteOptions.validate { generator := some "src/Main.lean" }).toOption.isSome)
      "--figure-generator is the name of an executable or the path of a file of the project"
    let folder := "_out/html-multi/-verso-data/pilean-figures"
    check (({ generator := "my-site", folder := some "docs site/", commit := some "abcd",
              flags := #["--figure-repo", "https://e.org"] } : Provenance).commands ==
          "git checkout abcd\ncd 'docs site'\nlake build my-site\n\
            lake exe my-site --output _out --figure-repo https://e.org\n\
            lake exe pilean-verify " ++ folder ++ "\n\
            lake exe my-site --check-figures " ++ folder ++ " --figure-repo https://e.org" &&
        ({ generator := "Main.lean", folder := some "" } : Provenance).commands ==
          "lake lean Main.lean\nlake env lean --run Main.lean --output _out\n\
            lake exe pilean-verify " ++ folder ++ "\n\
            lake env lean --run Main.lean --check-figures " ++ folder)
      "the commands of a page go to the project's folder and run its generator"
    check (has ({} : Provenance).commandsText "in the place of GENERATOR" &&
        has ({} : Provenance).commandsText "In the folder of the site's project" &&
        !has ({ generator := "a", folder := some "" } : Provenance).commandsText "GENERATOR")
      "a page without the name of its generator says what to write in its place"
    let codeMode := fun (args : List String) =>
      (parseWrapperArgs {} args).toOption.map fun w => (w.highlight, w.highlightRequired)
    check (codeMode [] == some (true, false) &&
        codeMode ["--figure-code", "required"] == some (true, true) &&
        codeMode ["--figure-code", "required", "--figure-code", "signatures"] ==
          some (true, true) &&
        codeMode ["--figure-code", "signatures"] == some (false, false) &&
        (parseWrapperArgs {} ["--figure-code", "always"]).toOption.isNone)
      "--figure-code required takes precedence over a request for signatures"
    -- with `required`, a highlighted source that cannot be built stops the build
    let failing ← IO.Process.output
      { cmd := "./.lake/build/bin/pilean-verso-manual-example",
        args := #["--figure-code", "required", "--output",
          (System.FilePath.mk ".lake" / s!"pilean-verso-required-{← IO.monoNanosNow}").toString],
        env := #[("LAKE", some "false")] }
    check (failing.exitCode == 1 &&
        has failing.stderr "figures: error: building the highlighted source failed" &&
        !has failing.stderr "figures: warning: building the highlighted source")
      "with --figure-code required a failed build of the highlighted source fails the build"
    -- a generator that Lean's interpreter runs, as `vbp build` runs one
    let interpreted : System.FilePath := ".lake" / s!"pilean-verso-interpreted-{← IO.monoNanosNow}"
    IO.FS.createDirAll interpreted
    let file := interpreted / "Main.lean"
    IO.FS.writeFile file "import ManualExample.NoExplorer\nopen PILeanVerso.Manual\n\
      def main (args : List String) : IO UInt32 :=\n  \
      withFigures (%doc ManualExample.NoExplorer) site_figures% args fun doc args =>\n    \
      Verso.Genre.Manual.manualMain doc (options := args)\n"
    let interpret := fun (name : String) (args : Array String) => do
      let site := interpreted / name
      let r ← IO.Process.output
        { cmd := "lake", args := #["env", "lean", "--run", file.toString, "--figure-code",
            "signatures", "--output", site.toString] ++ args }
      unless r.exitCode == 0 do IO.println s!"  {r.stderr.trimAscii}"
      let page := site / "html-multi" / "Figures" / "ManualExample.trianglePlot" / "index.html"
      let text ← if r.exitCode == 0 then IO.FS.readFile page else pure ""
      return (r.stderr, text)
    let (said, unnamed) ← interpret "unnamed" #[]
    check (has said "warning: Lean's interpreter runs this generator" &&
        has unnamed "lake exe GENERATOR --output _out" && !has unnamed "lake exe lean" &&
        has unnamed "in the place of GENERATOR")
      "a site that Lean's interpreter builds does not say that its generator is called lean"
    let (said, named) ← interpret "named" #["--figure-generator", "my-site"]
    check (!has said "Lean's interpreter runs this generator" &&
        has named "lake build my-site\nlake exe my-site --output _out" &&
        !has named "GENERATOR" && !has named "lake exe lean")
      "the commands of such a site have the name that the project gives"
    IO.FS.removeDirAll interpreted
    -- standing and page data
    let standingOf := fun (n : String) => (table.entries.find? (·.decl == n)).map (·.standing)
    check (standingOf "ManualExample.trianglePlot" ==
        some (.linked #["ManualExample.trianglePoints_spec"]))
      "a figure linked by figure_links has the standing linked, with its theorem"
    check (standingOf "unlinked" == some (.illustration false))
      "a figure whose theorem is not linked is an unmarked illustration"
    check (← checkCompiledTable table "ManualExample.trianglePlot")
      "only the compiled page table can supply theorem statements"
    let pages := table.pages.toOption.getD {}
    check ((pages["ManualExample.trianglePlot"]?.map (·.theorems.map (·.decl.name))) ==
        some #["ManualExample.trianglePoints_spec"])
      "the page data holds the theorem of the standing"
    check ((pages["ManualExample.trianglePlot"]?.map (·.related.map (·.name))) ==
        some #["ManualExample.trianglePoints", "ManualExample.triangle"])
      "the page data holds the project's declarations the figure uses, nearest first"
    check ((pages["ManualExample.trianglePlot"]?.bind (·.theorems[0]?)).map (·.axioms) ==
        some #["Classical.choice", "Quot.sound", "propext"]) "the theorem's axioms are recorded"
    let unlinkedEntry := table.entries.filter (·.decl == "unlinked")
    let claim := renderSite unlinkedEntry #[{ decl := "unlinked", proves := some "unlinked_self" }] {}
    check (match claim with
        | .error e => has e "not linked to it" && has e "figure_links unlinked unlinked_self"
        | .ok _ => false)
      "a caption naming a theorem the standing does not record fails the build"
    check (!has (standingWords (.illustration false)) linkedLabel &&
        standingWords (.illustration false) == illustrationLabel &&
        standingWords (.linked #["T"]) == linkedLabel ++ ":" &&
        standingWords (.linked #["T", "U"]) == linkedLabel ++ " (2 theorems):")
      "only a linked standing has the label of a linked theorem, an unconditional equation"
    check (standingWords (.conditional #["T"]) == conditionalLabel ++ ":" &&
        standingWords (.conditional #["T", "U"]) == conditionalLabel ++ " (2 theorems):" &&
        standingWords (.partialStatement #["T"]) == partialLabel ++ ":" &&
        standingWords (.partialStatement #["T", "U"]) == partialLabel ++ " (2 theorems):" &&
        [standingWords (.conditional #["T"]), standingWords (.partialStatement #["T"])].all
          (fun w => !has w "unconditional" && !has w linkedLabel) &&
        !has (standingWords (.partialStatement #["T"])) conditionalLabel &&
        !has (standingWords (.conditional #["T"])) partialLabel &&
        [theoremKey (some (.linked #["T"])), theoremKey (some (.partialStatement #["T"])),
          theoremKey (some (.conditional #["T"])), theoremKey none].eraseDups.length == 4 &&
        theoremKey none == (uncheckedLabel, "pilean-source-unchecked") &&
        theoremKey (some (.illustration false)) == theoremKey none)
      "the partial and the conditional standings each have their own label, which claims no \
        unconditional equation, and a source line without a render says the theorem is not \
        checked"
    check (#[standingWords (.illustration false), standingWords (.linked #["T"]),
        standingWords (.partialStatement #["T"]), standingWords (.conditional #["T"]),
        uncheckedLabel, theoremScopeText, theoremLinkText, linkedCheckedText "T",
        partialCheckedText "T", conditionalCheckedText "T"].all fun w =>
          !has w "Tied" && !has w "tied" && !has w "roved by")
      "no sentence of a page says that a figure is tied to its object or proved"
    let trust ← IO.FS.readFile ("../../docs/TRUST.md" : System.FilePath)
    -- Resolve the documented placeholder from the workspace manifest independently of the
    -- revision in the generator's compiled record.
    let packages ← drawingPackages
    let pin := ((packages.find? (·.1 == "leantex")).map (·.2)).getD ""
    let rev := (pin.drop 3).toString
    check (pin.startsWith "at " && rev.length == 40 && rev == leantexBuild.revision)
      "the LeAnTeX revision of the build agrees with the adapter manifest"
    let trust := trust.replace "LeAnTeX at revision R," s!"LeAnTeX at revision {rev},"
    check (!hasWords trust ((linkedCheckedText "T").replace rev (rev ++ "0")))
      "a linked statement with another revision does not match the documented words"
    check (hasWords trust theoremScopeText && hasWords trust theoremLinkText &&
        hasWords trust (linkedCheckedText "T") && hasWords trust (partialCheckedText "T") &&
        hasWords trust (conditionalCheckedText "T") && hasWords trust linkedLabel &&
        hasWords trust partialLabel && hasWords trust conditionalLabel &&
        hasWords trust uncheckedLabel && hasWords trust (linkedCheckedText "T" true) &&
        hasWords trust refusedIllustrationLabel &&
        hasWords trust (trustedLibrariesText #["L₁", "L₂"]))
      "the pages' labels and sentences on what a linked theorem covers are those of \
        docs/TRUST.md"
    check (establishSteps.all (hasWords trust ·))
      "each step of a page's section on establishing a label is in docs/TRUST.md, word for word"
    let step := establishSteps[2]!
    check (!hasWords trust (step.replace "runs none" "runs some") &&
      !hasWords trust (step.replace "It runs none of the project's code. " ""))
      "a changed or missing instruction about project code does not match the quoted step"
    let hostileName := "<b>Establish a label yourself</b> PILean checked that \"x\" & y"
    let named := Lean.Html.render (withName (linkedCheckedText "{T}") hostileName)
    let libs := Lean.Html.render (namesCode #[hostileName, "L"])
    check (has named "<code class=\"pilean-standing-name\">&lt;b&gt;Establish a label \
          yourself&lt;/b&gt; PILean checked that" && !has named "<b>" &&
        (named.splitOn "<code class=\"pilean-standing-name\">").length ==
          ((linkedCheckedText "{T}").splitOn "{T}").length &&
        has libs "<code class=\"pilean-standing-name\">&lt;b&gt;" && !has libs "<b>" &&
        hasWords (textOf named) (linkedCheckedText hostileName))
      "a theorem's or a library's name on a page is text in a code element: its markup is escaped, \
        and the words of PILean's own sentences in it read as a name"
    let weight := fun (sel : String) =>
      match ((cssRule pageCss sel).splitOn "font-weight:").drop 1 with
      | rest :: _ => (rest.splitOn ";").headD "" |>.trimAscii.toString.toNat?
      | [] => none
    check (match weight ".pilean-standing-lead", weight ".pilean-standing-trusted" with
        | some lead, some label => label ≥ 600 && lead ≥ label
        | _, _ => false)
      "the lead \"Claimed by the build:\" has at least the weight of the label that it precedes"
    check (pageSlug "ManualExample.trianglePlot" == "ManualExample.trianglePlot" &&
        pageSlug "a «b»" != pageSlug "a_b_" && (pageSlug "x/../<y>").all
          (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-') &&
        !(pageSlug "..").startsWith ".")
      "a page's address keeps a plain name and confines any other to safe characters"
    -- the link check on a planted site: a page with a `<base>` whose links name a missing file,
    -- a missing id, an id that exists (percent-escaped) and a link with a scheme
    let planted : System.FilePath := ".lake" / s!"pilean-links-{← IO.monoNanosNow}"
    IO.FS.createDirAll (planted / "A" / "B")
    IO.FS.writeFile (planted / "index.html") "<p id=\"top\">x</p>"
    IO.FS.writeFile (planted / "A" / "B" / "index.html") ("<base href=\"./../../\"/>" ++
      "<div><span class=\"pilean-figure-page-anchor\" id=\"r\u00e9\"></span>" ++
      "<a class=\"pilean-page-use\" " ++
      "href=\"A/B/#r%C3%A9\">a</a><a class=\"pilean-page-link\" href=\"A/B/#gone\">b</a>" ++
      "<a class=\"pilean-x\" href=\"C/\">c</a><a href=\"#nowhere\">d</a>" ++
      "<a class=\"pilean-x\" href=\"https://e.org/#y\">e</a>" ++
      "<a class=\"pilean-x\" href=\"#top\">f</a></div>")
    let (n1, p1) ← siteLinkProblems planted
    let (n2, p2) ← siteLinkProblems planted (all := true)
    IO.FS.removeDirAll planted
    check (n1 == 4 && p1.size == 2 && p1.any (has · "has no element with the id gone") &&
        p1.any (has · "no file C/index.html") && n2 == 5 && p2.size == 3 &&
        p2.any (has · "index.html has no element with the id nowhere"))
      "the link check resolves links against the page's <base> and reports a missing file or id"
    check (ciRunHrefOf (some "https://github.com") (some "o/r") (some "42") ==
        some "https://github.com/o/r/actions/runs/42" &&
        ciRunHrefOf (some "https://github.com") (some "o/r") none == none &&
        ciRunHrefOf (some "javascript:x") (some "o/r") (some "1") == none &&
        ciRunHrefOf (some "https://h/x") (some "o/r") (some "1") == none &&
        ciRunHrefOf (some "https://github.com") (some "o/../r") (some "1") == none &&
        ciRunHrefOf (some "https://github.com") (some "o/r\"><b>") (some "1") == none &&
        ciRunHrefOf (some "https://github.com") (some "o/r") (some "1;2") == none)
      "the run's link is made only from well-formed GitHub Actions values"
    let tmp := System.FilePath.mk ".lake" / s!"pilean-verso-manual-test-{← IO.monoNanosNow}"
    let out1 := tmp / "a"
    let out2 := tmp / "b"
    let c1 ← generate ["--output", out1.toString]
    check (c1 == 0) "the example manual is generated"
    let c2 ← generate ["--output", out2.toString]
    check (c2 == 0) "it is generated again"
    let figs := out1 / "html-multi" / "-verso-data" / figureFolder
    let files ← filesBelow figs
    check (files.contains "manifest.json") "the figures folder has its manifest"
    let svgs := files.filter (·.endsWith ".svg")
    check (svgs.size == 68)
      s!"68 SVG files: light, dark, narrow, the explorers' frames, and the motions' animated \
        pictures, key stills (light and dark) and contact sheets ({svgs.size})"
    for f in svgs do
      let t ← IO.FS.readFile (figs / f)
      check (Svg.isInert t) s!"{f} is inert"
    let files2 ← filesBelow (out2 / "html-multi" / "-verso-data" / figureFolder)
    let mut same := files == files2
    for f in files do
      if same then
        same := (← IO.FS.readBinFile (figs / f)) ==
          (← IO.FS.readBinFile (out2 / "html-multi" / "-verso-data" / figureFolder / f))
    check same "two builds write the same figure files"
    let numbers ← IO.FS.readFile (out1 / "html-multi" / "Numbers" / "index.html")
    let pages2 ← IO.FS.readFile (out2 / "html-multi" / "Numbers" / "index.html")
    check (numbers == pages2) "two builds write the same page"
    check (has numbers "Figure 1" && has numbers "Figure 2") "the figures are numbered"
    check (has numbers "alt=\"A line through the points") "the text alternative is the given one"
    check (has numbers "pilean-figure-has-dark" && has numbers "trianglePlot-dark.svg")
      "a figure has its dark picture"
    -- The stylesheets are files of the site, copies of the files of `static/`, and the head of a
    -- page has no `style` element of the adapter.
    let head := (numbers.splitOn "</head>").headD ""
    check (has head "<link rel=\"stylesheet\" href=\"-verso-data/pilean-figure.css\"/>" &&
        has head "<link rel=\"stylesheet\" href=\"-verso-data/pilean-motion.css\"/>" &&
        !has head "pilean-motion-stage" && !has head "--pilean-muted")
      "a page links the adapter's stylesheets and carries none of their rules"
    let data := out1 / "html-multi" / "-verso-data"
    check ((← IO.FS.readFile (data / "pilean-figure.css")) == figureCss &&
        (← IO.FS.readFile (data / "pilean-page.css")) == pageCss &&
        (← IO.FS.readFile (data / "pilean-inline.css")) == inlineCss &&
        (← IO.FS.readFile (data / "pilean-explorer.css")) == explorerCss)
      "the stylesheets' files are written"
    let orderConflicts := sheetOrderConflicts [("pilean-figure.css", figureCss),
      ("pilean-page.css", pageCss), ("pilean-inline.css", inlineCss),
      ("pilean-explorer.css", explorerCss), ("pilean-motion.css", motionCssFile.contents.css),
      ("pilean-player.css", playerCss)]
    check orderConflicts.isEmpty
      s!"no rule of one of the adapter's style sheets depends on the order of the sheets for an \
        element that a rule of another sheet sets too ({orderConflicts.take 3})"
    check motionCssFileAgrees
      "static/pilean-motion.css holds motionCss: write it out again after a change of the rules"
    -- The text of a code panel is Verso's text colour (`#dfe2e7` on `#16181d` in its dark
    -- theme, near black on white in its light one), so the panels and the muted and faint text follow the
    -- theme in both of the dark rules, at 4.5:1 or more; the faint text stays fainter than the
    -- muted text.
    let themes := [("light", cssRule figureCss ":root", "#1f2328", "#ffffff"),
      ("dark (data-theme)", cssRule figureCss "html[data-theme=\"dark\"]", "#dfe2e7", "#16181d"),
      ("dark (system)", cssRule figureCss "html:not([data-theme=\"light\"])", "#dfe2e7",
        "#16181d")]
    for (theme, decls, text, page) in themes do
      let surface := (fallbackHex decls "--pilean-surface").getD text
      let muted := (fallbackHex decls "--pilean-muted").getD page
      let faint := (fallbackHex decls "--pilean-faint").getD page
      check (contrast text surface ≥ 4.5 && contrast muted page ≥ 4.5 &&
          contrast muted surface ≥ 4.5 && contrast faint page ≥ 4.5 &&
          contrast faint surface ≥ 4.5 && contrast faint page < contrast muted page &&
          (fallbackHex decls "--pilean-rule").isSome)
        s!"in the {theme} theme the code panels and the muted and faint text can be read \
          ({contrast text surface}, {contrast muted page}, {contrast muted surface}, \
          {contrast faint page}, {contrast faint surface})"
    check (has numbers s!">{linkedLabel}<" &&
      has numbers "pilean-source-linked" && !has numbers "Proved by" &&
      has numbers "ManualExample.trianglePoints_spec") "the theorem is named"
    check (has numbers "ManualExample/Figures.lean:") "the source line names the file and line"
    check (has numbers "class=\"pilean-figref\"") "the reference links to the figure"
    let marks ← IO.FS.readFile (out1 / "html-multi" / "Marks-over-a-picture" / "index.html")
    check (has marks "pilean-figure-stack" && has marks "-verso-data/backdrop-dark.svg" &&
      has marks "-verso-data/backdrop-light.svg") "a figure is drawn over its backdrop"
    check (has marks "aria-hidden=\"true\"") "the drawing over a backdrop is hidden from readers"
    let motion ← IO.FS.readFile (out1 / "html-multi" / "Motion" / "index.html")
    check ((motion.splitOn "data-bp-motion").length - 1 == 2 &&
        has motion "class=\"pilean-inline-svg pilean-motion-live pilean-motion-wide\"" &&
        has motion "class=\"pilean-inline-svg pilean-motion-live pilean-motion-narrow\"" &&
        has motion "data-say=\"Step 1 of 3: P on the unit circle at (1, 0).\"" &&
        (motion.splitOn "Step 1 of 3: <span class=\"pilean-formula\"><code class=\"math inline\">P</code>\
          <span class=\"pilean-formula-text\">P</span></span> on the unit circle at ").length == 3 &&
        has motion "ManualExample.quarterTurn-key-2-dark.svg" &&
        has motion motionHintText && !has motion "bp_motion_link")
      "the motions are shown inline, with their narrow renditions, their captioned stills and \
        the caption's note, and without the Blueprint's link to its switch"
    let note := "<span class=\"pilean-motion-hint\">Animation; a still replaces it while you \
      point at it or focus it, or after a click or tap until you click elsewhere.</span>"
    check ((motion.splitOn note).length - 1 == 2 && !has motion "pauses on a still")
      "each motion's caption ends with the note that a still covers the picture (whose clock \
        runs on) while it is pointed at or focused, or after a click or tap until a click \
        elsewhere"
    check (stillColumnMin 320 == 240 && stillColumnMin 300 == 225 && stillColumnMin 721 == 541 &&
        stillColumnClasses (some 720) (some 300) == "pilean-stills-w540 pilean-stills-n225" &&
        stillColumnRules (some 720) (some 300) == ".pilean-stills-w540{--pilean-still-w:540px}\
          .pilean-stills-n225{--pilean-still-n:225px}" &&
        stillColumnClasses none none == "" && stillColumnCss.length < 400)
      "a grid of stills has columns of at least three quarters of a still's width, in one small \
        rule"
    check (has motion
          "class=\"pilean-motion-keys pilean-stills-w240\" id=\"quarter-motion-keys\"" &&
        has motion "class=\"pilean-motion-keys pilean-stills-w540 pilean-stills-n225\"" &&
        has motion "<style class=\"pilean-stills-css\">.pilean-stills-w240{--pilean-still-w:240px}\
          </style>" &&
        !has motion "style=\"--pilean-still")
      "the lists of stills are sized from the stills' widths, the narrow ones' on small screens"
    for (ok, what) in playerChecks do check ok what
    for (ok, what) in SceneChecks.checks () do check ok what
    let scenes ← IO.FS.readFile (out1 / "html-multi" / "Scenes" / "index.html")
    let main := (((scenes.splitOn "<main").getD 1 "").splitOn "</main>").headD ""
    let head := (scenes.splitOn "</head>").headD ""
    for (ok, what) in SceneChecks.sitePage head main do check ok what
    check ((motion.splitOn "<div class=\"pilean-player\" hidden").length - 1 == 2 &&
        has motion "<script src=\"-verso-data/pilean-player.js\" defer=\"defer\">" &&
        has motion "href=\"-verso-data/pilean-player.css\"" &&
        (← IO.FS.readFile (data / "pilean-player.js")) == playerJs &&
        (← IO.FS.readFile (data / "pilean-player.css")) == playerCss)
      "every motion has the player's controls, hidden, and the page its script and stylesheet"
    let out4 := tmp / "d"
    let c4 ← generateWithoutMotions ["--output", out4.toString]
    check (c4 == 0) "a manual without motions is generated"
    let mut carrying : Array String := #[]
    for f in ← (out4 / "html-multi").walkDir do
      if ← f.isDir then continue
      let text ← try IO.FS.readFile f catch _ => pure ""
      if has f.toString "pilean-player." || has text "pilean-player." ||
          has text "class=\"pilean-player" then
        carrying := carrying.push f.toString
    check carrying.isEmpty
      s!"no page or file of a manual without motions names the player ({carrying.take 3})"
    -- each motion's wrapper: up to the end of its list of stills
    let motionParts := (motion.splitOn "data-bp-motion").drop 1 |>.map fun p =>
      (p.splitOn "</ol>").headD ""
    check (motionParts.length == 2 && motionParts.all (!has · "<script") &&
        motionParts.all (!hasHandler ·) && motionParts.all (!has · "<a "))
      "a motion's markup has no script, no event handler and no link"
    let figureParts := (numbers.splitOn "<figure").drop 1 |>.map fun p =>
      (p.splitOn "</figure>").headD ""
    check (figureParts.length == 2 && figureParts.all (!has · "<script") &&
      figureParts.all (!has · " on")) "the figures' markup has no script and no event handler"
    let list ← IO.FS.readFile (out1 / "html-multi" / "Figures" / "index.html")
    check (has list "pilean-figure-index" && has list "Figure 3</a> ")
      "the figures page lists them, each number apart from its caption"
    check (has list "ManualExample.radiusSlider" && has list "ManualExample.wordSteps")
      "the figures page lists the explorers"
    check ((list.splitOn "pilean-standing pilean-standing-linked").length - 1 == 2 &&
        (list.splitOn "pilean-standing pilean-standing-partial").length - 1 == 2 &&
        (list.splitOn "pilean-standing pilean-standing-conditional").length - 1 == 1 &&
        (list.splitOn "pilean-standing pilean-standing-illustration").length - 1 == 8)
      "the figures page shows each figure's standing"
    check ((list.splitOn "class=\"pilean-page-link\"").length - 1 == 13 &&
        has numbers "class=\"pilean-page-link\"")
      "the figures page and the source line link each figure's page"
    let (linksChecked, dead) ← siteLinkProblems (out1 / "html-multi")
    for d in dead do IO.println s!"  {d}"
    check (dead.isEmpty && linksChecked > 0)
      s!"each of the {linksChecked} links PILean writes reaches its file and element"
    let pageHref :=
      (((list.splitOn "class=\"pilean-page-link\" href=\"").getD 1 "").splitOn "\"").headD ""
    let (pagePath, pageFrag) := match pageHref.splitOn "#" with
      | [p, f] => (p, f)
      | _ => ("", "")
    let landing ← try IO.FS.readFile (out1 / "html-multi" / pagePath / "index.html")
      catch _ => pure ""
    let slug := ((pagePath.drop 8).toString.splitOn "/").headD ""
    check (pagePath.startsWith "Figures/" && !pageFrag.isEmpty &&
        has landing (s!"id=\"pilean-page-{slug}\"><span class=\"pilean-figure-page-anchor\" " ++
          s!"aria-hidden=\"true\" id=\"{pageFrag}\"></span><div class=\"pilean-page-picture\">"))
      s!"a link to a figure's page lands on the empty anchor at the start of the page ({pageHref})"
    -- the figures' pages
    let pageOf := fun (d : String) => IO.FS.readFile (out1 / "html-multi" / "Figures" / d /
      "index.html")
    let tri ← pageOf "ManualExample.trianglePlot"
    check (has tri "data-pilean-standing=\"linked\"" &&
        has tri s!"{linkedLabel}: " &&
        !has tri "Tied to its object" &&
        hasWords (textOf tri) (linkedCheckedText "ManualExample.trianglePoints_spec") &&
        has tri "data-lean-decl=\"ManualExample.trianglePoints_spec\"" &&
        hasWords (textOf tri) "Axioms: Classical.choice, Quot.sound, propext." &&
        has tri "<code class=\"pilean-standing-name\">ManualExample.trianglePoints_spec</code> \
          has a proof")
      "a linked figure's page names its theorem with its axioms and what PILean checked of it"
    check (has tri ">trianglePoints_spec</" && has tri "panels" && !has tri "two_mul_triangle n")
      "the theorem's statement is shown, not its proof"
    check (hasWords tri theoremScopeText && hasWords tri theoremLinkText)
      "the page says what a linked theorem covers"
    -- theorems that name their figure and say nothing of it: the page shows the weaker standing
    -- that the check gives, what PILean checked and that it checked nothing more, and no linked
    -- theorem and no other weaker standing
    for (d, w) in [("vacuousOr", "partial"), ("vacuousHypothesis", "conditional"),
        ("vacuousBound", "partial")] do
      let pg ← pageOf s!"ManualExample.{d}"
      let t := s!"ManualExample.{d}_spec"
      let (label, text, otherLabel, otherText) := if w == "partial" then
          (partialLabel, partialCheckedText t, conditionalLabel, conditionalCheckedText t)
        else (conditionalLabel, conditionalCheckedText t, partialLabel, partialCheckedText t)
      check (has pg s!"data-pilean-standing=\"{w}\"" &&
          has pg s!"pilean-page-standing pilean-standing-{w}" &&
          has pg s!"{label}: " && !has pg otherLabel && !hasWords (textOf pg) otherText &&
          !has pg "Linked theorem" && !has pg linkedLabel &&
          !hasWords (textOf pg) (linkedCheckedText t) &&
          has pg s!"data-lean-decl=\"{t}\"" && hasWords (textOf pg) text &&
          !hasWords pg theoremScopeText && hasWords pg theoremLinkText &&
          !has pg "Tied to its object" && !has pg "Proved by" && !has pg "proved by" &&
          !has pg "data-pilean-standing=\"proved\"")
        s!"the page of {d}, linked to a theorem that says nothing of it, has the label {w} and \
          says only what was checked"
    check (!has tri partialLabel && !has tri conditionalLabel &&
        !hasWords (textOf tri) (partialCheckedText "ManualExample.trianglePoints_spec") &&
        !hasWords (textOf tri) (conditionalCheckedText "ManualExample.trianglePoints_spec"))
      "a linked figure's page has neither weaker label nor text"
    let nothing ← IO.FS.readFile (out1 / "html-multi" / "Links-that-say-nothing" / "index.html")
    check ((nothing.splitOn s!">{partialLabel}<").length - 1 == 2 &&
        (nothing.splitOn s!">{conditionalLabel}<").length - 1 == 1 &&
        (nothing.splitOn "pilean-source-key pilean-source-partial").length - 1 == 2 &&
        (nothing.splitOn "pilean-source-key pilean-source-conditional").length - 1 == 1 &&
        !has nothing "pilean-source-key pilean-source-linked")
      "the source line under each weaker figure names its theorem with the words of its standing"
    check (has tri "data-lean-decl=\"ManualExample.trianglePoints\"" &&
        has tri "data-lean-decl=\"ManualExample.triangle\"" && has tri "hl lean")
      "the page shows the declarations the figure is built from, highlighted"
    check (hasWords (textOf tri)
          "ok [Claimed by the build: linked to \"ManualExample.trianglePoints_spec\"]" &&
        has tri "pilean-figure-light" && has tri "pilean-figure-dark" &&
        has tri " download " && has tri " bytes")
      "the page has both pictures, its files to download and pilean-verify's verdicts"
    check (has tri "lake exe pilean-verify _out/html-multi/-verso-data/pilean-figures" &&
        has tri "cd verso/manual\nlake build pilean-verso-manual-test\n\
          lake exe pilean-verso-manual-test --output _out" &&
        has tri "From the root of a checkout of the site")
      "the page says how to reproduce, from the root of the repository"
    let slider ← pageOf "ManualExample.radiusSlider"
    check (has slider "data-pilean-standing=\"illustration\"" &&
        has slider "Illustration: it has no theorem" &&
        !has slider "Linked theorem" && has slider "pilean-explorer-frame")
      "an illustration's page says so, and an explorer is embedded"
    let triPage := (((tri.splitOn "class=\"pilean-figure-page").getD 1 "").splitOn "</main>").headD ""
    check (!triPage.isEmpty && !has triPage "<script" && !hasHandler triPage)
      "a figure's page adds no script and no event handler"
    -- explorers and inline pictures
    let ex ← IO.FS.readFile (out1 / "html-multi" / "Explorers" / "index.html")
    let frames := (ex.splitOn "<li class=\"pilean-explorer-frame").length - 1
    check (frames == 9) s!"every frame of both explorers is in the page ({frames})"
    check (has ex "data-poster=\"\"" && has ex "class=\"pilean-explorer-controls\" hidden=\"\"")
      "without script the frames are listed and the controls hidden"
    check (has ex ("<input type=\"range\" data-axis=\"value\" min=\"0\" max=\"4\" " ++
        "step=\"1\" value=\"2\"") &&
      has ex "aria-valuetext=\"8/10\"") "the slider starts at the poster, with its value"
    check (has ex "data-action=\"prev\"" && has ex "data-action=\"next\"" &&
      has ex "Step 1 of 4" && has ex "aria-live=\"polite\"") "the stepper's controls and caption"
    check (has ex "role=\"group\" aria-labelledby=\"radius-caption\"" &&
      has ex "id=\"radius-caption\"") "the explorer is labelled by its caption"
    check (has ex "<script src=\"-verso-data/pilean-explorer.js\" defer=\"defer\">")
      "the explorer's script is a file of the site"
    check (← (out1 / "html-multi" / "-verso-data" / "pilean-explorer.js").pathExists)
      "the script file is written"
    -- a manual without explorers carries neither their script nor their stylesheet
    let out3 := tmp / "c"
    let c3 ← generateWithoutExplorers ["--output", out3.toString]
    check (c3 == 0) "a manual without explorers is generated"
    let mut named : Array String := #[]
    for f in ← (out3 / "html-multi").walkDir do
      if ← f.isDir then continue
      let text ← try IO.FS.readFile f catch _ => pure ""
      if has f.toString "pilean-explorer" || has text "pilean-explorer" then
        named := named.push f.toString
    check named.isEmpty
      s!"no page or file of a manual without explorers names their script or stylesheet \
        ({named.take 3})"
    let pics ← IO.FS.readFile (out3 / "html-multi" / "Pictures" / "index.html")
    check (has pics "href=\"-verso-data/pilean-inline.css\"" && has pics "pilean-inline-frame" &&
      has pics "class=\"pilean-motion")
      "without explorers, the inline picture keeps its stylesheet and the motion is shown"
    check (has ex "html[data-theme=\"dark\"] #radius-x-f0 [fill=\"#ffffff\"]{fill:#16181c}" &&
      has ex "@media (prefers-color-scheme: dark){html:not([data-theme=\"light\"])")
      "inline pictures carry their dark theme rules"
    check (has ex "pilean-has-narrow" && has ex "pilean-inline-narrow")
      "an inline figure carries its narrow rendition"
    check (has ex "<title>ζ^1</title>") "inline titles are in the page"
    let start := "<svg xmlns=\"http://www.w3.org/2000/svg\" class=\"pilean-inline-svg"
    let svgParts := (ex.splitOn start).drop 1 |>.map fun p =>
      start ++ (p.splitOn "</svg>").headD "" ++ "</svg>"
    check (svgParts.length == 11 && svgParts.all Svg.isInert)
      s!"every inline picture is inert ({svgParts.length})"
    check (has ex "data-pilean-file=\"ManualExample/Figures/ManualExample.windowInline.svg\"" &&
      has ex "data-pilean-file=\"ManualExample/Figures/ManualExample.windowInline-narrow.svg\"")
      "an inline picture names its file"
    check (has ex
        "data-pilean-file=\"ManualExample/Figures/ManualExample.radiusSlider-frame-4.svg\"")
      "an explorer's frame names its file"
    check (!has ex "class=\"pilean-decl-link\"" && !has numbers "class=\"pilean-lean-link\"" &&
      !has numbers "class=\"pilean-site-link\"")
      "by default this genre's figures link no declaration"
    let exFigures := (ex.splitOn "<figure").drop 1 |>.map fun p => (p.splitOn "</figure>").headD ""
    let handler := fun (t : String) => ((t.splitOn " on").drop 1).any fun rest =>
      let name := (rest.takeWhile Char.isAlpha).toString
      !name.isEmpty && (rest.drop name.length).startsWith "="
    check (exFigures.length == 3 && exFigures.all (!has · "<script") &&
      exFigures.all (!handler ·)) "the explorers' markup has no script and no event handler"
    IO.println s!"size: the explorers page is {ex.utf8ByteSize} bytes for \
      {svgParts.length} pictures"
    -- the link modes
    let out3 := tmp / "site"
    let c5 ← generate ["--output", out3.toString, "--figure-lean-links", "site"]
    check (c5 == 0) "the manual is generated with links into the site"
    let ex3 ← IO.FS.readFile (out3 / "html-multi" / "Explorers" / "index.html")
    let numbers3 ← IO.FS.readFile (out3 / "html-multi" / "Numbers" / "index.html")
    check (has ex3
        "<a href=\"Numbers/#ManualExample___trianglePoints\" class=\"pilean-decl-link\"" &&
      has numbers3 "id=\"ManualExample___trianglePoints\"")
      "an inline element links to its declaration's documentation, an anchor of the site"
    check (!has ex3 "lean:decl/") "with links into the site there is no lean: link"
    let list3 ← IO.FS.readFile (out3 / "html-multi" / "Figures" / "index.html")
    check (has list3 "class=\"pilean-site-link\" href=\"Numbers/#triangle\"")
      "the figures page links a figure's declaration to the figure"
    let (siteChecked, siteDead) ← siteLinkProblems (out3 / "html-multi")
    for d in siteDead do IO.println s!"  {d}"
    check (siteDead.isEmpty && siteChecked > linksChecked)
      s!"with links into the site, each of the {siteChecked} links PILean writes reaches its target"
    let out4 := tmp / "ideil"
    let c6 ← generate ["--output", out4.toString, "--figure-lean-links", "ideil"]
    let ex4 ← IO.FS.readFile (out4 / "html-multi" / "Explorers" / "index.html")
    check (c6 == 0 && has ex4 "href=\"lean:decl/ManualExample.trianglePoints\"")
      "the editor's links are written on request"
    -- a damaged copy is found
    let damaged := tmp / "damaged"
    IO.FS.createDirAll damaged
    for f in files do
      let dst := damaged / f
      if let some p := dst.parent then IO.FS.createDirAll p
      IO.FS.writeBinFile dst (← IO.FS.readBinFile (figs / f))
    if let some f := svgs[0]? then IO.FS.writeFile (damaged / (f : String)) "<svg/>"
    let c3 ← generate ["--check-figures", damaged.toString]
    check (c3 == 1) "--check-figures fails on a damaged copy"
    let c4 ← generate ["--check-figures", figs.toString]
    check (c4 == 0) "--check-figures passes on the written folder"
    IO.FS.removeDirAll tmp
  let ((), (fails, n)) ← run.run (0, 0)
  IO.println s!"checks: {n - fails} of {n} hold"
  return if fails == 0 then 0 else 1
