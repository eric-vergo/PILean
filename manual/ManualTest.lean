/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import PILeanManual.Revision
import PILeanManual.ApiScope
import PILeanManual.PageFiles
import PILeanManual.ChapterCode
import PILeanManual.CodeChecks
import PILeanManual.CodeColors
import PILean
import PILeanVersoManual.SiteLinks

/-!
# The manual's checks

`lake test` (run from the manual's folder) checks:

1. *The page files.* The API reference has exactly one page file per module of the core, and the
   files are what `lake exe pilean-manual-pages` writes (`PILeanManual.Pages.stale`).
2. *Coverage.* Every public declaration of every core module (`PILeanManual.publicDecls`) has
   its docstrings or is on the allow-list (`PILeanManual.apiAllowed?`). The counts are printed;
   any uncovered declaration fails the check, with its name. The environment is the core's, read
   from its built modules (`PILean`, `PILean.Trust.Attr` and `PILean.Trust.AuditSources`).
3. *A generated site.* The generator (`pilean-manual`, built first) writes the site into a scratch
   folder: it must exit 0; every core module must have its page; the figures folder must agree with
   its manifest as `pilean-verify` checks it (`PILean.Trust.verifyDir`: every listed file there, of
   its size, hash, format and source record, and no other file); `pilean-audit`, run as the
   manual's self-check on the module `PILeanManual`, must classify every figure again as the
   manifest and the files record (`PILean.Trust.Audit`); every figure a page refers to must
   be a file of that manifest, and every file of the manifest must be referred to by a page; every
   SVG figure must pass `PILean.Svg.isInert`; every link must show text (`emptyLinks`), and every
   link into the site must reach its file and the element its fragment names
   (`PILeanVerso.siteLinkProblems`, over all the links of the site); the coverage page must print
   the counts of step 2; no figure's page may show a declaration by its signature only (its
   highlighted source was missing); and no page may name a path of the machine it was built on
   (`machinePaths`: the folders of this build and the home folder, and the usual forms of home and
   temporary folders on macOS, Linux and Windows).
4. *The programs of the pages.* `FirstProgram/FirstPictures.lean`, which Getting Started
   shows, is run with `lean --run` against the core's built library in a scratch folder, and must
   write its five files. Then each page that shows a program (`pagePrograms`; a page that is not in
   this list fails the check) is followed as a reader follows it: `lake new` makes a project, once
   with a `lakefile.lean` and once with a `lakefile.toml`, the files that the page shows and its
   lines for the requirement and for the program are added, and `lake exe` must build the program
   and write its files (`checkProgramProject`). The project of Getting Started with the root `Main`
   for the program must fail, because the executable of `lake new` has that root. The example of the
   page about a theorem on a figure compiles too.

5. *The tables of the range.* The tables of the page `PILeanManual/Range.lean` are the tables
   of `docs/TIKZ-RANGE.md`, cell for cell and in the same order (`markdownTables`, `versoTables`).
   The Markdown file is the master copy, and `tools/range-page.py` writes the page from it. Each
   row that is present or partial names a declaration or a module, and Lean finds each of these
   names (`rangeProblems`).

6. *The code of the guide.* For each chapter of the guide, and for the pages about builds and
   source records, the code that the page shows is put into
   one file, as a reader copies it: the `import` lines and the `open` lines from the top of the
   chapter, and then each Lean block that the page shows (`PILeanManual.ChapterCode`). Lean
   compiles each file with no error and no warning. A file without its `open` lines must fail. The
   chapter on the objects of Mathlib needs Mathlib, so its code is compared with modules of
   `with-mathlib/` instead (`checkMathlibText`).

7. *The code that is not elaborated by a page.* The colors of code have enough contrast with each
   background (`PILeanManual.CodePalette.lowContrasts`), and each page has them. The page Getting
   Started shows the text of `FirstPictures.lean` as the file is now. The scanners of project files
   and shells find the right words. The manual reads each stored example of `pilean-mathlib`, and it
   refuses each of the changed copies of `PILeanManual.codeChecks`.

`lake test -- --examples` runs the check of the code of the guide alone, and
`lake test -- --examples Scenes Plots` runs it on the named chapters. `lake test -- --programs` runs
the programs of the pages alone, and `lake test -- --range` looks up the names of the range alone.
The generator and its site are not used there.

Each scanner is also run on a planted page that it must report.
-/

open Lean PILeanManual

/-- The files below `dir`, recursively. -/
partial def filesBelow (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← filesBelow e.path) else out := out.push e.path
  return out

/-- True if `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The text of `html` without its tags, with the characters that HTML escapes. -/
def shownText (html : String) : String := Id.run do
  let mut text := ""
  let mut inTag := false
  for c in html.toList do
    if c == '<' then inTag := true
    else if c == '>' then inTag := false
    else if !inTag then text := text.push c
  return [("&quot;", "\""), ("&#39;", "'"), ("&lt;", "<"), ("&gt;", ">"), ("&amp;", "&")].foldl
    (fun t (a, b) => t.replace a b) text

/-- The opening tags of the links in `html` that show no text: an `<a ` element with an `href`
whose content, with its tags removed, is empty or white space, that holds no image with a
non-empty `alt` text, and that has no `aria-label` and no `title` attribute either. -/
def emptyLinks (html : String) : Array String := Id.run do
  let mut out := #[]
  for piece in (html.splitOn "<a ").drop 1 do
    let tag := (piece.splitOn ">").head!
    if !has tag "href=" || has tag "aria-label=" || has tag "title=" then continue
    let content := ((piece.drop (tag.length + 1)).toString.splitOn "</a>").head!
    let mut text := ""
    let mut inTag := false
    for c in content.toList do
      if c == '<' then inTag := true
      else if c == '>' then inTag := false
      else if !inTag then text := text.push c
    let alts := ((content.splitOn "alt=\"").drop 1).map fun a => (a.splitOn "\"").head!
    if text.trimAscii.isEmpty && alts.all (·.trimAscii.isEmpty) then
      out := out.push ("<a " ++ tag ++ ">")
  return out

/-- The entries of `forbidden` (paths of the machine) that `text` names; empty entries are
skipped. -/
def machinePaths (text : String) (forbidden : Array String) : Array String :=
  forbidden.filter fun p => !p.isEmpty && has text p

/-- The figure files the pages refer to: every path after `pilean-figures/` up to a quote. -/
def figureRefs (html : String) : Array String :=
  ((html.splitOn "pilean-figures/").drop 1).toArray.map fun r =>
    ((r.splitOn "\"").head!.splitOn "'").head!

/-- The environment of the core's built modules (`PILean`, `PILean.Trust.Attr` and
`PILean.Trust.AuditSources`, which imports every module of the core). -/
unsafe def coverageEnv : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules #[{ module := `PILean }, { module := `PILean.Trust.Attr },
    { module := `PILean.Trust.AuditSources }] {} (loadExts := true)

/-- The coverage of the core's API in the environment `env`. -/
def coverage (env : Environment) : IO (Nat × Nat × Nat × Nat × Array Name) := do
  let ctx : Core.Context := { fileName := "<coverage>", fileMap := default }
  let (r, _) ← (coverageCounts.run ctx { env }).toIO (fun _ => IO.userError "coverage failed")
  return r

/-- The cells of a table row of Markdown (`| a | b |`), trimmed. -/
def markdownCells (line : String) : Array String :=
  let parts := (line.splitOn "|").map (·.trimAscii.toString)
  ((parts.drop 1).dropLast).toArray

/-- The tables of a Markdown text: for each run of lines that start with `|`, its rows of
cells, without the row of dashes under the header. -/
def markdownTables (text : String) : Array (Array (Array String)) := Id.run do
  let mut out := #[]
  let mut cur : Array (Array String) := #[]
  for line in text.splitOn "\n" ++ [""] do
    if line.startsWith "|" then
      let cells := markdownCells line
      unless cells.all (fun c => c.all (· == '-')) do cur := cur.push cells
    else if !cur.isEmpty then
      out := out.push cur
      cur := #[]
  return out

/-- The tables of a Verso source (`:::table`): for each table, its rows of cells. A row starts
with `*`, a cell with `  * `, and a cell goes on in the lines that follow it. -/
def versoTables (text : String) : Array (Array (Array String)) := Id.run do
  let mut out := #[]
  let mut rows : Array (Array String) := #[]
  let mut inTable := false
  for line in text.splitOn "\n" do
    if line.startsWith ":::table" then
      inTable := true
      rows := #[]
    else if inTable && line == ":::" then
      inTable := false
      out := out.push rows
    else if inTable && line == "*" then
      rows := rows.push #[]
    else if inTable && line.startsWith "  * " then
      rows := rows.modify (rows.size - 1) (·.push (line.drop 4).toString)
    else if inTable && line.startsWith "    " then
      rows := rows.modify (rows.size - 1) fun r =>
        r.modify (r.size - 1) (· ++ " " ++ (line.drop 4).toString)
  return out

/-- The tables that the range page mirrors: all but the table of words. -/
def mirrored (ts : Array (Array (Array String))) : Array (Array (Array String)) :=
  ts.filter fun t => !(t[0]? >>= (·[0]?)).any (· == "Word")

/-- The environment in which the names of the range are looked up: every module of the core, and the
adapter for pages. -/
unsafe def rangeEnv : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := `PILean }, { module := `PILean.Trust.Attr },
    { module := `PILean.Trust.AuditSources }, { module := `PILeanVersoManual }] {}

/-- The names of the declarations of the source files of `pilean-mathlib` in `dir`, each as its file
writes it, without the namespace. -/
partial def mathlibNames (dir : System.FilePath) : IO (Std.HashSet String) := do
  let mut names : Std.HashSet String := {}
  for f in ← dir.walkDir do
    if f.extension == some "lean" then
      for line in (← IO.FS.readFile f).splitOn "\n" do
        let ws := (line.splitOn " ").dropWhile fun w =>
          w.startsWith "@[" || w == "noncomputable" || w == "protected"
        if let kind :: name :: _ := ws then
          if ["def", "abbrev", "structure"].contains kind then
            names := names.insert (name.splitOn "_root_.").getLast!
  return names

/-- The problems of the rows of the range (the tables with a column "PILean"). A row that is present
or partial names a declaration or a module at the start of that cell; `known` tells if a name is
one. A name of `pilean-mathlib` is one of `mathlib` or ends with one, and its row shows a file of
the folder `with-mathlib`. -/
def rangeProblems (known : String → Bool) (mathlib : Std.HashSet String)
    (tables : Array (Array (Array String))) : Array String := Id.run do
  let mut out := #[]
  for t in tables do
    unless t[0]? == some #["Capability", "Reference", "PILean", "Where to look", "What is exact"] do
      if t[0]?.any (·[0]? == some "Capability") then
        out := out.push s!"a table has the columns {t[0]!}"
      continue
    for row in t.extract 1 t.size do
      let cell := row.getD 2 ""
      if cell.startsWith "absent" then continue
      unless cell.startsWith "present: `" || cell.startsWith "partial: `" do
        out := out.push s!"{row.getD 0 ""}: {cell}"
        continue
      let parts := (((cell.splitOn "; ").headD "").splitOn "`").toArray
      for i in [1:parts.size:2] do
        let name := parts[i]!
        let ends := (List.range (name.splitOn ".").length).map fun k =>
          ".".intercalate ((name.splitOn ".").drop k)
        unless known name ||
            ((row.getD 3 "").contains "with-mathlib/" && ends.any mathlib.contains) do
          out := out.push s!"{row.getD 0 ""}: there is no `{name}`"
  return out

/-- Capabilities with a function of the library that the range has to name. -/
def rangeSamples : List (String × String) :=
  [("Barycentric coordinates", "Picture.Geo.barycentric"),
    ("Right-angle mark", "Picture.rightAngle"),
    ("Text width, alignment and line breaks in a node", "Picture.Elem.textWidth"),
    ("Tangent coordinate system", "Picture.Geo.tangents"),
    ("Brace and brace with label", "Picture.brace"),
    ("Modular fundamental domain", "Hyperbolic.Modular.domain"),
    ("Horizontal bars", "Picture.bars"),
    ("Slides: one page or numbered still for each named break", "Scene.toSlides"),
    ("Play, pause and scrub controls on a page", "PILeanVerso.Film")]

/-- Checks the names of the tables of the range in `docs/TIKZ-RANGE.md`. -/
unsafe def checkRange (repo : System.FilePath) (check : Bool → String → IO Unit) : IO Unit := do
  let tables := markdownTables (← IO.FS.readFile (repo / "docs" / "TIKZ-RANGE.md"))
  let env ← rangeEnv
  let mods : Std.HashSet Name := .ofArray env.header.moduleNames
  let known (s : String) : Bool :=
    let n := s.toName
    env.contains (`PILean ++ n) || env.contains n || mods.contains (`PILean ++ n)
  let mathlib ← mathlibNames (repo / "with-mathlib" / "PILeanMathlib")
  let problems := rangeProblems known mathlib tables
  for p in problems do IO.println s!"  {p}"
  let rows := tables.flatten.filter fun r =>
    (r.getD 2 "").startsWith "present" || (r.getD 2 "").startsWith "partial"
  check (problems.isEmpty && rows.size > 400)
    s!"Lean finds each name of the {rows.size} rows of the range that PILean has"
  let missing := rangeSamples.filter fun (cap, name) =>
    !rows.any fun r => r[0]? == some cap && (r.getD 2 "").contains s!"`{name}`"
  for (cap, name) in missing do IO.println s!"  the row '{cap}' does not name `{name}`"
  check missing.isEmpty "the range names functions that a reader looks for"
  let head := #["Capability", "Reference", "PILean", "Where to look", "What is exact"]
  let planted := #[#[head, #["a", "b", "present: `Picture.noSuchThing`", "c", "d"],
    #["e", "b", "present: by hand", "c", "d"], #["f", "b", "absent", "none", "none"]]]
  check ((rangeProblems known mathlib planted).size == 2)
    "a name that is not in the library, and a row without a name, are reported"

/-- The arguments of `lean` that load the precompiled libraries of LeAnTeX, as Lake loads them. -/
def texLibraries (repo : System.FilePath) : Array String :=
  let lib := repo / ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib"
  let ext := if System.Platform.isWindows then "dll"
    else if System.Platform.isOSX then "dylib" else "so"
  #["libleantex_LeAnTeX", "libleantex_LeAnTeXFonts"].map fun f =>
    s!"--load-dynlib={(lib / s!"{f}.{ext}").toString}"

/-- The text without its white space. -/
def squeezed (s : String) : String := String.ofList (s.toList.filter (!·.isWhitespace))

/-- The calls in the cells of the second column of the table of the objects of Mathlib: what is in
backquotes and has the form `call : T`, where `T` is a type that is drawn. The names after `for` have
other types. -/
def tableCalls (page : String) : Array (String × String) :=
  let types := ["Diagram", "Picture ℚ", "Plot.Figure", "Plot.Series", "Elem ℚ", "Elem (QSqrt 3)",
    "Elem (PolygonField n)"]
  let rows := (versoTables page).filter (·[0]?.any (· == #["Object", "Call", "What it draws"]))
  rows.flatten.flatMap fun row =>
    let code := ((row.getD 1 "").splitOn "`").toArray
    (Array.range code.size).filterMap fun i => do
      guard (i % 2 == 1)
      let type ← types.find? fun t => code[i]!.endsWith s!" : {t}"
      return ((code[i]!.dropEnd (type.length + 3)).toString, type)

/-- Checks the code of the chapter on the objects of Mathlib, which the manual does not compile: the
first picture is the module `PILeanMathlibTest.FirstPicture`, the project of its commands is the one
that the page and the README of `pilean-mathlib` make, the lines for the code of the chapter
are the first lines of `PILeanMathlibTest.ChapterCalls`, and this module has each call of the table
with its type. The tests of `pilean-mathlib` compile both modules. -/
def checkMathlibText (check : Bool → String → IO Unit) : IO Unit := do
  let page ← IO.FS.readFile ("PILeanManual" / "Guide" / "MathlibObjects.lean")
  let blocks := (ChapterCode.fences page).filter (·.info == "leanText")
    |>.map fun f => "\n".intercalate f.body.toList
  let root : System.FilePath := ".." / "with-mathlib" / "PILeanMathlibTest"
  -- a module without the licence header and without its docstring
  let code (file : String) : IO (Option String) := do
    let parts := (fromFirstImport (← IO.FS.readFile (root / file))).splitOn "/-!\n"
    let rest := "-/\n\n".intercalate (((parts.getD 1 "").splitOn "-/\n\n").drop 1)
    return if parts.length < 2 || rest.isEmpty then none
      else some ("/-!\n".intercalate ((parts.headD "" ++ rest) :: parts.drop 2)).trimAscii.toString
  let first ← code "FirstPicture.lean"
  check (first.any blocks.contains)
    "the first picture of the chapter on Mathlib is the module that pilean-mathlib compiles"
  let readme ← IO.FS.readFile (".." / "with-mathlib" / "README.md")
  for (name, text) in [("the chapter on Mathlib", page),
      ("the README of pilean-mathlib", readme)] do
    -- the names of the project in the commands that make it, and of the module of the picture
    let after (key : String) := (((text.splitOn key).drop 1).map fun rest =>
      (rest.takeWhile Char.isAlphanum).toString).filter (!·.isEmpty)
    let made := after "lake new "
    let used := after "lake build " ++ after "pilean-mathlib-show pictures "
    check (made.length == 2 && used.length == 2 && (made ++ used).eraseDups.length == 1 &&
        made.all fun p => text.contains s!"`{p}/Pictures.lean`")
      s!"{name} makes the project whose name its commands use ({made}, {used})"
  let calls := (← code "ChapterCalls.lean").getD ""
  check (blocks.contains ((calls.splitOn "\n\n/-!").headD "").trimAscii.toString)
    "the lines for the code of the chapter on Mathlib are those of the module with the calls"
  let known := squeezed calls
  let table := tableCalls page
  check (table.size ≥ 50) s!"the table of the objects of Mathlib has its calls ({table.size})"
  for (call, type) in table do
    let ends := ["example", "noncomputable", "end", "/-"]
    let parts := known.splitOn s!":{squeezed type}:={squeezed call}"
    check (parts.tail.any fun after => ends.any (after.startsWith ·))
      s!"the call `{call}` of the table of the objects of Mathlib is compiled as `{type}`"

/-- Checks that the code of Getting Started, of each chapter of the guide and of the two pages about
builds and records, or of the pages `only`, compiles as a reader copies it
(`PILeanManual.ChapterCode`). -/
def checkExamples (check : Bool → String → IO Unit) (only : List String := []) : IO Unit := do
  let guide : System.FilePath := "PILeanManual" / "Guide"
  let names := ((← guide.readDir).map (·.fileName)).filter (·.endsWith ".lean")
  let names := (names.map fun n => (n.dropEnd 5).toString).qsort (· < ·)
  let names := #["GettingStarted"] ++ names ++ #["Builds", "Sources"]
  let fileOf (n : String) : System.FilePath :=
    if n == "GettingStarted" then "PILeanManual" / "GettingStarted.lean"
    else if n == "Builds" || n == "Sources" then "PILeanManual" / "Trust" / s!"{n}.lean"
    else guide / s!"{n}.lean"
  for n in only do check (names.contains n) s!"the manual has the page {n}"
  let names := if only.isEmpty then names else names.filter only.contains
  let repo ← IO.FS.realPath ".."
  let lean := ((← findSysroot) / "bin" / "lean").toString
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let path := (← IO.Process.run
    { cmd := lake, args := #["env", "printenv", "LEAN_PATH"] }).trimAscii
  let dir : System.FilePath := ".lake" / s!"pilean-manual-examples-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  -- what Lean says about a file: nothing when it has no error and no warning
  let compile (name code : String) : IO String := do
    let file := dir / s!"{name}.lean"
    IO.FS.writeFile file code
    let out ← IO.Process.output
      { cmd := lean, args := texLibraries repo ++ #["-DwarningAsError=true", file.toString],
        env := #[("LEAN_PATH", some path.toString)] }
    return if out.exitCode == 0 then "" else s!"exit {out.exitCode}\n{out.stdout}{out.stderr}"
  let mut files := #[]
  let mut silent := #[]
  for n in names do
    match ChapterCode.chapterFile (← IO.FS.readFile (fileOf n)) with
    | .ok (some code) => files := files.push (n, code)
    | .ok none => silent := silent.push n
    | .error e => check false s!"the chapter {n} starts with the lines of its file: {e}"
  if only.isEmpty then
    check (silent == #["MathlibObjects", "Packages"])
      s!"only the chapters MathlibObjects and Packages have no code that the manual compiles \
        ({silent})"
    checkMathlibText check
  -- four files at a time
  let mut start := 0
  while start < files.size do
    let tasks ← (files.extract start (start + 4)).mapM fun (n, code) =>
      return (n, ← IO.asTask (compile n code) .dedicated)
    for (n, t) in tasks do
      let said ← IO.ofExcept t.get
      unless said.isEmpty do IO.println s!"  {said.trimAscii}"
      check said.isEmpty s!"the code of the chapter {n} compiles as the page shows it"
    start := start + 4
  let page := "```\nimport PILean\n```\n```lean\nopen PILean\n```\n# A\n```lean -show\n\
    def a := 1\n```\n```lean (name := x)\n#eval Rgba.hex ⟨0, 0, 0, 255⟩\n```\n"
  let good := match ChapterCode.chapterFile page with
    | .ok (some code) => code
    | _ => ""
  check (good == "import PILean\n\nopen PILean\n\n#eval Rgba.hex ⟨0, 0, 0, 255⟩\n" &&
      (← compile "Good" good).isEmpty)
    "the file of a small page has its lines and its shown blocks, and compiles"
  check (!(← compile "Planted" (good.replace "open PILean\n" "")).isEmpty)
    "a file without its `open` lines is reported"
  let refused (text : String) : Bool := (ChapterCode.chapterFile text) matches .error _
  check (refused (page.replace "```\nimport PILean\n```\n" "") &&
      refused (page.replace "```lean\nopen PILean\n```\n" "") &&
      refused (page.replace "```\nimport" "# B\n```\nimport"))
    "a page without its `import` lines, without its `open` lines, or with a heading before them is \
      reported"
  IO.FS.removeDirAll dir

/-- The files that the program of Getting Started writes. -/
def programFiles : List String :=
  ["triangle.svg", "trig.svg", "trig-dark.svg", "trig.png", "pythagoras.svg"]

/-- True if the folder `dir` has each of the files, with the start of its format. -/
def wrote (dir : System.FilePath) (files : List String) : IO Bool :=
  files.allM fun (f : String) => do
    try
      let bytes ← IO.FS.readBinFile (dir / f)
      let starts (s : ByteArray) : Bool := bytes.extract 0 s.size == s
      return if f.endsWith ".png" then starts PILean.Png.pngSignature
        else if f.endsWith ".pdf" then starts "%PDF-".toUTF8
        else if f.endsWith ".svg" then starts "<?xml".toUTF8
        else bytes.size > 0
    catch _ => return false

/-- A page that shows a program for a project of the reader, and what the check needs to know of
it. -/
structure PageProgram where
  /-- The source of the page, below `PILeanManual`. -/
  page : System.FilePath
  /-- The name of the executable. -/
  exe : String
  /-- The arguments of the page's command after the name. -/
  args : List String := []
  /-- Files that the program writes, relative to the project. -/
  writes : List String
  /-- True if the project requires `pilean-verso-manual` in the place of `pilean`. -/
  verso : Bool := false

/-- The pages that show a program with its lines for a lakefile. -/
def pagePrograms : List PageProgram :=
  [{ page := "GettingStarted.lean", exe := "first-pictures", writes := programFiles },
    { page := "Guide" / "Scenes.lean", exe := "film", writes := ["square.svg"] },
    { page := "Guide" / "Panels.lean", exe := "panels", writes := ["two-panels.svg"] },
    { page := "Guide" / "Packages.lean", exe := "my-manual", args := ["--output", "_out"],
      writes := ["_out/html-multi/index.html", "_out/html-multi/The-Middle-Point/index.html",
        "_out/html-multi/-verso-data/pilean-figures/MyManual/middle.svg"],
      verso := true },
    { page := "Trust" / "Builds.lean", exe := "my-figures",
      writes := ["figures/MyFigures/middle.svg", "figures/MyFigures/middle.png",
        "figures/MyFigures/middle.pdf", "figures/manifest.json"] }]

/-- What a page shows for a project of the reader. -/
structure ShownProject where
  /-- The Lean files, each with its name. -/
  files : Array (String × String)
  /-- The lines for the end of a `lakefile.lean`. -/
  lean : Array String
  /-- The lines for the end of a `lakefile.toml`. -/
  toml : Array String

/-- The files and the lines for a lakefile that the source `text` of a page shows. A file is a block
that starts with an `import` line, or the block of a file of the repository, after a paragraph that
names it: the last name in backquotes that ends with `.lean` and is not the lakefile. The lines of a
lakefile are the blocks that start with a library or an executable. The text of a file of the
repository is read from `repo`. -/
def shownProject (repo : System.FilePath) (text : String) : IO ShownProject := do
  let lines := (text.splitOn "\n").toArray
  let mut out : ShownProject := { files := #[], lean := #[], toml := #[] }
  for f in ChapterCode.fences text do
    let first := f.body[0]?.getD ""
    let code := "\n".intercalate f.body.toList ++ "\n"
    if f.isText && (first.startsWith "lean_exe " || first.startsWith "lean_lib ") then
      out := { out with lean := out.lean.push code }
    else if f.isText && (first == "[[lean_exe]]" || first == "[[lean_lib]]") then
      out := { out with toml := out.toml.push code }
    else if (f.isText && first.startsWith "import ") || f.info.startsWith "fileText " then
      -- the paragraph before the block
      let mut paragraph := ""
      let mut n := f.line - 1
      while n > 0 && lines[n - 1]!.isEmpty do n := n - 1
      while n > 0 && !lines[n - 1]!.isEmpty do
        paragraph := lines[n - 1]! ++ "\n" ++ paragraph
        n := n - 1
      let quoted := ((paragraph.splitOn "`").toArray.mapIdx fun i s => (i, s)).filterMap
        fun (i, s) => if i % 2 == 1 && s.endsWith ".lean" && s != "lakefile.lean" then some s
          else none
      if let some name := quoted.back? then
        let code ← if f.info.startsWith "fileText " then
            IO.FS.readFile (repo / ((f.info.splitOn "\"").getD 1 ""))
          else pure code
        out := { out with files := out.files.push (name, code) }
  return out

/-- The entries of a `lake-manifest.json` that name the built folders of the packages of the manual,
`here`, by absolute paths. They stand for what `lake update` writes, so a project needs no network.
LeAnTeX is the copy of the manual too: with another copy Lake builds the library again.
Without `verso`, they are only those of PILean and LeAnTeX. -/
def localPackages (here : System.FilePath) (verso : Bool) : IO (Array Json) := do
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (here / "lake-manifest.json")))
  let packages ← IO.ofExcept (manifest.getObjVal? "packages" >>= (·.getArr?))
  packages.filterMapM fun p => do
    let name : String ← IO.ofExcept (p.getObjValAs? String "name")
    let short := (name.replace "«" "").replace "»" ""
    unless verso || short == "pilean" || short == "leantex" do return none
    let config ← IO.ofExcept (p.getObjValAs? String "configFile")
    let scope ← IO.ofExcept (p.getObjValAs? String "scope")
    let dir ← match p.getObjValAs? String "dir" with
      | .ok dir => IO.FS.realPath (here / dir)
      | .error _ => IO.FS.realPath (here / ".lake" / "packages" / short)
    return some <| Json.mkObj [("type", "path"), ("scope", scope), ("name", name),
      ("dir", dir.toString), ("manifestFile", "lake-manifest.json"), ("configFile", config),
      ("inherited", short != (if verso then "pilean-verso-manual" else "pilean"))]

/-- Checks that the program of a page works in a project that `lake new` makes, for the
`lakefile.lean` or, with `toml`, for the `lakefile.toml`. The files, the lines of the lakefile and
the lines of the requirement are those that the pages show, as they are. In the `lakefile.lean` the
requirement is above the `package` declaration, and the other lines are at the end of the file.
With `clash`, the same project with the root `Main` for the program must fail, because the
executable of `lake new` has that root. -/
def checkProgramProject (check : Bool → String → IO Unit) (p : PageProgram) (toml : Bool)
    (clash : Bool := false) : IO Unit := do
  let form := if toml then "lakefile.toml" else "lakefile.lean"
  let what := s!"the program `{p.exe}` of the page {p.page} ({form})"
  let shown ← shownProject ".." (← IO.FS.readFile ("PILeanManual" / p.page))
  -- the page with the lines of the requirement
  let source : System.FilePath :=
    if p.verso then "Guide" / "Packages.lean" else "GettingStarted.lean"
  let blocks := (ChapterCode.fences (← IO.FS.readFile ("PILeanManual" / source))).filter (·.isText)
  let package := if p.verso then "pilean-verso-manual" else "pilean"
  let reqs := blocks.filter fun b =>
    let first := b.body[0]?.getD ""
    if toml then first == "[[require]]" && b.body[1]? == some s!"name = \"{package}\""
    else first.startsWith s!"require {if p.verso then s!"«{package}»" else package} from"
  let exes := if toml then shown.toml else shown.lean
  let (#[req], #[exe]) := (reqs.map fun b => "\n".intercalate b.body.toList ++ "\n", exes)
    | check false s!"{what} has one block for the requirement ({reqs.size}) and one for the \
        lakefile ({exes.size})"
  if shown.files.isEmpty then
    check false s!"{what} has files with their names"
    return
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let scratch : System.FilePath := ".lake" / s!"pilean-manual-project-{← IO.monoNanosNow}"
  IO.FS.createDirAll scratch
  let made ← IO.Process.output
    { cmd := lake, cwd := scratch, args := #["new", "pictures", if toml then ".toml" else ".lean"] }
  let project := scratch / "pictures"
  let config := project / form
  unless made.exitCode == 0 && (← config.pathExists) do
    check false s!"`lake new` makes a project ({form}): {made.stderr.trimAscii}"
    IO.FS.removeDirAll scratch
    return
  let template ← IO.FS.readFile config
  let settings (exe : String) : String :=
    if toml then template ++ "\n" ++ req ++ "\n" ++ exe
    else template.replace "\npackage " s!"\n{req}\npackage " ++ "\n" ++ exe
  let manifest := Json.mkObj [("version", "1.1.0"), ("packagesDir", ".lake/packages"),
    ("name", "pictures"), ("lakeDir", ".lake"),
    ("packages", .arr (← localPackages (← IO.FS.realPath ".") p.verso))]
  IO.FS.writeFile (project / "lake-manifest.json") manifest.pretty
  for (name, code) in shown.files do IO.FS.writeFile (project / name) code
  -- git may use local files only: the run fetches nothing
  let run : IO IO.Process.Output := IO.Process.output
    { cmd := lake, cwd := project, args := #["exe", p.exe] ++ p.args.toArray,
      env := #[("GIT_ALLOW_PROTOCOL", some "file")] }
  if clash then
    let planted := exe.replace "FirstPictures" "Main"
    IO.FS.writeFile config (settings planted)
    let refused ← run
    check (planted != exe && refused.exitCode != 0 &&
        has refused.stderr "has the same root module")
      s!"a program with the root of the executable of `lake new` is reported ({form})"
  IO.FS.writeFile config (settings exe)
  let ran ← run
  let good := ran.exitCode == 0 && (← wrote project p.writes)
  unless good do IO.println s!"  {ran.stdout.trimAscii}\n  {ran.stderr.trimAscii}"
  check good s!"{what} works in a project of `lake new` as the page shows it"
  IO.FS.removeDirAll scratch

/-- The pages below `PILeanManual`, without the pages of the API, whose source `text` shows a
program: a text block with an executable of a lakefile, or a block with a `main`. -/
def pagesWithPrograms : IO (Array String) := do
  let mut out := #[]
  let pages := (← filesBelow "PILeanManual").filter fun f =>
    f.toString.endsWith ".lean" && !f.components.contains "Api"
  for f in pages do
    -- a page is a `#doc`; the other modules are code of the manual
    let text ← IO.FS.readFile f
    unless has text "\n#doc (Manual)" do continue
    if (ChapterCode.fences text).any fun b => (b.isText || b.isShown) && b.body.any fun l =>
        l.startsWith "lean_exe " || l == "[[lean_exe]]" || l.startsWith "def main " then
      out := out.push ("/".intercalate (f.components.drop 1))
  return out.qsort (· < ·)

/-- Checks the programs of the pages (`pagePrograms`), each in a project of `lake new` with a
`lakefile.lean` and with a `lakefile.toml`, and that no other page shows a program. -/
def checkPrograms (check : Bool → String → IO Unit) : IO Unit := do
  let found ← pagesWithPrograms
  let known := (pagePrograms.map fun p => "/".intercalate p.page.components).toArray.qsort (· < ·)
  check (found == known)
    s!"each page that shows a program is in the list of the programs that are run \
      ({(found.filter (!known.contains ·)) ++ known.filter (!found.contains ·)})"
  for p in pagePrograms do
    for toml in [false, true] do
      checkProgramProject check p toml (clash := p.page == "GettingStarted.lean")

/-- Runs the checks; exit status 0 when all hold. With `--examples`, runs the check of the code of
the guide only, on the chapters named after it or on all. With `--programs`, runs the programs of
the pages only, and with `--range`, the check of the names of the range only. -/
unsafe def main (args : List String) : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check (ok : Bool) (what : String) : IO Unit := do
    unless ok do failures.modify (· + 1)
    IO.println s!"{if ok then "ok" else "FAIL"}: {what}"
  let finish : IO UInt32 := do
    let n ← failures.get
    IO.println (if n == 0 then "all checks passed" else s!"{n} checks failed")
    return if n == 0 then 0 else 1
  if let "--examples" :: chapters := args then
    checkExamples check chapters
    return ← finish
  if args == ["--programs"] then
    checkPrograms check
    return ← finish
  if args == ["--range"] then
    checkRange ".." check
    return ← finish
  unless args.isEmpty do
    IO.eprintln "usage: pilean-manual-test [--programs | --range | --examples [CHAPTER ...]]"
    return 2
  -- 1. the page files
  let bad ← Pages.stale
  for l in bad do IO.println s!"  {l}"
  check bad.isEmpty "the API reference's page files are current"
  -- 2. coverage
  let env ← coverageEnv
  let (mods, total, documented, allowed, gaps) ← coverage env
  IO.println s!"coverage: {mods} modules, {total} public declarations, {documented} documented, \
    {allowed} allowed, {gaps.size} uncovered"
  for g in gaps do IO.println s!"  uncovered: {g}"
  check (gaps.isEmpty && total == documented + allowed && total > 0)
    "every public declaration of the core is documented or allowed"
  check (apiAllowed? env `PILean.Rgba.hex).isNone
    "the allow-list does not accept a definition that is not on it"
  let fileMods ← Pages.coreModules ".."
  check (mods == fileMods.size) s!"the environment has the core's {fileMods.size} modules"
  -- 3. a generated site
  let out : System.FilePath := ".lake" / s!"pilean-manual-test-{← IO.monoNanosNow}"
  let child ← IO.Process.spawn
    { cmd := "./.lake/build/bin/pilean-manual", args := #["--output", out.toString] }
  let code ← child.wait
  check (code == 0) "the manual is generated"
  let site := out / "html-multi"
  for m in fileMods do
    let dir := site / "API-Reference" / ("___".intercalate m)
    check (← (dir / "index.html").pathExists) s!"{Pages.dotted m} has its page"
  let figs := site / "-verso-data" / "pilean-figures"
  check (← (figs / "manifest.json").pathExists) "the figures folder has its manifest"
  let verdicts ← PILean.Trust.verifyDir figs
  let listed : Array String := match verdicts with
    | .ok vs => (vs.filter (·.2 == .ok)).map (·.1)
    | .error _ => #[]
  match verdicts with
  | .ok vs => for (p, v) in vs do if v != .ok then IO.println s!"  {v.text}: {p}"
  | .error e => IO.println s!"  {e}"
  check ((verdicts.toOption.map (·.all (·.2 == .ok))).getD false && listed.size > 0)
    s!"the {listed.size} files of the figures folder agree with its manifest"
  -- the audit: the build's `.olean` files, classified again and sent to the kernel again, against
  -- the manifest and its files. It runs with this repository's own PILean, the manual's own copy,
  -- so it runs as the manual's self-check and says that it establishes nothing for a reader.
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let auditArgs := #["exe", "pilean-audit", "--self-check", "--project", ".", "--lib",
    "../verso/manual/.lake/build/lib/lean", "--lib", "../.lake/build/lib/lean", "--module",
    "PILeanManual", "--manifest", (figs / "manifest.json").toString]
  -- git may use local files only: the run fetches nothing
  let audit ← IO.Process.output
    { cmd := lake, args := auditArgs, env := #[("GIT_ALLOW_PROTOCOL", some "file")] }
  -- the two figures of the chapters' examples that no page shows are registered and not in the
  -- manifest: the audit lists them, and only them, as not listed
  let notListed := (audit.stdout.splitOn "\n").filter (·.startsWith "not listed: ")
  let agrees := audit.exitCode == 1 && notListed ==
      ["not listed: \"PILeanManual.PdfGuide.powers\" is a figure of the build that the manifest \
        does not list",
        "not listed: \"PILeanManual.Builds.tiny\" is a figure of the build that the manifest \
        does not list"] &&
    (audit.stdout.splitOn " not-established=0 differences=0 not-registered=0 not-listed=2 \
      refused-links=0 not-classified=0 refusals=0 subset=yes self-check=yes exit=1").length > 1
  unless agrees do IO.println s!"  {audit.stdout.trimAscii} {audit.stderr.trimAscii}"
  check (agrees && (audit.stdout.splitOn "self-check: this run uses the project's \
      own copy of PILean").length > 1)
    "pilean-audit (self-check) classifies every figure again and agrees with the manifest and its \
      files; it lists the two figures of examples that no page shows as not listed"
  let files ← filesBelow figs
  let svgs := files.filter (·.toString.endsWith ".svg")
  let mut inert : Bool := svgs.size > 0
  for f in svgs do
    unless PILean.Svg.isInert (← IO.FS.readFile f) do
      inert := false
      IO.println s!"  not inert: {f}"
  check inert s!"all {svgs.size} SVG figures are inert"
  let pages := (← filesBelow site).filter (·.toString.endsWith ".html")
  let here ← IO.currentDir
  let repo ← IO.FS.realPath ".."
  let forbidden := #["/Users/", "/home/", "/root/", "/private/var/folders/", "/var/folders/",
    "/private/tmp/", "C:\\Users\\", "C:/Users/", "\\\\wsl", here.toString,
    (← IO.FS.realPath here).toString, repo.toString, ((← IO.getEnv "HOME").getD "")]
  check (machinePaths "<p>built in /var/folders/x/T/a</p>" forbidden == #["/var/folders/"] &&
      (machinePaths s!"<code>{repo}/PILean.lean</code>" forbidden).contains repo.toString &&
      emptyLinks "<p>see (<a href=\"x/#y\"></a>)</p>" == #["<a href=\"x/#y\">"] &&
      (emptyLinks "<a href=\"x\"><code>y</code></a><a href=\"z\" title=\"z\"></a>").isEmpty &&
      emptyLinks "<a href=\"i\"><img src=\"f.svg\" alt=\"\"></a>" == #["<a href=\"i\">"] &&
      (emptyLinks "<a href=\"i\"><img src=\"f.svg\" alt=\"a plot\"></a>").isEmpty)
    "the scanners report a planted machine path and a planted empty link"
  check (ordinaryIndex "H manual/Main.lean\nH PILean.lean\n" &&
      !ordinaryIndex "H manual/Main.lean\nh PILean.lean\n" &&
      !ordinaryIndex "S PILean.lean\n" && !ordinaryIndex "")
    "the revision requires a Git index without hidden changes"
  let revision ← PILeanManual.cleanRevision?
  if let some rev := revision then
    let path ← IO.FS.realPath site
    let verified ← IO.Process.output {
      cmd := "python3", cwd := some repo,
      args := #["-IB", "tools/site/manual_revision.py", path.toString, path.toString, rev] }
    unless verified.exitCode == 0 do IO.println verified.stderr
    check (verified.exitCode == 0)
      "the generated pages link to the tracked declarations at the checkout revision"
  let mut identified := true
  let mut clean := true
  let mut linked := true
  let mut referred : Std.HashSet String := {}
  let mut coveragePrinted := false
  let mut highlighted := true
  let mut colored := true
  let coverageText := s!"the {mods} modules of the core had {total} public declarations: \
    {documented} with docstrings, {allowed} on the allow-list, none uncovered."
  for p in pages do
    let t ← IO.FS.readFile p
    let marker := match revision with
      | some rev => "<footer id=\"pilean-source-revision\">PILean source revision " ++
          s!"<code>{rev}</code></footer>"
      | none => "<footer id=\"pilean-local-preview\">"
    unless (t.splitOn marker).length == 2 do
      IO.println s!"  absent or repeated source identity in {p}"
      identified := false
    for m in machinePaths t forbidden do
      clean := false
      IO.println s!"  names the machine path {m}: {p}"
    for l in emptyLinks t do
      linked := false
      IO.println s!"  a link without text in {p}: {l}"
    for r in figureRefs t do referred := referred.insert r
    if has t coverageText then coveragePrinted := true
    unless has t codeColorStyle do
      colored := false
      IO.println s!"  a page without the colors of code: {p}"
    -- the sentence a figure's page shows for a declaration without highlighted source
    if has t "Shown by its signature: the highlighted source of its module" then
      highlighted := false
      IO.println s!"  a declaration is shown by its signature only: {p}"
  check identified s!"all {pages.size} pages identify the revision or the local preview"
  check clean s!"none of the {pages.size} pages names a path of this machine"
  check linked s!"every link of the {pages.size} pages shows text"
  let (linksChecked, dead) ← PILeanVerso.siteLinkProblems site (all := true)
  for d in dead do IO.println s!"  {d}"
  check (dead.isEmpty && linksChecked > 0)
    s!"each of the {linksChecked} links into the site reaches its file and element"
  let unknown := referred.toArray.filter fun r => r != "manifest.json" && !listed.contains r
  let unused := listed.filter (!referred.contains ·)
  for r in unknown do IO.println s!"  a page refers to a figure the manifest does not list: {r}"
  for r in unused do IO.println s!"  no page refers to the figure {r}"
  check (unknown.isEmpty && unused.isEmpty && referred.size > 0)
    s!"the pages refer to exactly the {listed.size} figure files of the manifest"
  check coveragePrinted "the coverage page prints the counts of the coverage check"
  check highlighted "every figure's page shows its declarations as highlighted source"
  check colored "each page has the colors of code"
  let started := shownText (← IO.FS.readFile (site / "Getting-Started" / "index.html"))
  let program := fromFirstImport (← IO.FS.readFile ("FirstProgram" / "FirstPictures.lean"))
  check (has started program && !has started (program.replace "import PILean" "import  PILean"))
    "Getting Started shows the program as its file is now"
  IO.FS.removeDirAll out
  -- 4. the whole program of Getting Started
  let run : System.FilePath := ".lake" / s!"pilean-manual-program-{← IO.monoNanosNow}"
  IO.FS.createDirAll run
  let lean := (← findSysroot) / "bin" / "lean"
  let mainFile ← IO.FS.realPath ("FirstProgram" / "FirstPictures.lean")
  -- PILean's build, and LeAnTeX's build
  let texBuild := repo / ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib"
  let sep := toString System.SearchPath.separator
  let libPath := (texBuild / "lean").toString ++ sep ++
    (repo / ".lake" / "build" / "lib" / "lean").toString
  let prog ← IO.Process.output
    { cmd := lean.toString, cwd := run, args := texLibraries repo ++ #["--run", mainFile.toString],
      env := #[("LEAN_PATH", some libPath)] }
  unless prog.exitCode == 0 do IO.println s!"  {prog.stderr.trimAscii}"
  check (prog.exitCode == 0 && (← wrote run programFiles))
    "the whole program of Getting Started runs and writes its five files"
  -- the example of the page about a theorem on a figure, and the same without the equation
  let page ← IO.FS.readFile ("PILeanManual" / "Trust.lean")
  let example' := ((ChapterCode.fences page).filter (·.info == "leanText")).map fun f =>
    "\n".intercalate f.body.toList ++ "\n"
  let attach (text : String) : IO Bool := do
    IO.FS.writeFile (run / "Attach.lean") text
    let r ← IO.Process.output
      { cmd := lean.toString, cwd := run, args := texLibraries repo ++ #["Attach.lean"],
        env := #[("LEAN_PATH", some libPath)] }
    return r.exitCode == 0
  let text := example'[0]?.getD ""
  check (example'.size == 1 && (← attach text) &&
      !(← attach (text ++ "\ntheorem trivial' : True := trivial\nfigure_links squares trivial'\n")))
    "the example that attaches a theorem to a figure compiles, and a statement without it is refused"
  IO.FS.removeDirAll run
  checkPrograms check
  -- 5. the tables of the range
  let master := mirrored (markdownTables (← IO.FS.readFile (repo / "docs" / "TIKZ-RANGE.md")))
  let pageText ← IO.FS.readFile ("PILeanManual" / "Range.lean")
  let shown := mirrored (versoTables pageText)
  for i in [0:max master.size shown.size] do
    let a := master.getD i #[]
    let b := shown.getD i #[]
    if a != b then
      let j := (List.range (max a.size b.size)).find? (fun j => a[j]? != b[j]?) |>.getD 0
      IO.println s!"  table {i + 1}, row {j + 1}:\n    {a.getD j #[]}\n    {b.getD j #[]}"
      break
  check (master == shown && master.size > 30)
    s!"the {shown.size} tables of the range page are the tables of docs/TIKZ-RANGE.md"
  check (mirrored (versoTables (pageText.replace "  * exact" "  * exactly")) != master)
    "a changed cell of the range page is reported"
  checkRange repo check
  -- 6. the code of the guide
  checkExamples check
  -- 7. the code that a page does not elaborate
  codeChecks check
  finish
