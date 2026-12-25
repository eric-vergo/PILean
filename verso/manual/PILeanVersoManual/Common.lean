/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import PILean.Trust.Attr
import PILeanVersoManual.Render
import PILeanVersoManual.Style
import PILeanVersoManual.Inline
import PILeanVersoManual.Player

/-!
# The parts every figure block shares

A figure block of a Verso document, whichever genre's numbering it follows, records the same
data when its directive is elaborated, makes the same checks, keeps its number and files in the
same registry of the traversal state and is written with the same HTML. This module holds those
parts; `PILeanVersoManual.Block` (Verso's Manual genre) and `PILeanVerso.Block` (Verso Blueprint)
add the numbering and the way a declaration's name is shown.

## Main definitions

* `FigureData`, `FigureConfig`: what a figure block records, and its directive's arguments
* `checkTheorem`: the check of the theorem named by `links :=` (PILean's own rule)
* `expandFigure`: the expansion of the directives `figure` and `figure_explorer`
* `Placed`, `Registry`, `traverseFigureWith`: numbers, anchors and files during traversal
* `DeclStyle`, `Links`: how a document shows declarations and where their links lead
* `figureHtmlWith`, `figureListHtmlWith`, `figrefHtml`: the HTML of a figure, of the figures page
  and of a reference to a figure
* `pageSlug`, `traversePageWith`, `pageLink?`: the addresses of the figures' pages
  (the pages themselves are `PILeanVersoManual.Page`, the wrapper `PILeanVersoManual.Wrapper`)
-/

namespace PILeanVerso

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre.Manual
open Lean.Doc.Parser
open Verso.Output (Html)
open PILean PILean.Trust

/-! ### What the directive records -/

/-- A declaration a figure links to: its name and where it is declared. -/
structure DeclRef where
  /-- The declaration's name. -/
  name : String
  /-- The name of its module. -/
  module : String := ""
  /-- The file of its module, relative to the package's source folder. -/
  file : String
  /-- The line where it starts. -/
  line : Nat
deriving ToJson, FromJson, Inhabited, Repr

/-- The data of one figure block, recorded when the directive is elaborated. -/
structure FigureData where
  /-- The figure's declaration. -/
  decl : String
  /-- Its module. -/
  module : String
  /-- Its file, relative to the package's source folder. -/
  file : String
  /-- Its line. -/
  line : Nat
  /-- The label `figref` uses, if any. -/
  label : Option String := none
  /-- The text alternative. -/
  alt : String
  /-- The tooltip. -/
  title : String
  /-- The format of the file shown: `svg`, `png`, `apng` or `gif`. -/
  format : String := "svg"
  /-- The picture's CSS width, if given. -/
  width : Option String := none
  /-- A picture of the site the figure is drawn over (`backdropUrl` gives its address in each
  theme), if any. -/
  backdrop : Option String := none
  /-- The caption for the figures page: runs of text, and of TeX for the runs marked `true`. -/
  caption : Array (Bool × String) := #[]
  /-- The caption from the doc string, when the directive has no body. -/
  docCaption : Option String := none
  /-- The theorem about the figure, if named. -/
  proves : Option DeclRef := none
  /-- The numbering: `global` (one counter for the document) or `sub` (a counter below the
  enclosing part's number). -/
  numbering : String := "sub"
  /-- With `sub`: `full` (the whole section path) or `first` (the chapter) as prefix. -/
  subPrefix : String := "full"
  /-- True if the picture is put inline as an `svg` element (`inline := true`). -/
  inline : Bool := false
  /-- True if the figure is an explorer (`figure_explorer`): its frames inline, with controls. -/
  explorer : Bool := false
  /-- The definitions of TeX macros that the document gives its formulas. -/
  texPrelude : String := ""
  /-- True if the document typesets formulas when the site is built, where it can. -/
  staticMath : Bool := false
deriving ToJson, FromJson, Inhabited, Repr

/-- The parsed arguments of a figure directive. -/
structure FigureConfig where
  /-- The figure's declaration. -/
  decl : Ident
  /-- `label := "..."`. -/
  label : Option String
  /-- `alt := "..."`. -/
  alt : Option String
  /-- `title := "..."`. -/
  title : Option String
  /-- `format := "..."`. -/
  format : Option (ArgParse.WithSyntax String)
  /-- `width := "..."`. -/
  width : Option (ArgParse.WithSyntax String)
  /-- `links := name`: the theorem linked to the figure that its caption names. -/
  links : Option Ident
  /-- `proves := name`, the same option as `links := name`. -/
  proves : Option Ident
  /-- `backdrop := "..."`. -/
  backdrop : Option (ArgParse.WithSyntax String)
  /-- `inline := true`. -/
  inline : Option Bool

section
variable {m : Type → Type} [Monad m] [MonadError m] [MonadLiftT CoreM m]

/-- The argument parser of a figure directive. -/
def FigureConfig.parse : ArgParse m FigureConfig :=
  FigureConfig.mk <$> .positional `decl .ident <*> .named `label .string true <*>
    .named `alt .string true <*> .named `title .string true <*>
    .named `format (.withSyntax .string) true <*> .named `width (.withSyntax .string) true <*>
    .named `links .ident true <*> .named `proves .ident true <*>
    .named `backdrop (.withSyntax .string) true <*>
    .named `inline .bool true

instance : FromArgs FigureConfig m := ⟨FigureConfig.parse⟩

end

/-! ### Checks made when the directive is elaborated -/

/-- True if `s` is a CSS length a figure accepts for `width`: a number of at most six digits with
an optional fraction, then `%`, `px`, `rem`, `em`, `ch` or `vw`. -/
def isCssLength (s : String) : Bool :=
  let units := ["%", "px", "rem", "em", "ch", "vw"]
  units.any fun u =>
    s.endsWith u &&
      let n := (s.dropEnd u.length).toString
      let parts := n.splitOn "."
      !n.isEmpty && n.length ≤ 9 && parts.length ≤ 2 &&
        parts.all (fun p => p.all Char.isDigit) && !(parts.headD "").isEmpty

/-- True if `s` is a backdrop a figure accepts: a relative path of the site of at most 200
characters, in components of letters, digits, `-`, `_` and `.` (none of them `.` or `..`),
separated by `/`, in which `{theme}` may stand for `light` or `dark`. -/
def validBackdrop (s : String) : Bool :=
  let plain := (s.replace "{theme}" "x")
  let comps := plain.splitOn "/"
  !s.isEmpty && s.length ≤ 200 && !s.startsWith "/" &&
    comps.all fun c => !c.isEmpty && c != "." && c != ".." &&
      c.all fun ch => ch.isAlphanum || ch == '-' || ch == '_' || ch == '.'

/-- The address of a backdrop in a theme (`light` or `dark`): `{theme}` replaced by it. -/
def backdropUrl (b theme : String) : String := b.replace "{theme}" theme

/-- True if a backdrop has a picture for each theme (it contains `{theme}`). -/
def backdropThemed (b : String) : Bool := (b.splitOn "{theme}").length > 1

/-- White space runs as one space, ends trimmed. -/
def collapseSpace (s : String) : String :=
  " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty))

/-- The first paragraph of a doc string as one line, at most 400 characters. -/
def docSummary (doc : String) : String :=
  let para := (doc.splitOn "\n\n").headD ""
  let s := collapseSpace para
  if s.length ≤ 400 then s else (s.take 399).toString ++ "…"

/-- A doc string's summary as a text alternative: its code marks (backticks) taken out, so that
an accessible name read aloud carries no markup characters. -/
def plainText (s : String) : String := collapseSpace (s.replace "`" "")

/-- A text with its code marks: each part between two backticks is a `code` element, and the rest is
text. A text in which a backtick has no partner, or that marks an empty code, stays as it is. -/
def codeMarksHtml (s : String) : Html :=
  let parts := (s.splitOn "`").toArray
  let marks := parts.mapIdx fun i t => (i % 2 == 1, t)
  if parts.size % 2 == 0 || marks.any (fun (code, t) => code && t.isEmpty) then .text s
  else .seq <| (marks.filter (!·.2.isEmpty)).map fun (code, t) =>
    if code then .element "code" #[] (.text t) else .text t

/-- Where a declaration is: its module, the module's file and the line its range starts at (0 if
unknown). -/
def declRef (n : Name) : CoreM DeclRef := do
  let env ← getEnv
  let mod := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => env.mainModule
  let line := match ← findDeclarationRanges? n with
    | some r => r.range.pos.line
    | none => 0
  return { name := n.toString, module := mod.toString, file := moduleFile mod, line }

/-- The module a declaration is in (`none` for the current module). -/
def moduleOf? (env : Environment) (n : Name) : Option ModuleIdx := env.getModuleIdxFor? n

/-- Checks the theorem `thm` named by `links :=` for the figure `fig`, by PILean's own rule
(`PILean.Trust.figureTheoremProblem?`, the check of `figure_links`): it is a theorem, depends on
no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and its statement
names `fig` itself (a statement about a definition `fig` is built from is refused). A theorem
about a function the figure calls from elsewhere is linked through a theorem that says what the
figure holds and applies it to those values. -/
def checkTheorem (fig : Name) (thm : Ident) : CoreM Name := do
  let thmName ← realizeGlobalConstNoOverloadWithInfo thm
  if let some msg ← figureTheoremProblem? fig thmName then throwErrorAt thm msg
  return thmName

/-- The record of a declaration with `@[figure]`, or an error naming the declaration. -/
def figureRecord (decl : Ident) : CoreM (Name × FigureRecord) := do
  let n ← realizeGlobalConstNoOverloadWithInfo decl
  let some r := (registeredFigures (← getEnv)).find? (·.decl == n)
    | throwErrorAt decl "{n} does not have the attribute @[figure]; mark the declaration of the \
        picture with it (import PILean.Trust.Attr)"
  return (n, r)

/-- The runs of an inline of the body for the figures page: text, and TeX (marked `true`) for
inline and display math. -/
partial def inlineRuns (env : Environment) (stx : Lean.Doc.VersoInline) : Array (Bool × String) :=
  match Lean.Doc.InlineView.of stx with
  | some (.math v) => #[(true, v.getVersoCode)]
  | some (.code v) => #[(false, v.getVersoCode)]
  | some (.role v) =>
    if v.brackets.isSome then v.content.flatMap (inlineRuns env)
    else #[(false, Verso.Doc.Elab.inlineToString env stx)]
  | some (.link v) => v.content.flatMap (inlineRuns env)
  | _ => #[(false, Verso.Doc.Elab.inlineToString env stx)]

/-- The runs of the paragraphs of the body, white space collapsed in the text runs, adjacent text
runs joined. -/
def captionRuns (env : Environment) (blocks : Array Lean.Doc.VersoBlock) : Array (Bool × String) :=
  let runs := blocks.flatMap fun b => match Lean.Doc.BlockView.of b with
    | some (.para v) => (v.content.flatMap (inlineRuns env)).push (false, " ")
    | _ => #[]
  let joined := runs.foldl (init := #[]) fun (acc : Array (Bool × String)) (m, t) =>
    match acc.back? with
    | some (false, prev) => if m then acc.push (m, t) else acc.pop.push (false, prev ++ t)
    | _ => acc.push (m, t)
  joined.filterMap fun (m, t) =>
    if m then some (m, t)
    else
      let c := collapseSpace t
      let c := (if t.startsWith " " || t.startsWith "\n" then " " else "") ++ c ++
        (if !c.isEmpty && (t.endsWith " " || t.endsWith "\n") then " " else "")
      if c.trimAscii.isEmpty then none else some (false, c)

/-- The caption of a figure on the pages that the adapter writes: the runs of `caption`, those of
TeX in the class `math`, or the doc string's summary with its code marks. -/
def FigureData.captionHtml (d : FigureData) (math : String) : Html :=
  match d.docCaption with
  | some c => codeMarksHtml c
  | none => .seq <| d.caption.map fun (isMath, t) =>
    if isMath then .element "code" #[("class", math)] (.text t) else .text t

/-- The checks of the options `format`, `width`, `label` and `backdrop`, with their values:
the format (`svg` by default), the width and the backdrop, if given. -/
def checkOptions (cfg : FigureConfig) : CoreM (String × Option String × Option String) := do
  let format ← match cfg.format with
    | none => pure "svg"
    | some f =>
      if ["svg", "png", "apng", "gif"].contains f.val then pure f.val
      else throwErrorAt f.syntax "format := \"{f.val}\": expected svg, png, apng or gif"
  let width ← match cfg.width with
    | none => pure none
    | some w =>
      if isCssLength w.val then pure (some w.val)
      else throwErrorAt w.syntax "width := \"{w.val}\": expected a length such as 60%, 24rem \
        or 480px"
  if let some l := cfg.label then
    if l.isEmpty || l.length > 200 then
      throwError "label := \"{l}\": expected 1 to 200 characters"
  let backdrop ← match cfg.backdrop with
    | none => pure none
    | some b =>
      if validBackdrop b.val then pure (some b.val)
      else throwErrorAt b.syntax "backdrop := \"{b.val}\": expected a relative path of the \
        site such as \"shots/editor-\{theme}.png\""
  return (format, width, backdrop)

/-- Why `decl` cannot be shown by `figure_explorer`, if it cannot: its type must be
`PILean.Explorer`. -/
def explorerProblem? (decl : Name) : CoreM (Option MessageData) := do
  let ty := (← getConstInfo decl).type
  if ty.isConstOf `PILean.Explorer then return none
  return some m!"{decl} has the type {ty}, not PILean.Explorer: figure_explorer shows an \
    explorer (made with Plane.slider, Plane.stepper or Explorer.grid); use figure for a picture"

/-- How the directives of one genre differ: the blocks a figure and an explorer become, whether
`alt` must be given, and the numbering of the figures (`numbering` and `subPrefix` of
`FigureData`). -/
structure FigureGenre where
  /-- The constant of the genre's figure block, applied to the block's data as JSON text. -/
  block : Name
  /-- The constant of the genre's explorer block (`figure_explorer`), applied likewise: the
  figure block with the explorers' script and stylesheet, so that only a site that shows an
  explorer carries them. -/
  explorerBlock : Name
  /-- True if the directive must give `alt` and the figure a caption or a doc string; otherwise the
  doc string is the default text alternative, with a warning when there is none. -/
  requireAlt : Bool
  /-- The numbering and the numbering's prefix of the figures. -/
  numbering : CoreM (String × String) := pure ("global", "full")
  /-- The document's definitions of TeX macros, and whether it typesets formulas when the site is
  built (`texPrelude` and `staticMath` of `FigureData`). -/
  math : CoreM (String × Bool) := pure ("", false)

/-- The message of a figure without a text alternative. -/
def altMissing (decl : Name) : MessageData :=
  m!"give the figure {decl} a text alternative, (alt := \"...\"): what a reader who cannot see \
    the picture needs to know from it"

/-- The expansion of a figure directive (`explorer`: of `figure_explorer`) in the genre `g`. -/
def expandFigure (g : FigureGenre) (explorer : Bool) : DirectiveExpanderOf FigureConfig
  | cfg, contents => do
    let (decl, r) ← figureRecord cfg.decl
    let env ← getEnv
    if explorer then
      if let some why ← explorerProblem? decl then throwErrorAt cfg.decl why
    let summary := (← findDocString? env decl).map docSummary
    let alt ← match cfg.alt, summary with
      | some a, _ => pure a
      | none, some s =>
        if g.requireAlt then throwErrorAt cfg.decl (altMissing decl) else pure (plainText s)
      | none, none =>
        if g.requireAlt then throwErrorAt cfg.decl (altMissing decl)
        logWarningAt cfg.decl m!"{decl} has no doc string; give the figure a text \
          alternative with (alt := \"...\")"
        pure s!"Figure generated by {decl}"
    if alt.trimAscii.isEmpty || alt.length > 2000 then
      throwErrorAt cfg.decl "alt := \"{alt}\": expected 1 to 2000 characters"
    let (format, width, backdrop) ← checkOptions cfg
    if g.requireAlt && contents.isEmpty && summary.isNone then
      throwErrorAt cfg.decl "{decl} has no doc string: give the figure a caption (the body of the \
        directive) or the declaration a doc string"
    let proves ← match cfg.links, cfg.proves with
      | none, none => pure none
      | some t, none | none, some t => some <$> (declRef (← checkTheorem decl t))
      | some _, some t => throwErrorAt t "give the theorem once, with links := (links := is the \
          same option)"
    let title := cfg.title.getD s!"Generated by {decl} ({r.file}:{r.line})"
    let (numbering, subPrefix) ← g.numbering
    let (texPrelude, staticMath) ← g.math
    let data : FigureData := {
      decl := decl.toString, module := r.module.toString, file := r.file, line := r.line,
      label := cfg.label, alt, title, format, width, backdrop,
      caption := if contents.isEmpty then #[(false, summary.getD "")]
        else captionRuns env contents,
      docCaption := if contents.isEmpty then summary else none,
      proves, numbering, subPrefix, inline := cfg.inline.getD false, explorer,
      texPrelude, staticMath }
    let body ← contents.mapM elabBlock
    let block := if explorer then g.explorerBlock else g.block
    ``(Verso.Doc.Block.other ($(mkCIdent block) $(quote (toJson data).compress)) #[$body,*])

/-! ### Traversal: numbers, anchors, files -/

/-- The name of the domain the figures are saved in (`figref` resolves labels there). -/
def figureDomain : Name := `PILeanVerso.figure

/-- One file of a figure as the pages show it. -/
structure FileInfo where
  /-- The path below the figures folder. -/
  path : String
  /-- The format's name. -/
  format : String
  /-- The output's name suffix: `""`, `"-dark"`, `"-poster"`. -/
  name : String
  /-- The size in bytes. -/
  bytes : Nat
  /-- The SHA-256 of the file. -/
  sha256 : String
  /-- The fingerprint recorded in it. -/
  fingerprint : String
  /-- The width and height it asks for, if known. -/
  size : Option (Nat × Nat) := none
deriving ToJson, FromJson, Inhabited, Repr

/-- What the traversal records about one figure block. -/
structure Placed where
  /-- The block's internal id, as JSON text. -/
  key : String
  /-- Its position in document order, from 1. -/
  order : Nat
  /-- Its number, such as `2.1` or `7`. -/
  number : String
  /-- The block's data. -/
  data : FigureData
  /-- The figure's files. -/
  files : Array FileInfo
  /-- The repository link of the figure's source, if the site has a repository and a commit. -/
  sourceHref : Option String := none
  /-- The repository link of the theorem, likewise. -/
  theoremHref : Option String := none
deriving ToJson, FromJson, Inhabited, Repr

/-- What the traversal records about one figure's page. -/
structure PagePlaced where
  /-- The figure's declaration. -/
  decl : String
  /-- The page block's internal id, as JSON text. -/
  key : String
  /-- The path of the page's file, as Verso's traversal gives it. -/
  path : Array String
deriving ToJson, FromJson, Inhabited, Repr

/-- The figures placed so far and the counters, kept in the traversal state. -/
structure Registry where
  /-- The placed figures, in document order. -/
  placed : Array Placed := #[]
  /-- The figures' pages. -/
  pages : Array PagePlaced := #[]
  /-- The last number given under each prefix. -/
  counters : Array (String × Nat) := #[]
deriving ToJson, FromJson, Inhabited

/-- The key of the registry in the traversal state. -/
def registryKey : Name := `PILeanVerso.figures

/-- The registry in a traversal state (empty if there is none or it cannot be read). -/
def Registry.get (st : TraverseState) : Registry :=
  match st.get? registryKey with
  | some (.ok r) => r
  | _ => {}

/-- The figure placed with the key `key`. -/
def Registry.find? (r : Registry) (key : String) : Option Placed :=
  r.placed.find? (·.key == key)

/-- A project can choose a repository folder per source file. The default keeps the
single source prefix supplied by the caller. -/
initialize sourceOptionsRef : IO.Ref (SiteOptions → String → SiteOptions) ←
  IO.mkRef fun options _ => options

/-- A link to `file` at `line` in the site's repository at its commit, when it has both. -/
def repoHref (o : SiteOptions) (file : String) (line : Nat) : Option String := do
  let repo ← o.repo
  let commit ← o.commit
  let fragment := if line > 0 then s!"#L{line}" else ""
  safeLink? s!"{repo}/blob/{commit}/{o.sourcePrefix}{file}{fragment}"

/-- The size at which a page shows a file of a figure: that of the file, but for a PNG file next to
an SVG file with the same name the size of the SVG, since the PNG has several pixels to a pixel of
the page. -/
def shownSize? (files : Array SiteFile) (sf : SiteFile) : Option (Nat × Nat) :=
  match files.find? fun g => sf.format == .png && g.format == .svg && g.name == sf.name with
  | some svg => imageSize? .svg svg.built.bytes
  | none => imageSize? sf.format sf.built.bytes

/-- The files of a figure as the pages show them. -/
def fileInfos (f : SiteFigure) : Array FileInfo :=
  f.files.map fun sf => {
    path := sf.built.entry.path, format := sf.format.name, name := sf.name,
    bytes := sf.built.entry.bytes, sha256 := sf.built.entry.sha256,
    fingerprint := sf.built.entry.fingerprint, size := shownSize? f.files sf }

/-- The data files of a figure for Verso's data directory, and the manifest. -/
def dataFiles (r : SiteRender) (f : SiteFigure) : Array DataFile :=
  let one (sf : SiteFile) : DataFile :=
    ⟨figureFolder ++ "/" ++ sf.built.entry.path, sf.built.bytes⟩
  (f.files.map one).push ⟨figureFolder ++ "/" ++ manifestName, r.manifest.toUTF8⟩

/-- The formulas in the captions of a figure's animation, empty without one: what a document that
typesets formulas must have the files for. -/
def captionFormulas (files : Array SiteFile) : Array String :=
  match motionOf? files with
  | some (main, narrow) => (Film.ofMotion main narrow).formulas
  | none => ((sceneOf? files).map fun w => (Film.ofWeb w).formulas).getD #[]

open Verso.Genre.Manual in
/-- The script of the page player (`playerJs`) as a file of the site, `pilean-player.js`, loaded
deferred. -/
def playerJsFile : JsFile :=
  { filename := "pilean-player.js", defer := true, contents := ⟨playerJs⟩, sourceMap? := none }

open Verso.Genre.Manual in
/-- The stylesheet of the page player (`playerCss`), `pilean-player.css`. -/
def playerCssFile : CssFile := { filename := "pilean-player.css", contents := ⟨playerCss⟩ }

/-- The number of the next figure under `pfx`, and the registry with it counted. -/
def Registry.next (r : Registry) (pfx : String) : Nat × Registry :=
  match r.counters.findIdx? (·.1 == pfx) with
  | some i =>
    let n := r.counters[i]!.2 + 1
    (n, { r with counters := r.counters.set! i (pfx, n) })
  | none => (1, { r with counters := r.counters.push (pfx, 1) })

/-- The traversal of a figure block: its files go into the data directory (with a motion or a scene,
the page player's script and stylesheet become files of the site too), it gets its number and anchor
(once; later passes keep them), and it is saved in the domain under its label. `prefix?` gives the
part number its number goes below (`none`: the document's own counter); `wrapper` names the
generator wrapper in the messages. -/
def traverseFigureWith (prefix? : TraverseContext → FigureData → Option String)
    (wrapper : String) (id : InternalId) (json : Lean.Json) :
    ReaderT TraverseContext (StateT TraverseState (BuildLogT IO)) Unit := do
  let .ok (d : FigureData) := fromJson? json
    | Verso.reportError "Malformed data of a figure block"
  let some site ← (siteRef.get : IO _)
    | Verso.reportError s!"The figure {d.decl} was not rendered: the site's generator must run \
        the document through {wrapper}"
  let some fig := site.figures[d.decl]?
    | Verso.reportError s!"The figure {d.decl} was not rendered by {wrapper}"
  modify fun st => st.modifyHtmlAssets fun a =>
    { a with extraDataFiles := a.extraDataFiles.insertMany (dataFiles site fig) }
  -- only a site that shows a film carries the player
  if (motionOf? fig.files).isSome || (sceneOf? fig.files).isSome then
    modify fun st => st.modifyHtmlAssets fun a =>
      { a with extraJsFiles := a.extraJsFiles.insert playerJsFile,
               extraCssFiles := a.extraCssFiles.insert playerCssFile }
  let ctxt ← read
  let key := (toJson id).compress
  let reg := Registry.get (← get)
  if (reg.find? key).isNone then
    let pfx := prefix? ctxt d
    let (n, reg) := reg.next (pfx.getD "")
    let number := match pfx with
      | some p => s!"{p}.{n}"
      | none => toString n
    let sourceOptions ← (sourceOptionsRef.get : IO _)
    let placed : Placed := {
      key, order := reg.placed.size + 1, number, data := d, files := fileInfos fig,
      sourceHref := repoHref (sourceOptions site.options d.file) d.file d.line,
      theoremHref := d.proves.bind fun t =>
        repoHref (sourceOptions site.options t.file) t.file t.line }
    let reg := { reg with placed := reg.placed.push placed }
    modify fun st => st.set registryKey reg
  let _ ← Verso.Genre.Manual.externalTag id ctxt.path (d.label.getD s!"figure-{d.decl}")
  if let some l := d.label then
    modify fun st => st.saveDomainObject figureDomain l id

/-- The address of a figure's page in the site, from its declaration's name: the name with
every character outside `[A-Za-z0-9._-]` replaced by `_` (and a leading `.` too), cut to 100
characters, and, when that changed the name, `-` and the first 12 digits of the name's SHA-256
after it, so that two names never share a page. -/
def pageSlug (decl : String) : String :=
  let clean := String.ofList (decl.toList.map fun c =>
    if c.toNat < 128 && (c.isAlphanum || c == '.' || c == '_' || c == '-') then c else '_')
  let cut := (clean.take 100).toString
  let cut := if cut.startsWith "." then "_" ++ (cut.drop 1).toString else cut
  if cut == decl then cut else s!"{cut}-{(Sha256.hex (Sha256.hash decl.toUTF8)).take 12}"

/-- The traversal of a figure's page block: it gets its anchor (once) and is recorded with the
path of its file. -/
def traversePageWith (id : InternalId) (json : Lean.Json) :
    ReaderT TraverseContext (StateT TraverseState (BuildLogT IO)) Unit := do
  let .str decl := json | Verso.reportError "Malformed data of a figure's page"
  let ctxt ← read
  let key := (toJson id).compress
  let reg := Registry.get (← get)
  if !reg.pages.any (·.key == key) then
    let reg := { reg with pages := reg.pages.push { decl, key, path := ctxt.path } }
    modify fun st => st.set registryKey reg
  let _ ← Verso.Genre.Manual.externalTag id ctxt.path s!"figure-page-{pageSlug decl}"

/-- The link to the page of the figure `decl`, relative to the site's root, if it has one. -/
def pageLink? (st : TraverseState) (decl : String) : Option String := do
  let pp ← (Registry.get st).pages.find? (·.decl == decl)
  let .ok (id : InternalId) := Lean.Json.parse pp.key >>= fromJson? | none
  let link ← st.resolveId id
  pure link.relativeLink

/-! ### HTML -/

/-- The address of a file of the figures folder, from the site's root. -/
def fileUrl (path : String) : String := s!"/-verso-data/{figureFolder}/{path}"

/-- The address of a file of the figures folder relative to a page's `<base>` (for `srcset`,
which Verso does not rewrite). -/
def fileUrlRelative (path : String) : String := s!"-verso-data/{figureFolder}/{path}"

/-- The file of a figure with the format `fmt` and the name suffix `name`, if it has one. -/
def pick? (files : Array FileInfo) (fmt name : String) : Option FileInfo :=
  files.find? fun f => f.format == fmt && f.name == name

/-- The first 12 digits of a fingerprint. -/
def shortFingerprint (fp : String) : String := (fp.take 12).toString

/-- An `<img>` of a figure's file. -/
def imgTag (f : FileInfo) (cls alt title : String) (width : Option String) : Html :=
  let size := match f.size with
    | some (w, h) => #[("width", toString w), ("height", toString h)]
    | none => #[]
  let style := match width with
    | some w => #[("style", s!"width: {w}")]
    | none => #[]
  .element "img" (#[("class", cls), ("src", fileUrl f.path), ("alt", alt), ("title", title)] ++
    size ++ style ++ #[("decoding", "async")]) .empty

/-- The pictures of a figure: the chosen format in the light theme and, when the figure has one,
the dark theme; an animation's poster frame for readers who ask for reduced motion. With a
backdrop, the figure is drawn over the backdrop's picture of the same theme, and the backdrop's
picture carries the text alternative. `none` if the figure has no file in the chosen format. -/
def pictureHtml (p : Placed) : Option Html := do
  let d := p.data
  let light ← pick? p.files d.format ""
  let dark := pick? p.files d.format "-dark"
  let poster := pick? p.files "png" "-poster"
  let alt := if d.backdrop.isSome then "" else d.alt
  let narrowOf := fun (f : FileInfo) => pick? p.files d.format (if f.name == "-dark" then
    "-narrow-dark" else "-narrow")
  let one (f : FileInfo) (cls : String) : Html :=
    let img := match narrowOf f with
      | some nf =>
        .element "picture" #[("class", s!"pilean-figure-motion {cls}")] (.seq #[
          .element "source" #[("media", "(max-width: 560px)"),
            ("srcset", fileUrlRelative nf.path)] .empty,
          imgTag f "pilean-figure-img" alt d.title d.width])
      | none => imgTag f s!"pilean-figure-img {cls}" alt d.title d.width
    match poster with
    | some pf =>
      .element "picture" #[("class", s!"pilean-figure-motion {cls}")] (.seq #[
        .element "source" #[("media", "(prefers-reduced-motion: reduce)"),
          ("srcset", fileUrlRelative pf.path)] .empty,
        imgTag f "pilean-figure-img" alt d.title d.width])
    | none => img
  let pics := match dark with
    | some df => Html.seq #[one light "pilean-figure-light", one df "pilean-figure-dark"]
    | none => one light "pilean-figure-only"
  match d.backdrop with
  | none => pure pics
  | some b =>
    let back (theme cls : String) : Html :=
      .element "img" #[("class", s!"pilean-backdrop-img {cls}"), ("src", backdropUrl b theme),
        ("alt", d.alt), ("decoding", "async")] .empty
    let backs := if backdropThemed b then
        Html.seq #[back "light" "pilean-figure-light", back "dark" "pilean-figure-dark"]
      else back "light" "pilean-figure-only"
    let style := match d.width with
      | some w => #[("style", s!"width: {w}")]
      | none => #[]
    pure (.element "div" (#[("class", "pilean-figure-stack")] ++ style) (.seq #[backs,
      .element "div" #[("class", "pilean-figure-over"), ("aria-hidden", "true")] pics]))

open Verso.Output.Html in
/-- A file and line, linked to the repository when the site has one. -/
def placeHtml (file : String) (line : Nat) (href? : Option String) : Html :=
  let text := if line > 0 then s!"{file}:{line}" else file
  match href? with
  | some href => html%{<a class="pilean-repo-link" href={href}>{.text text}</a>}
  | none => html%{<span class="pilean-place">{.text text}</span>}

open Verso.Output.Html in
/-- A fingerprint: the full digits, shown shortened, the whole on hover and when copied. -/
def fingerprintHtml (fp : String) : Html :=
  html%{<code class="pilean-fingerprint" title={fp}>{.text fp}</code>}

/-- The fingerprint of the file a figure shows. -/
def shownFingerprint (p : Placed) : String :=
  (pick? p.files p.data.format "").map (·.fingerprint) |>.getD ""

/-- How a document shows a declaration a figure names: `decl` gives the declaration's name as
the source line shows it, `place` its file and line (with the repository link of the site's
options, if any), and `target` the declaration's own place in the document for the link mode
`site` (`LeanLinks`), if it has one: a Blueprint entry, a docstring. The figure a declaration
draws is its place too, without `target` saying so. -/
structure DeclStyle where
  /-- The declaration's name. -/
  decl : String → Html
  /-- The file and line of a declaration, and the repository link the traversal computed. -/
  place : DeclRef → Option String → Html
  /-- The declaration's place in the document, as a link relative to the site's root. -/
  target : TraverseState → String → Option String := fun _ _ => none
  /-- How the document typesets the formulas in the captions of a figure's animation. -/
  formulas : FigureData → Formulas := fun _ => .browser

instance : Inhabited DeclStyle := ⟨{ decl := fun _ => .empty, place := fun _ _ => .empty }⟩

/-- True if a character is left as it is in a `lean:decl/` link. -/
def declLinkChar (c : Char) : Bool :=
  c.toNat < 128 && (c.isAlphanum || c == '.' || c == '_' || c == '~' || c == '-' || c == '\'' ||
    c == '!' || c == '/' || c == ':')

/-- The `lean:decl/<Name>` link of a declaration, everything outside `declLinkChar`
percent-encoded as UTF-8 (the form Verso Blueprint's Lean anchors use). -/
def leanDeclHref (name : String) : String :=
  let hex := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 55 + n)
  "lean:decl/" ++ name.foldl (init := "") fun out c =>
    if declLinkChar c then out.push c
    else (String.singleton c).toUTF8.foldl (init := out) fun out b =>
      ((out.push '%').push (hex (b.toNat / 16))).push (hex (b.toNat % 16))

/-- A link to the figure placed as `p`, relative to the site's root, if the traversal gave it an
anchor. -/
def placedLink? (st : TraverseState) (p : Placed) : Option String := do
  let .ok (id : InternalId) := Lean.Json.parse p.key >>= fromJson? | none
  let link ← st.resolveId id
  pure link.relativeLink

/-- Where the pages being written link declarations: the mode, and in the mode `site` the place
of each declaration that has one. -/
structure Links where
  /-- The mode. -/
  mode : LeanLinks
  /-- The place of a declaration in the site. -/
  place : String → Option String

/-- The links of a document: the site's mode (`ideil` without a rendered site), the document's
places of declarations (`DeclStyle.target`), then the figures they draw. -/
def Links.of (s : DeclStyle) (st : TraverseState) (site : Option SiteRender) : Links :=
  let placed := (Registry.get st).placed.qsort (·.order < ·.order)
  { mode := (site.map (·.options.leanLinks)).getD .ideil,
    place := fun n => s.target st n <|>
      placed.findSome? fun p => if p.data.decl == n then placedLink? st p else none }

/-- The link of the declaration `n`, if the mode gives it one; in the mode `site`, a declaration
without a place is recorded in `unlinkedRef` (the build warns about it) unless `here` says the
reader is at its place already (the figure it draws). -/
def Links.href (l : Links) (n : String) (here : Option String := none) : IO (Option String) :=
  match l.mode with
  | .ideil => pure (some (leanDeclHref n))
  | .none => pure none
  | .site => match l.place n with
    | some h => pure (if some h == here then none else some h)
    | none => do unlinkedRef.modify (·.insert n); pure none

open Verso.Output.Html in
/-- A declaration as a page shows it with its link (`Links.href`): in the mode `ideil` a
`lean:decl/` link shown only when the page's root has `data-lean-links`, with the plain name
otherwise; in the mode `site` a link into the site; else the name alone. -/
def declLinkHtml (s : DeclStyle) (l : Links) (n : String) (here : Option String := none) :
    IO Html := do
  match ← l.href n here with
  | none => pure (s.decl n)
  | some h =>
    if l.mode == .ideil then
      pure (.seq #[html%{<a class="pilean-lean-link" href={h}>{s.decl n}</a>},
        html%{<span class="pilean-lean-text">{s.decl n}</span>}])
    else pure html%{<a class="pilean-site-link" href={h}>{s.decl n}</a>}

open Verso.Output.Html in
/-- The key of the theorem in a figure's source line, by the figure's standing in the site's
render (`standing`): the label of the standing `linked` (`linkedLabel`), `linked-floating`
(`linkedFloatingLabel`), `partial` (`partialLabel`) or `conditional` (`conditionalLabel`), each
with its class. Without a render, or
for a standing without theorems, nothing about the theorem was checked, so the key is
`uncheckedLabel`. -/
def theoremKey (standing : Option Standing) : String × String :=
  match standing with
  | some (.linked _) => (linkedLabel, "pilean-source-linked")
  | some (.linkedFloating _) => (linkedFloatingLabel, "pilean-source-linked-floating")
  | some (.partialStatement _) => (partialLabel, "pilean-source-partial")
  | some (.conditional _) => (conditionalLabel, "pilean-source-conditional")
  | _ => (uncheckedLabel, "pilean-source-unchecked")

open Verso.Output.Html in
/-- The source line under a figure's caption; the figure's own declaration gets no link to the
figure itself (`here`). The key of the theorem follows the figure's `standing` (`theoremKey`). -/
def sourceLineWith (s : DeclStyle) (l : Links) (st : TraverseState) (p : Placed) (fp : String)
    (here : Option String := none) (standing : Option Standing := none) : IO Html := do
  let d := p.data
  let (key, keyCls) := theoremKey standing
  let thm : Html ← match d.proves with
    | some t => pure html%{<span class="pilean-source-item">
        <span class={s!"pilean-source-key {keyCls}"}>{key}</span>{← declLinkHtml s l t.name}
        {s.place t p.theoremHref}</span>}
    | none => pure .empty
  let src : DeclRef := { name := d.decl, module := d.module, file := d.file, line := d.line }
  let pageItem : Html := match pageLink? st d.decl with
    | some h => html%{<span class="pilean-source-item"><span class="pilean-source-key">{"Page"}</span>
        <a class="pilean-page-link" href={h}>{"code, standing and provenance"}</a></span>}
    | none => .empty
  pure html%{<span class="pilean-figure-source">
      <span class="pilean-source-item"><span class="pilean-source-key">{"Source"}</span>
        {← declLinkHtml s l d.decl here}{s.place src p.sourceHref}</span>
      <span class="pilean-source-item"><span class="pilean-source-key">{"Fingerprint"}</span>
        {fingerprintHtml fp}</span>
      {thm}
      {pageItem}
    </span>}

open Verso.Genre.Manual in
/-- The script of explorers (`explorerJs`) as a file of the site, `pilean-explorer.js`, loaded
deferred. -/
def explorerJsFile : JsFile :=
  { filename := "pilean-explorer.js", defer := true, contents := ⟨explorerJs⟩, sourceMap? := none }

/-! The stylesheets are files of the site too, each a copy of a file of the folder `static`, so a
page has no `style` element of the adapter in its head. -/

open Verso.Genre.Manual in
/-- The stylesheet of the figure blocks and the figures page (`figureCss`), `pilean-figure.css`. -/
def figureCssFile : CssFile := { filename := "pilean-figure.css", contents := ⟨figureCss⟩ }

open Verso.Genre.Manual in
/-- The stylesheet of a figure's page (`pageCss`), `pilean-page.css`. -/
def pageCssFile : CssFile := { filename := "pilean-page.css", contents := ⟨pageCss⟩ }

open Verso.Genre.Manual in
/-- The stylesheet of inline pictures (`inlineCss`), `pilean-inline.css`. -/
def inlineCssFile : CssFile := { filename := "pilean-inline.css", contents := ⟨inlineCss⟩ }

open Verso.Genre.Manual in
/-- The stylesheet of explorers (`explorerCss`), `pilean-explorer.css`. -/
def explorerCssFile : CssFile := { filename := "pilean-explorer.css", contents := ⟨explorerCss⟩ }

open Verso.Genre.Manual in
/-- The stylesheet of motions, `pilean-motion.css`: the file `static/pilean-motion.css`, which
holds `motionCss` written out on one line (`motionCssFileAgrees`). -/
def motionCssFile : CssFile :=
  { filename := "pilean-motion.css", contents := ⟨include_str "../static/pilean-motion.css"⟩ }

/-- Does `static/pilean-motion.css` hold `motionCss`, after its comments? The adapter's checks
(`lake test`) require it. -/
def motionCssFileAgrees : Bool :=
  let text := motionCssFile.contents.css
  let rules := (text.splitOn "*/").getLast?.getD ""
  rules.trimAscii.toString == motionCss

/-- The id a figure's elements are named after: its anchor's id, or one from its declaration and
its place in the document. -/
def figureDomId (p : Placed) (idAttr : Array (String × String)) : String :=
  match idAttr.find? (·.1 == "id") with
  | some (_, v) => v
  | none => s!"pilean-figure-{p.order}"

/-- The declarations the elements of an inline picture name (`data-lean-decl`), in document
order. -/
partial def nodeDecls : Svg.Node → Array String
  | .text _ => #[]
  | .element _ attrs kids =>
    let own := (attrs.find? (·.1 == "data-lean-decl")).map (·.2) |>.toArray
    own ++ kids.flatMap nodeDecls

/-- The links of the declarations the pictures `is` name, as a function for `prefixNode`. -/
def pictureLinks (l : Links) (is : Array InlineSvg) : IO (String → Option String) := do
  let names := (is.flatMap fun i => i.nodes.flatMap nodeDecls).foldl (init := #[])
    fun acc n => if acc.contains n then acc else acc.push n
  let mut m : Std.HashMap String String := {}
  for n in names do
    if let some h ← l.href n then m := m.insert n h
  return fun n => m[n]?

/-- A picture of a figure's file in the light theme and, when it has one, the dark theme, each a
`picture` element with the file of the narrow rendition as its source on small screens when there
is one: the files with the suffix `name` and `name ++ "-dark"`, and `narrow` and `narrow ++ "-dark"`
when `narrow` is given.
The pictures have no text alternative (`alt=""`): what they show is said by the text beside them.
`lazy` loads them only when they are about to be seen. -/
def themedPictures (files : Array FileInfo) (name : String) (narrow : Option String)
    (lazy : Bool) : Html :=
  let one (light : FileInfo) (narrowFile : Option FileInfo) (cls : String) : Html :=
    let size := match light.size with
      | some (w, h) => #[("width", toString w), ("height", toString h)]
      | none => #[]
    -- the narrow file's own size, so that a lazy still reserves the box it is drawn in
    let source := match narrowFile with
      | some nf => Html.element "source" (#[("media", "(max-width: 560px)"),
          ("srcset", fileUrlRelative nf.path)] ++ match nf.size with
            | some (w, h) => #[("width", toString w), ("height", toString h)]
            | none => #[]) .empty
      | none => .empty
    .element "picture" #[("class", cls)] (.seq #[source,
      .element "img" (#[("src", fileUrl light.path), ("alt", "")] ++ size ++
        (if lazy then #[("loading", "lazy")] else #[]) ++ #[("decoding", "async")]) .empty])
  match pick? files "svg" name with
  | none => .empty
  | some light =>
    match pick? files "svg" (name ++ "-dark") with
    | some dark => .seq #[one light (narrow.bind (pick? files "svg" ·)) "pilean-figure-light",
        one dark (narrow.bind fun n => pick? files "svg" (n ++ "-dark")) "pilean-figure-dark"]
    | none => one light (narrow.bind (pick? files "svg" ·)) "pilean-figure-only"

/-- What the stills of a motion say of still `k` (from 0) of `n`: `Step 3 of 5: caption`. The stills
are counted, not the keys: a key that is not a still has no step of its own here. -/
def motionStepText (captions : Array String) (k : Nat) : String :=
  filmStepText ((captions[k]?).getD "") k captions.size

/-- The key of still `i` of a motion (the `k` of its files `-key-k`): `MotionData.stillKeys`, or
`i` when the data has none. -/
def stillKeyOf (d : MotionData) (i : Nat) : Nat := d.stillKeys.getD i i

/-- The width of the still `name` (`-key-0`, `-narrow-key-0`) among a figure's files, if
known. -/
def stillWidth? (files : Array FileInfo) (name : String) : Option Nat :=
  (pick? files "svg" name).bind fun f => f.size.map (·.1)

/-- The stills of a film as a page has them: files of the site, or pictures inline. -/
structure FilmStills where
  /-- The picture of the still with the suffix `still` (`key-2`), in both themes and renditions,
  loaded only when it is about to be seen when `lazy`. `place` is unique among the pictures of the
  film. It has no text alternative: what it shows is said by the text beside it. -/
  picture : (still place : String) → (lazy : Bool) → Html
  /-- The width of the stills, if known. -/
  width : Option Nat := none
  /-- The width of the narrow rendition's stills, if there is one and it is known. -/
  narrowWidth : Option Nat := none

/-- The stills of the film `f` among a figure's files (`themedPictures`). -/
def FilmStills.ofFiles (f : Film) (files : Array FileInfo) : FilmStills :=
  { picture := fun still _ lazy =>
      themedPictures files s!"-{still}" (f.narrow.map fun _ => s!"-narrow-{still}") lazy
    width := stillWidth? files s!"-{f.posterStill}"
    narrowWidth := f.narrow.bind fun _ => stillWidth? files s!"-narrow-{f.posterStill}" }

/-- The markup of a film (`Film`) shown in a page (see `motionCss` and `playerCss`): a wrapper
`div.pilean-motion` that carries `data-bp-motion` (what the Verso Blueprint motion switch looks
for), holding

* the stage (a group named `name, animation`): the moving picture inline (`f.wide`, the class
  `pilean-motion-live`), and, when the film has one, its narrow rendition's (`f.narrow`), both
  present from the page's load (an `svg` inserted later would start a clock of its own), each with
  the accessible name `alt`; and over them the poster's still (its narrow and dark twins too),
  shown while the stage is hovered or focused on a page whose scripts do not run. The stage is
  focusable, so that a reader at the keyboard can then cover the motion with the still. The moving
  picture has no declaration links: on such a page they could not be reached, since hovering and
  focusing it show the still instead;
* the player's controls (`playerHtml`), hidden until `pilean-player.js` runs them, when there is
  something to play (`Film.playable`);
* unless `stills` is false (the figure's page, which shows them below): the stills of the steps, in
  order (`FilmStep.still`, the narrow rendition's and their dark twins), each with its caption
  (`filmStepText`), or the poster's still alone when the film has no steps; read once by assistive
  technology after the picture, the list's columns sized from the stills' widths (`stillColumnClasses`, with their
  rules in a `style` element after the list). Without them
  the motion has the class `pilean-motion-bare`, and turning motion off without the player shows
  the poster's still in the stage instead (`motionOffRules`).

`base` is unique in the page: every id and `data-pilean-actor` of a moving picture gets the
prefix `base-mw-` (its narrow rendition `base-mn-`), and the list of stills has the id
`base-keys`; the formulas of the captions, `formulas`, have the places `captionPlace base "player" i`
in the controls and `captionPlace base "key" i` in the list. `name` is how the page names the figure
(`Figure 2.1`), `pictures` its stills, `path k` the file a rendition is the body of (`""` or
`"-narrow"`), `width` its CSS width if given, `marks` attributes of the wrapper that say what the
film is of. The root of a moving picture names the poster's still (`data-pilean-poster`: its key,
for a still `key-k`). -/
def filmHtml (base : String) (name alt : String) (f : Film) (pictures : FilmStills)
    (path : String → Option String) (width : Option String := none) (stills : Bool := true)
    (marks : Array (String × String) := #[]) (formulas : SetFormulas := {}) : Html :=
  let base := domSafe base
  let keysId := s!"{base}-keys"
  let posterName := if f.posterStill.startsWith "key-" then (f.posterStill.drop 4).toString
    else f.posterStill
  let live := fun (suffix rendition : String) (picture : InlineSvg) =>
    Html.raw (inlineSvgText s!"{base}-{suffix}" picture (fun _ => none) alt
      (cls := s!"pilean-motion-live pilean-motion-{rendition}") (file := path
        (if rendition == "narrow" then "-narrow" else ""))
      (attrs := #[("data-pilean-poster", posterName)]))
  let posterPics := pictures.picture f.posterStill "still" false
  let item := fun (still : String) (k : Nat) =>
    Html.element "span" #[("class", "pilean-motion-key-pic")]
      (pictures.picture still s!"key-{k}" true)
  let keys := if f.steps.isEmpty then
      #[Html.element "li" #[("class", "pilean-motion-key"), ("data-poster", "")]
        (item f.posterStill 0)]
    else f.steps.mapIdx fun i s =>
    Html.element "li" (#[("class", "pilean-motion-key")] ++
        (if s.still == f.posterStill then #[("data-poster", "")] else #[])) (.seq #[
      item s.still i,
      .element "p" #[("class", "pilean-motion-key-caption")]
        (s.captionHtml (filmStepText "" i f.steps.size) formulas (captionPlace base "key" i))])
  let stageStyle := match width with
    | some w => #[("style", s!"width: {w}")]
    | none => #[]
  let cls := "pilean-motion" ++ (if f.narrow.isSome then " pilean-motion-has-narrow" else "") ++
    (if width.isSome then " pilean-motion-sized" else "") ++
    (if stills then "" else " pilean-motion-bare")
  .element "div" (#[("class", cls)] ++ marks ++ #[("data-bp-motion", ""), ("id", base)]) (.seq #[
    .element "div" (#[("class", "pilean-motion-stage"), ("tabindex", "0"), ("role", "group"),
        ("aria-label", s!"{name}, animation")] ++
        stageStyle) (.seq #[
      live "mw" "wide" f.wide,
      match f.narrow with
      | some n => live "mn" "narrow" n
      | none => .empty,
      .element "span" #[("class", "pilean-motion-still"), ("aria-hidden", "true")] posterPics]),
    if f.playable then playerHtml f name formulas base else .empty,
    let wide := pictures.width
    let small := pictures.narrowWidth
    let rules := stillColumnRules wide small
    if stills then .seq #[
      .element "ol" #[("class", s!"pilean-motion-keys {stillColumnClasses wide small}".trimAscii
          |>.toString), ("id", keysId), ("aria-label", s!"The key frames of {name}")] (.seq keys),
      if rules.isEmpty then .empty
      else .element "style" #[("class", "pilean-stills-css")] (.text rules)] else .empty])

/-- The markup of a motion of plane figures shown in a page: that of its film (`Film.ofMotion`,
`filmHtml`). -/
def motionHtml (base : String) (name alt : String) (main : MotionData)
    (narrow : Option MotionData) (files : Array FileInfo) (path : String → Option String)
    (width : Option String := none) (stills : Bool := true) (formulas : SetFormulas := {}) :
    Html :=
  let f := Film.ofMotion main narrow
  filmHtml base name alt f (.ofFiles f files) path width stills (formulas := formulas)

/-- The attributes of the wrapper of a scene's film: the scene is told apart from a motion of plane
figures, whose files a site check rebuilds from their key stills. -/
def sceneMarks : Array (String × String) := #[("data-pilean-scene", "")]

/-- The markup of a scene shown in a page: that of its film (`Film.ofWeb`, `filmHtml`). The page's
picture is the body of the scene's file `-live`. -/
def sceneHtml (base : String) (name alt : String) (w : Scene.WebData) (files : Array FileInfo)
    (path : String → Option String) (width : Option String := none) (stills : Bool := true)
    (formulas : SetFormulas := {}) : Html :=
  let f := Film.ofWeb w
  filmHtml base name alt f (.ofFiles f files) (fun suffix => path (suffix ++ "-live")) width stills
    sceneMarks formulas

/-- The inline markup of a figure (`inline := true`, explorers, motions and scenes), from the site's
render: the picture (and its narrow rendition, shown on small screens) as `svg` elements, an
explorer's frames and controls, or a motion's or a scene's moving picture and stills (`motionHtml`,
`sceneHtml`); `none` when the figure is shown as files. Each picture names its file. A motion's
stills are left out when `motionStills` is false (the figure's page shows them in a section of their
own). `formulas` typesets the formulas of the captions of a motion or a scene. -/
def inlinePicture? (l : Links) (site : Option SiteRender) (p : Placed)
    (idAttr : Array (String × String)) (motionStills : Bool := true)
    (formulas : Formulas := .browser) : IO (Option Html) := do
  let d := p.data
  let base := figureDomId p idAttr
  let some site := site | return none
  let some fig := site.figures[d.decl]? | return none
  let file := fun (name : String) => fig.files.find? fun f => f.format == .svg && f.name == name
  let path := fun (name : String) => (file name).map (·.built.entry.path)
  if let some (main, narrow) := motionOf? fig.files then
    let film := Film.ofMotion main narrow
    if let some why := film.problem? then
      throw <| IO.userError s!"{d.decl}: the player cannot show the motion: {why}"
    let base := s!"{base}-motion"
    let done ← film.setFormulas formulas (domSafe base)
      (if motionStills then ["player", "key"] else ["player"])
    return some (motionHtml base s!"Figure {p.number}" d.alt main narrow p.files path
      d.width (stills := motionStills) (formulas := done))
  if let some w := sceneOf? fig.files then
    let film := Film.ofWeb w
    if let some why := film.problem? then
      throw <| IO.userError s!"{d.decl}: the player cannot show the scene: {why}"
    let base := s!"{base}-motion"
    let done ← film.setFormulas formulas (domSafe base)
      (if motionStills then ["player", "key"] else ["player"])
    return some (sceneHtml base s!"Figure {p.number}" d.alt w p.files path
      d.width (stills := motionStills) (formulas := done))
  if !d.inline && !d.explorer then return none
  if d.explorer then
    let some f := file "" | return none
    let some fs := f.frames | return none
    let href ← pictureLinks l fs.frames
    return some (.raw (explorerHtml s!"{base}-x" fs href d.alt s!"Figure {p.number}"
      (fun k => path s!"-frame-{k}")))
  let some f := file "" | return none
  let some i := f.inline | return none
  let narrow := (file "-narrow").bind (·.inline)
  let href ← pictureLinks l (#[i] ++ narrow.toArray)
  let wide := inlineSvgText s!"{base}-svg" i href d.alt (file := path "")
  match narrow with
  | some n =>
    let narrow := inlineSvgText s!"{base}-svg-narrow" n href d.alt (file := path "-narrow")
    return some (.element "div" #[("class", "pilean-has-narrow")] (.seq #[
      .element "div" #[("class", "pilean-inline-frame pilean-inline-wide")] (.raw wide),
      .element "div" #[("class", "pilean-inline-frame pilean-inline-narrow")] (.raw narrow)]))
  | none => return some (.element "div" #[("class", "pilean-inline-frame")] (.raw wide))

open Verso.Output.Html in
/-- What a motion's caption says, in every adapter, on a page without the player (whose script hides
the note: it has controls): that it is an animation, and that the poster
key's still covers it while the pointer is over it or it has the keyboard's focus, and after a click
or a tap until a click elsewhere (the focus they give it). The clock runs on under the still, so the
picture is elsewhere in its cycle when the still goes. Hidden while motion is off, when the stills
are shown, and in print (`motionOffRules`). -/
def motionHintText : String :=
  "Animation; a still replaces it while you point at it or focus it, or after a click or tap \
    until you click elsewhere."

/-- The HTML of a figure block; `site` is the site's render, which inline pictures, explorers and
motions are read from and which sets the link mode. The caption of a motion ends with
`motionHintText` and `motionNote` (the Blueprint adapter's link to its motion switch). -/
def figureHtmlWith (s : DeclStyle) (st : TraverseState) (p : Placed)
    (idAttr : Array (String × String)) (caption : Html) (site : Option SiteRender := none)
    (motionNote : Option Html := none) : IO Html := do
  let d := p.data
  let l := Links.of s st site
  let hasDark := (pick? p.files d.format "-dark").isSome ||
    p.files.any (·.name.endsWith "-dark") || (d.backdrop.map backdropThemed).getD false
  let cls := if hasDark then "pilean-figure pilean-figure-has-dark" else "pilean-figure"
  let picture := match ← inlinePicture? l site p idAttr (formulas := s.formulas d) with
    | some h => h
    | none => (pictureHtml p).getD
      html%{<p class="pilean-figure-missing">{.text s!"No {d.format} file for {d.decl}."}</p>}
  let captionBody : Html := match d.docCaption with
    | some c => html%{<span class="pilean-figure-text">{codeMarksHtml c}</span>}
    | none => html%{<span class="pilean-figure-text">{caption}</span>}
  let capId := s!"{figureDomId p idAttr}-caption"
  let cls := if d.explorer then cls ++ " pilean-figure-explorer" else cls
  let role := if d.explorer then #[("role", "group"), ("aria-labelledby", capId)] else #[]
  let source ← sourceLineWith s l st p (shownFingerprint p) (here := placedLink? st p)
    (standing := (site.bind fun x => x.figures[d.decl]?).map (·.standing))
  let isMotion := (site.bind fun x => x.figures[d.decl]?).any fun f =>
    (motionOf? f.files).isSome || (sceneOf? f.files).any fun w => (Film.ofWeb w).playable
  let cls := if isMotion then cls ++ " pilean-figure-has-motion" else cls
  let note : Html := if isMotion then
      .element "span" #[("class", "pilean-motion-note")] (.seq #[
        .element "span" #[("class", "pilean-motion-hint")] (.text motionHintText),
        match motionNote with
        | some h => .seq #[.text " ", h]
        | none => .empty])
    else .empty
  pure <| .element "figure" (idAttr ++ #[("class", cls), ("data-lean-decl", d.decl)] ++ role)
    (.seq #[
      html%{<div class="pilean-figure-frame">{picture}</div>},
      .element "figcaption" #[("class", "pilean-figure-caption"), ("id", capId)] (.seq #[
        html%{<span class="pilean-figure-number">{.text s!"Figure {p.number}"}</span>},
        captionBody, source, note])])

/-! ### The figures page and references -/

/-- The words of a figure's standing, as its page and the figures page say them first: its label
(`Standing.label`), followed by a colon when theorems follow it. The standings `linked`,
`partial` and `conditional` have different labels. -/
def standingWords (s : Standing) : String :=
  if s.theorems.isEmpty then s.label else s.label ++ ":"

open Verso.Output.Html in
/-- The standing of the figure `decl` in the figures page's list: the lead `claimLead` and the words
of `standingWords`, and, for a figure with linked theorems, each theorem with its link and
place. -/
def standingSummaryHtml (s : DeclStyle) (l : Links) (site : Option SiteRender) (decl : String) :
    IO Html := do
  let some fig := site.bind (·.figures[decl]?)
    | return html%{<dt>{"Standing"}</dt><dd>{"not rendered"}</dd>}
  let page := site.bind (·.pages[decl]?)
  let sourceOptions ← sourceOptionsRef.get
  let thms ← fig.standing.theorems.mapM fun t => do
    let place : Html := match page.bind (·.theorems.find? (·.decl.name == t)) with
      | some ti =>
        let r : DeclRef := { name := t, module := ti.decl.module, file := ti.decl.file,
                             line := ti.decl.line }
        s.place r (site.bind fun x => repoHref (sourceOptions x.options r.file) r.file r.line)
      | none => .empty
    pure html%{<span class="pilean-standing-theorem">{← declLinkHtml s l t}{place}</span>}
  let cls := s!"pilean-standing pilean-standing-{fig.standing.word}"
  let words := claimLead ++ " " ++ standingWords fig.standing
  pure html%{<dt>{"Standing"}</dt><dd class={cls}>{.text words}
    {if thms.isEmpty then Html.empty else .seq (#[Html.text " "] ++ thms)}</dd>}

/-- The words of a file's name suffix, from its parts (`narrow`, `key`, `2`, `dark`): a key
still `key k` as `key frame k+1`, the contact sheet `keys` as `key frames`, the poster as `still`,
an explorer's `frame k` as `frame k`, and the other parts as they are. -/
def suffixWords : List String → List String
  | "key" :: k :: rest =>
    match k.toNat? with
    | some n => s!"key frame {n + 1}" :: suffixWords rest
    | none => "key" :: suffixWords (k :: rest)
  | "frame" :: k :: rest =>
    if k.toNat?.isSome then s!"frame {k}" :: suffixWords rest
    else "frame" :: suffixWords (k :: rest)
  | "keys" :: rest => "key frames" :: suffixWords rest
  | "poster" :: rest => "still" :: suffixWords rest
  | w :: rest => w :: suffixWords rest
  | [] => []

/-- The label of a file in the list of files: its format, then what its name suffix says
(`suffixWords`): `SVG`, `PNG (dark)`, `PDF (still)`, `SVG (narrow, key frame 2, dark)`. -/
def fileLabel (f : FileInfo) : String :=
  let fmt := match f.format with
    | "svg" => "SVG"
    | "png" => "PNG"
    | "apng" => "APNG"
    | "gif" => "GIF"
    | "pdf" => "PDF"
    | other => other
  let parts := ((f.name.drop 1).toString.splitOn "-").filter (!·.isEmpty)
  if parts.isEmpty then fmt else s!"{fmt} ({", ".intercalate (suffixWords parts)})"

open Verso.Output.Html in
/-- One entry of the figures page; `math` is the class of a run of TeX in the caption. -/
def indexEntryWith (s : DeclStyle) (l : Links) (math : String) (st : TraverseState)
    (site : Option SiteRender) (p : Placed) : IO Html := do
  let d := p.data
  let href := (placedLink? st p).getD "#"
  let thumb := match pick? p.files "svg" "" <|> pick? p.files "png" "" with
    | some f =>
      let img := imgTag f "pilean-index-img" (if d.backdrop.isSome then "" else d.alt) d.title none
      let inner := match d.backdrop with
        | some b => Html.element "span" #[("class", "pilean-index-stack")] (.seq #[
            .element "img" #[("class", "pilean-index-img"), ("src", backdropUrl b "light"),
              ("alt", d.alt), ("decoding", "async")] .empty,
            .element "span" #[("class", "pilean-index-over")] img])
        | none => img
      html%{<a class="pilean-index-thumb" href={href}>{inner}</a>}
    | none => .empty
  let files := p.files.map fun f =>
    html%{<a href={fileUrl f.path} title={s!"{f.bytes} bytes, SHA-256 {f.sha256}"}>
      {.text (fileLabel f)}</a>}
  let standing ← standingSummaryHtml s l site d.decl
  let page : Html := match pageLink? st d.decl with
    | some h => html%{<dt>{"Page"}</dt><dd><a class="pilean-page-link" href={h}>
        {"code, standing and provenance"}</a></dd>}
    | none => .empty
  let caption := d.captionHtml math
  let src : DeclRef := { name := d.decl, module := d.module, file := d.file, line := d.line }
  pure html%{<li>
      {thumb}
      <div class="pilean-index-body">
        <p class="pilean-index-title"><a href={href}>{.text s!"Figure {p.number}"}</a>
          {.text " "}{caption}</p>
        <dl class="pilean-index-facts">
          <dt>{"Source"}</dt><dd>{← declLinkHtml s l d.decl}{s.place src p.sourceHref}</dd>
          <dt>{"Fingerprint"}</dt><dd>{fingerprintHtml (shownFingerprint p)}</dd>
          <dt>{"Files"}</dt><dd class="pilean-index-files">{files}</dd>
          {standing}
          {page}
        </dl>
      </div>
    </li>}

open Verso.Output.Html in
/-- The body of the figures page; `site` sets the link mode. -/
def figureListHtmlWith (s : DeclStyle) (math : String) (st : TraverseState)
    (site : Option SiteRender := none) : IO Html := do
  let reg := Registry.get st
  let placed := reg.placed.qsort (·.order < ·.order)
  let l := Links.of s st site
  let intro := html%{<p class="pilean-figure-index-intro">
      {"Every picture on this site was drawn by the site's build from the Lean declaration named
      beside it. The fingerprint covers what the picture shows and the declaration's source; "}
      <a href={fileUrl manifestName}>{"the manifest"}</a>
      {" lists every file with its SHA-256, and "}<code>{"pilean-verify"}</code>
      {" checks a copy of the folder against it."}</p>}
  if placed.isEmpty then
    return html%{<div class="pilean-figure-list">{intro}
      <p>{"This document has no figures."}</p></div>}
  let entries ← placed.mapM (indexEntryWith s l math st site)
  return html%{<div class="pilean-figure-list">{intro}
    <ol class="pilean-figure-index">{entries}</ol></div>}

open Verso.Output.Html in
/-- The link of `{figref "label"}[contents]`: "Figure 2" (or `contents`), linked to the figure
with that label; an error names a label no figure has. -/
def figrefHtml (st : TraverseState) (label : String) (contents : Array Html) :
    Except String Html := do
  let reg := Registry.get st
  let some p := reg.placed.find? (·.data.label == some label)
    | throw s!"No figure has the label {label}"
  let text := if contents.isEmpty then .text s!"Figure {p.number}" else .seq contents
  match st.resolveDomainObject figureDomain label with
  | .ok link => pure html%{<a class="pilean-figref" href={link.link}>{text}</a>}
  | .error e => throw e

end PILeanVerso
