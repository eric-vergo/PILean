/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import Lean.Data.Json
import Lean.Data.Position
import SubVerso.Module.Source
import PILean.Trust.Fingerprint

/-!
# What a figure's page shows of its code

Every figure of a site has a page of its own (`PILeanVersoManual.Page`). What that page shows of
the Lean code is computed where the site's table of figures (`site_figures%`) is elaborated, from
the environment of the site's generator, and kept as data in the generator: the figure's
declaration, the theorems that tie it to its object with their statements and axioms, and the
declarations of the project that the figure's value and those statements use.

## Main definitions

* `CodeDecl`, `TheoremInfo`, `ExternalName`, `FigurePageData`: the data of one page
* `SiteFigures`: the table of figures with the page data, as `site_figures%` makes it
* `codeDepth`, `codeInlineCap`, `codeMoreCap`, `externalCap`, `codeLineCap`: the caps
-/

namespace PILeanVerso

open Lean PILean.Trust

/-- How far the code of a figure's page follows the declarations of the project from the figure's
value and its theorems' statements: the declarations they name (depth 1) and the declarations
those name (depth 2). -/
def codeDepth : Nat := 2

/-- The most declarations a figure's page shows in full besides the figure's own; the others the
search reaches are listed by name (`codeMoreCap`). -/
def codeInlineCap : Nat := 16

/-- The most declarations a figure's page lists by name beyond those it shows in full. -/
def codeMoreCap : Nat := 200

/-- The most declarations of other packages (Lean, Mathlib, PILean) a figure's page names. -/
def externalCap : Nat := 60

/-- The most lines of one declaration a figure's page shows; the rest is at its source link. -/
def codeLineCap : Nat := 200

/-- The most characters of a pretty-printed signature or pin a page keeps. -/
def signatureCap : Nat := 4000

/-- The most pins written by `figure_pins%` that a figure's page lists for one theorem. -/
def pinListCap : Nat := 200

/-- The largest highlighted-module file a page reads. -/
def maxHighlightedBytes : Nat := 64 * 1024 * 1024

/-- True if a module name can name a file of the build folder: every component is a non-empty
string other than `.` and `..`, without `/`, `\` or a NUL. -/
def safeModuleName (m : Name) : Bool :=
  !m.isAnonymous && m.components.all fun c => match c with
    | .str .anonymous s => !s.isEmpty && s != "." && s != ".." &&
        !s.any (fun ch => ch == '/' || ch == '\\' || ch == '\x00')
    | _ => false

/-- Lake sets the compiled search path when it builds the generator. When it did not supply
the source path, look in the package that contains the compiled module. Only the standard
Lake layout is inferred. Custom source folders need the source search path from `lake env`. -/
private def packageSource? (m : Name) : IO (Option System.FilePath) := do
  for dir in ← searchPathRef.get do
    unless [".lake", "build", "lib", "lean"].isSuffixOf dir.components do continue
    unless ← (modToFilePath dir m "olean").pathExists do continue
    let root := dir / ".." / ".." / ".." / ".."
    return ← SubVerso.Module.findModuleSource? [root, root / "src"] m
  return none

/-- Read the module in the source search path of this Lake workspace. A direct launch can
also find a file in the working directory. -/
def moduleSource? (m : Name) : IO (Option FileMap) := do
  unless safeModuleName m do return none
  try
    let roots := (← getSrcSearchPath) ++ [System.FilePath.mk "."]
    let some path ← (SubVerso.Module.findModuleSource? roots m >>= fun
      | some p => pure (some p)
      | none => packageSource? m)
      | return none
    let md ← path.symlinkMetadata
    if md.type != .file || md.byteSize.toNat > maxHighlightedBytes then return none
    return some (FileMap.ofString (← IO.FS.readFile path))
  catch _ => return none

/-- A declaration a figure's page shows. -/
structure CodeDecl where
  /-- Its full name. -/
  name : String
  /-- Its module. -/
  module : String
  /-- The module's file, relative to the package's source folder (`PILean.Trust.moduleFile`). -/
  file : String
  /-- The line where its declaration starts (from 1; 0 if unknown). -/
  line : Nat := 0
  /-- The column where it starts. -/
  column : Nat := 0
  /-- The line where it ends (0 if unknown). -/
  endLine : Nat := 0
  /-- The exclusive end column of the declaration. -/
  endColumn : Nat := 0
  /-- SHA-256 of the source in Lean's range at table elaboration, empty if unavailable. -/
  sourceHash : String := ""
  /-- Its kind: `def`, `theorem`, `instance`, `structure`, `inductive`, `opaque` or `axiom`. -/
  kind : String := "def"
  /-- Its signature as Lean prints it, at most `signatureCap` characters: shown when the
  module's highlighted source is not available. -/
  signature : String := ""
  /-- How far it is from the figure (0 for the figure, 1 for what the figure's value or a
  theorem's statement names, 2 beyond). -/
  depth : Nat := 0
  /-- The declaration through which the search reached it. -/
  via : String := ""
deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- The text in Lean's half-open range. Empty or unknown ranges cannot confirm source. -/
def CodeDecl.source (d : CodeDecl) (fm : FileMap) : String :=
  if d.line == 0 || d.endLine < d.line then ""
  else String.Pos.Raw.extract fm.source (fm.ofPosition ⟨d.line, d.column⟩)
    (fm.ofPosition ⟨d.endLine, d.endColumn⟩)

/-- The digest of a nonempty declaration, or the empty string for an unknown range. -/
def CodeDecl.digest (d : CodeDecl) (fm : FileMap) : String :=
  let text := d.source fm
  if text.isEmpty then "" else PILean.Sha256.hex (PILean.Sha256.hashString text)

/-- A theorem that ties a figure to its object. -/
structure TheoremInfo where
  /-- The theorem's declaration. -/
  decl : CodeDecl
  /-- Its statement as Lean prints it for previews, or empty if printing failed. -/
  statement : String
  /-- The axioms it rests on, by name, sorted. -/
  axioms : Array String
  /-- The pins that `figure_pins%` wrote into its statement (`PILean.Trust.figurePinsKey`), each
  `c = v` as Lean prints it, at most `signatureCap` characters, and at most `pinListCap` of them. -/
  pins : Array String := #[]
  /-- The number of pins that `figure_pins%` wrote into its statement. -/
  pinCount : Nat := 0
deriving ToJson, FromJson, Inhabited, Repr

/-- A declaration of another package that the figure or a theorem names: listed, not shown. -/
structure ExternalName where
  /-- Its full name. -/
  name : String
  /-- Its module. -/
  module : String
deriving ToJson, FromJson, Inhabited, Repr, BEq

/-- What a figure's page shows of the Lean code. -/
structure FigurePageData where
  /-- The figure's declaration. -/
  decl : String
  /-- The modules' first components that count as the project (the figure's module's). -/
  roots : Array String
  /-- The figure's own declaration. -/
  figure : CodeDecl
  /-- The theorems of the figure's standing, in its order. -/
  theorems : Array TheoremInfo := #[]
  /-- The declarations of the project shown in full, nearest first (at most `codeInlineCap`). -/
  related : Array CodeDecl := #[]
  /-- The declarations of the project the search reached beyond those (at most `codeMoreCap`). -/
  more : Array CodeDecl := #[]
  /-- How many more the search reached than `more` lists. -/
  moreOmitted : Nat := 0
  /-- Declarations of other packages named at depth 1 (at most `externalCap`). -/
  external : Array ExternalName := #[]
  /-- How many more there were than `external` lists. -/
  externalOmitted : Nat := 0
deriving ToJson, FromJson, Inhabited, Repr

/-- A site's table of figures: the entries `figures%` would make for the site's outputs, each with
its standing set, and what each figure's page shows of its code, as JSON text (an array of
`FigurePageData`). `site_figures%` makes it. -/
structure SiteFigures where
  /-- The entries, sorted by module and then name. -/
  entries : Array FigureEntry
  /-- The page data of the entries, as the JSON text of an array of `FigurePageData`. -/
  pagesJson : String := "[]"

/-- A table without page data: the pages of its figures show no code. -/
instance : Coe (Array FigureEntry) SiteFigures := ⟨fun es => { entries := es }⟩

/-- Parsed theorem ranges and header digests by theorem name and complete source digest. -/
abbrev StatementHeaders := Std.HashMap (String × String) (Nat × Nat × String)

/-- Match each optional header to exactly one theorem in the page, in source table order.
A table without header metadata keeps the complete declarations. -/
def SiteFigures.pagesWithHeaders (t : SiteFigures) :
    Except String (Std.HashMap String FigurePageData × StatementHeaders) := do
  let rows : Array Json ← fromJson? (← Json.parse t.pagesJson)
  let mut pages : Std.HashMap String FigurePageData := {}
  let mut headers : StatementHeaders := {}
  for row in rows do
    let p : FigurePageData ← fromJson? row
    if pages.contains p.decl then throw s!"duplicate figure page {p.decl}"
    pages := pages.insert p.decl p
    let .ok values := row.getObjVal? "statementHeaders" | continue
    let entries : Array (String × String × Option (Nat × Nat × String)) ← fromJson? values
    if entries.size != p.theorems.size then throw s!"wrong theorem count for {p.decl}"
    let mut names : Std.HashSet String := {}
    for (name, hash, header?) in entries, thm in p.theorems do
      if names.contains name || name != thm.decl.name || hash != thm.decl.sourceHash then
        throw s!"unmatched theorem header for {p.decl}"
      names := names.insert name
      let some header := header? | continue
      let key := (name, hash)
      if hash.isEmpty || header.1 ≥ header.2.1 || header.2.2.isEmpty ||
          headers[key]?.any (· != header) then
        throw s!"invalid theorem header for {name}"
      headers := headers.insert key header
  return (pages, headers)

/-- The page data of a table, by declaration name, or why it cannot be read. -/
def SiteFigures.pages (t : SiteFigures) : Except String (Std.HashMap String FigurePageData) := do
  return (← t.pagesWithHeaders).1

end PILeanVerso
