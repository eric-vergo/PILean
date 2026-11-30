/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SubVerso.Module
import SubVerso.Module.Decl
import Lean.Data.Lsp.Basic
import PILeanVersoManual.PageData

/-!
# The highlighted source of a figure's code

A figure's page shows its declarations as highlighted Lean, with the hovers Lean's elaborator
gives each name. The environment of the site's generator does not hold the source, so it is read
from the per-module JSON files that SubVerso's `highlighted` module facet writes into the
workspace's build folder (`.lake/build/highlighted/<Module>.json`), as Verso Blueprint does for its
declaration sources. `prepare` runs one `lake build +M:highlighted …` for the modules of the pages'
declarations, with the `lake` the generator was started by (the variable `LAKE`, which `lake exe`
sets); without it nothing is run and the pages show signatures, saying so.

A declaration made in a Lean code block of a document (a Verso document module whose code blocks
declare theorems) is one command of the module's highlighted source together with everything else
in the block, and the block's code there is lines of text. Its code is taken instead from the
block itself, which the document holds highlighted with hovers (`DocCode`, collected from the
document the generator renders), and cut to the declaration's lines; without such a block, the
declaration's lines are cut from the module's command, as text.

Each module file is read only if it is a regular file of at most `maxHighlightedBytes`, and only
for a module name whose components are neither empty nor `.` nor `..` and hold no `/`, so a page
reads nothing outside the build folder.

## Main definitions

* `prepare`, `declCode?`: building and reading the modules' highlighted source
* `DocCode`, `docCodeRef`: the Lean code blocks of the document, which hold the code of the
  declarations made in them
* `plainCode`, `sliceLines`, `takeLines`, `statementPart`, `withoutDocComment`: what a page shows
  of a command
-/

namespace PILeanVerso

open Lean SubVerso.Highlighting SubVerso.Module

/-- The largest highlighted-module file a page reads. -/
def maxHighlightedBytes : Nat := 64 * 1024 * 1024

/-- Whether a module name can name a file of the build folder: every component is a non-empty
string other than `.` and `..`, without `/`, `\` or a NUL. -/
def safeModuleName (m : Name) : Bool :=
  !m.isAnonymous && m.components.all fun c => match c with
    | .str .anonymous s => !s.isEmpty && s != "." && s != ".." &&
        !s.any (fun ch => ch == '/' || ch == '\\' || ch == '\x00')
    | _ => false

/-- The file the `highlighted` facet writes for the module `m` in the workspace at `root`. -/
def highlightedPath (root : System.FilePath) (m : Name) : System.FilePath :=
  (m.components.foldl (init := root / ".lake" / "build" / "highlighted")
    fun p c => p / c.toString (escape := false)).addExtension "json"

/-- The highlighted modules loaded so far (`none`: building or reading it failed). -/
initialize highlightedRef : IO.Ref (Std.HashMap Name (Option SubVerso.Module.Module)) ← IO.mkRef {}

/-- Reads the highlighted module file `p`: a regular file of at most `maxHighlightedBytes`. -/
def readModule (p : System.FilePath) : IO (Except String SubVerso.Module.Module) := do
  try
    let md ← p.symlinkMetadata
    if md.type != .file then return .error s!"{p.fileName.getD ""}: not a regular file"
    if md.byteSize.toNat > maxHighlightedBytes then
      return .error s!"{p.fileName.getD ""}: larger than {maxHighlightedBytes} bytes"
    let text ← IO.FS.readFile p
    match Json.parse text with
    | .error e => return .error s!"invalid JSON: {e}"
    | .ok j => return SubVerso.Module.Module.fromJson? j
  catch e => return .error (toString e)

/-- Builds and loads the highlighted source of the modules `mods` (those not loaded yet) of the
workspace in the working directory. Returns the warnings: why a module has no highlighted source.
Without `LAKE` in the environment nothing is built and every module is left without one. -/
def prepare (mods : Array Name) : IO (Array String) := do
  let loaded ← highlightedRef.get
  let todo := mods.foldl (init := #[]) fun acc m =>
    if loaded.contains m || acc.contains m || !safeModuleName m then acc else acc.push m
  if todo.isEmpty then return #[]
  let some lake ← IO.getEnv "LAKE"
    | highlightedRef.modify fun h => todo.foldl (fun h m => h.insert m none) h
      return #["the highlighted source was not built: LAKE is not set (run the generator with \
        lake exe); the figures' pages show signatures"]
  let out ← IO.Process.output {
    cmd := lake, args := #["build", "--no-ansi"] ++ todo.map (s!"+{·}:highlighted") }
  let mut warnings := #[]
  let failed := out.exitCode != 0
  let root ← IO.currentDir
  let mut h := ← highlightedRef.get
  let mut missing := #[]
  for m in todo do
    match ← readModule (highlightedPath root m) with
    | .ok mod => h := h.insert m (some mod)
    | .error e =>
      if failed then missing := missing.push m else warnings := warnings.push s!"{m}: {e}"
      h := h.insert m none
  highlightedRef.set h
  if failed then
    let names := ", ".intercalate ((missing.extract 0 10).toList.map toString)
    warnings := warnings.push s!"building the highlighted source failed (exit {out.exitCode}); \
      the pages of the figures in {missing.size} modules show signatures: {names}\
      {if missing.size > 10 then ", …" else ""} (`lake build +M:highlighted` says why)"
  return warnings

/-! ### Code blocks of documents -/

/-- A Lean code block of a document (Verso's `lean` blocks, whose block data holds the code
highlighted when the document was elaborated, the file and the code's range in it): the
declarations it makes are shown from it, with their hovers. The module's highlighted source does
not have them: there the whole block is one command, with the source lines of the code as text. -/
structure DocCode where
  /-- The file of the document, as its elaboration named it. -/
  file : System.FilePath
  /-- The line of the file on which the code starts (from 1). -/
  firstLine : Nat
  /-- The line of the file on which the code ends. -/
  lastLine : Nat
  /-- The highlighted code, as JSON (read when a page shows a declaration of the block). -/
  code : Json

/-- The block name of Verso's Lean code blocks. -/
def leanBlockName : Name := `Verso.Genre.Manual.InlineLean.Block.lean

/-- The code block whose block data is `data` (`[code, names, file, range]`, the range in the
positions of the language server protocol, lines from 0); `none` when the data has no file or no
range. -/
def DocCode.ofData? (data : Json) : Option DocCode := do
  let .arr #[code, _, file, range] := data | none
  let file ← (fromJson? file : Except String String).toOption
  let range ← (fromJson? range : Except String Lsp.Range).toOption
  return { file, firstLine := range.start.line + 1, lastLine := range.end.line + 1, code }

/-- Whether the file `f` is the module file `rel` (a path relative to a package's source folder):
its last components are those of `rel`. -/
def fileIs (f : System.FilePath) (rel : String) : Bool :=
  let parts (p : System.FilePath) := p.components.filter (· != ".")
  let r := parts rel
  !r.isEmpty && r.isSuffixOf (parts f)

/-- The Lean code blocks of the document a site's generator renders (`docCodes`), set before the
pages are made. -/
initialize docCodeRef : IO.Ref (Array DocCode) ← IO.mkRef #[]

/-! ### What a page shows of a command -/

/-- The code without proof states, messages and points: the tokens and the text, which is what a
page shows (proof states would multiply its size). -/
partial def plainCode : Highlighted → Array Highlighted
  | .seq hs => hs.flatMap plainCode
  | .span _ h => plainCode h
  | .tactics _ _ _ h => plainCode h
  | .point .. => #[]
  | h@(.text s) => if s.isEmpty then #[] else #[h]
  | h => #[h]

/-- The text of a leaf of `plainCode`'s result. -/
def leafText : Highlighted → String
  | .token t => t.content
  | .text s | .unparsed s => s
  | _ => ""

/-- A source line of a document's code block, which the module's highlighted source holds as one
token of the document's syntax (its hover describes that syntax, not the code), as text. -/
def codeLineAsText : Highlighted → Highlighted
  | .token ⟨.keyword (some `Lean.Doc.Parser.versoCodeLine) _ _, s⟩ => .text s
  | h => h

/-- The leaves `hs` (as `plainCode` gives them) without the white space at their start and end. -/
def trimLeaves (hs : Array Highlighted) : Array Highlighted := Id.run do
  let blank (h : Highlighted) := match h with
    | .text s | .unparsed s => s.all Char.isWhitespace
    | _ => false
  let mut i := 0
  while i < hs.size && blank hs[i]! do i := i + 1
  let mut j := hs.size
  while j > i && blank hs[j - 1]! do j := j - 1
  let mut out : Array Highlighted := hs.extract i j
  if let some (Highlighted.text s) := out[0]? then
    out := out.set! 0 (.text s.trimAsciiStart.toString)
  if let some (Highlighted.text s) := out.back? then
    out := out.pop.push (.text s.trimAsciiEnd.toString)
  return out

/-- The part of the code `hs` (leaves as `plainCode` gives them) on the lines `first` to `last`
of its file, where the code's first character is on line `origin`, without the white space at
its start and end. A token is kept when it starts on one of those lines; text is cut at the
lines' ends. -/
def sliceLines (hs : Array Highlighted) (origin first last : Nat) : Array Highlighted := Id.run do
  let mut out := #[]
  let mut line := origin
  for h in hs do
    match h with
    | .text s | .unparsed s =>
      let parts := s.splitOn "\n"
      let mut kept := ""
      for hi : i in [0:parts.length] do
        let more := i + 1 < parts.length
        if first ≤ line && line ≤ last then
          kept := kept ++ parts[i] ++ (if more then "\n" else "")
        if more then line := line + 1
      if !kept.isEmpty then
        out := out.push (match h with | .unparsed _ => .unparsed kept | _ => .text kept)
    | _ =>
      if first ≤ line && line ≤ last then out := out.push h
      line := line + ((leafText h).splitOn "\n").length - 1
  return trimLeaves out

/-- The line of the first character of the code `hs`, whose first character that is not white
space is on line `start`. -/
def originLine (hs : Array Highlighted) (start : Nat) : Nat :=
  let text := String.join (hs.toList.map leafText)
  let lead := text.takeWhile Char.isWhitespace
  start - ((lead.toString.splitOn "\n").length - 1)

/-- The highlighted code that declares `d`: from the code block of the document that holds its
lines, when there is one (`docCodeRef`); otherwise from its module's highlighted source, if it
was loaded: the command that declares it, or, when that command holds more than the declaration's
lines (a code block of a document module, found by position), those lines, as text. -/
def declCode? (d : CodeDecl) : IO (Option Highlighted) := do
  let known := d.line > 0 && d.endLine ≥ d.line
  if known then
    let blocks ← docCodeRef.get
    if let some c := blocks.find? fun c =>
        fileIs c.file d.file && c.firstLine ≤ d.line && d.endLine ≤ c.lastLine then
      if let .ok (hl : Highlighted) := fromJson? c.code then
        return some (.seq (sliceLines (plainCode hl) c.firstLine d.line d.endLine))
  let some (some mod) := (← highlightedRef.get)[d.module.toName]? | return none
  let pos : Option Lean.Position := if d.line > 0 then some ⟨d.line, d.column⟩ else none
  let some src := mod.findDecl? d.name.toName pos | return none
  if let some (s, e) := src.range then
    if known && src.owner?.isNone && (s.line < d.line || d.endLine < e.line) then
      let leaves := (plainCode src.code).map codeLineAsText
      return some (.seq (sliceLines leaves (originLine leaves s.line) d.line d.endLine))
  return some src.code

/-- The first `n` lines of the code, and whether lines were left out. -/
def takeLines (n : Nat) (hs : Array Highlighted) : Array Highlighted × Bool := Id.run do
  let mut out := #[]
  let mut lines := 0
  for h in hs do
    match h with
    | .text s | .unparsed s =>
      let parts := s.splitOn "\n"
      let room := n - lines
      if parts.length - 1 < room then
        out := out.push h
        lines := lines + (parts.length - 1)
      else
        out := out.push (.text ("\n".intercalate (parts.take room)))
        return (out, true)
    | _ => out := out.push h
  return (out, false)

private def tokenText? : Highlighted → Option String
  | .token t => some t.content
  | _ => none

private def blank : Highlighted → Bool
  | .text s | .unparsed s => s.all Char.isWhitespace
  | _ => false

/-- The code without a leading doc comment and the white space around it. -/
def withoutDocComment (hs : Array Highlighted) : Array Highlighted := Id.run do
  let mut i := 0
  while i < hs.size && blank hs[i]! do i := i + 1
  if let some (.token ⟨.docComment, _⟩) := hs[i]? then
    i := i + 1
    while i < hs.size && blank hs[i]! do i := i + 1
  return hs.extract i hs.size

/-- The statement of a theorem's command: everything before its first `:=` outside brackets,
without the doc comment; `none` if it has no such `:=`. -/
def statementPart (hs : Array Highlighted) : Option (Array Highlighted) := Id.run do
  let hs := withoutDocComment hs
  let opens := ["(", "[", "{", "⦃", "⟨", "⟦"]
  let closes := [")", "]", "}", "⦄", "⟩", "⟧"]
  let mut depth := 0
  for h : i in [0:hs.size] do
    if let some t := tokenText? hs[i] then
      if opens.contains t then depth := depth + 1
      else if closes.contains t then depth := depth - 1
      else if t == ":=" && depth == 0 then
        let stmt := hs.extract 0 i
        -- trailing white space before `:=`
        let stmt := match stmt.back? with
          | some (.text s) => stmt.pop.push (.text s.trimAsciiEnd.toString)
          | _ => stmt
        return some stmt
  return none

end PILeanVerso
