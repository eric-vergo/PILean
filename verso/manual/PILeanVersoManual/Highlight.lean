/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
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
for a module name whose components are neither empty nor `.` nor `..` and hold no `/`. The source
comes from the module search path. Each declaration must match its recorded SHA-256 digest.

## Main definitions

* `prepare`, `declCode?`: building and reading the modules' highlighted source
* `DocCode`, `docCodeRef`: the Lean code blocks of the document, which hold the code of the
  declarations made in them
* `plainCode`, `sliceLines`, `takeLines`, `statementPart`, `withoutDocComment`: what a page shows
  of a command
-/

namespace PILeanVerso

open Lean SubVerso.Highlighting SubVerso.Module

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

/-- Source files of this generation only, used for comparison with Lean's ranges. -/
initialize sourcesRef : IO.Ref (Std.HashMap Name FileMap) ← IO.mkRef {}

/-- Build and read the modules of this generation. A failed build confirms no files, even
when the output directory contains valid JSON. -/
def prepare (mods : Array Name) : IO (Array String) := do
  highlightedRef.set {}
  sourcesRef.set {}
  let todo := mods.foldl (init := #[]) fun acc m =>
    if acc.contains m || !safeModuleName m then acc else acc.push m
  if todo.isEmpty then return #[]
  let some lake ← IO.getEnv "LAKE"
    | return #["LAKE is not set. Run the generator with lake exe for highlighted source."]
  try
    let out ← IO.Process.output {
      cmd := lake, args := #["build", "--no-ansi"] ++ todo.map (s!"+{·}:highlighted") }
    if out.exitCode != 0 then
      return #[s!"building the highlighted source failed (exit {out.exitCode})"]
    let root ← IO.currentDir
    let mut warnings := #[]
    let mut modules := ← highlightedRef.get
    let mut sources := ← sourcesRef.get
    for m in todo do
      let some fm ← moduleSource? m
        | warnings := warnings.push s!"{m}: source file unavailable"
          continue
      match ← readModule (highlightedPath root m) with
      | .ok mod =>
        modules := modules.insert m (some mod)
        sources := sources.insert m fm
      | .error e => warnings := warnings.push s!"{m}: {e}"
    highlightedRef.set modules
    sourcesRef.set sources
    return warnings
  catch e => return #[s!"could not prepare highlighted source: {e}"]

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

/-- Check the entire selected text, including the first and last columns. -/
def matchesSource (hs : Array Highlighted) (source : String) : Bool :=
  (String.join (hs.toList.map leafText)).trimAscii == source.trimAscii

/-- The code from the document's block, only when it agrees with the declaration's source. -/
def blockCode? (blocks : Array DocCode) (d : CodeDecl) (source : String) : Option Highlighted := do
  let c ← blocks.find? fun c =>
    fileIs c.file d.file && c.firstLine ≤ d.line && d.endLine ≤ c.lastLine
  let hl : Highlighted ← (fromJson? c.code).toOption
  let hs := sliceLines (plainCode hl) c.firstLine d.line d.endLine
  guard (matchesSource hs source)
  return .seq hs

/-- The declaration from this build only. Both the module item and any document block used
for hovers must match the exact source recorded at elaboration. A position at the exclusive
end of a command does not belong to that command. -/
def declCode? (d : CodeDecl) : IO (Option Highlighted) := do
  let m := d.module.toName
  let some (some mod) := (← highlightedRef.get)[m]? | return none
  let some fm := (← sourcesRef.get)[m]? | return none
  if d.sourceHash.isEmpty || d.digest fm != d.sourceHash then return none
  let source := d.source fm
  let some src := mod.findDecl? d.name.toName (some ⟨d.line, d.column⟩) | return none
  if let some matched := src.owner? then
    if matched != d.name.toName then return none
  else if !src.defines.isEmpty then return none
  let some (s, e) := src.range | return none
  if s.line > d.line || (s.line == d.line && s.column > d.column) ||
      e.line < d.endLine || (e.line == d.endLine && e.column < d.endColumn) then
    return none
  let leaves := plainCode src.code
  let hs := if matchesSource leaves source then leaves else
    sliceLines (leaves.map codeLineAsText) (originLine leaves s.line) d.line d.endLine
  unless matchesSource hs source do return none
  if let some block := blockCode? (← docCodeRef.get) d source then return some block
  return some (.seq hs)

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

/-- Extract a theorem statement from a highlighted command when SubVerso identifies one
declaration value. A plain assignment token carries no evidence of a proof boundary.
Figure pages use `statementAtRange` with the complete declaration's parsed range. -/
def statementPart (hs : Array Highlighted) : Option (Array Highlighted) := do
  let hs := withoutDocComment hs
  let mut boundary := none
  let mut theoremSeen := false
  for h : i in [:hs.size] do
    match hs[i] with
    | .token ⟨.keyword (some `Lean.Parser.Command.theorem) _ _, "theorem"⟩ =>
      guard (!theoremSeen)
      theoremSeen := true
    | .token ⟨.delim (some `Lean.Parser.Command.declValSimple) _ _, ":="⟩
    | .token ⟨.keyword (some `Lean.Parser.Command.declValSimple) _ _, ":="⟩ =>
      guard (theoremSeen && boundary.isNone)
      boundary := some i
    | _ => pure ()
  let i ← boundary
  guard (!(trimLeaves (hs.extract (i + 1))).isEmpty)
  return trimLeaves (hs.extract 0 i)

/-- Restrict the leaves of an exact source match to Lean's theorem header. Byte offsets
are relative to the declaration, excluding surrounding whitespace. When a boundary falls
inside a leaf, retain the exact source fragment as plain text. Reject stale ranges. -/
def statementAtRange (hs : Array Highlighted) (header? : Option (Nat × Nat × String)) :
    Option (Array Highlighted) := do
  let (start, stop, digest) ← header?
  let source := String.join (hs.toList.map leafText)
  let lead := source.utf8ByteSize - source.trimAsciiStart.toString.utf8ByteSize
  guard (start < stop && stop ≤ source.trimAscii.toString.utf8ByteSize)
  let mut out := #[]
  let mut pos := 0
  for h in hs do
    let s := leafText h
    let next := pos + s.utf8ByteSize
    if next > start + lead && pos < stop + lead then
      if start + lead ≤ pos && next ≤ stop + lead then
        out := out.push h
      else
        let bytes := s.toUTF8.extract (start + lead - pos) (min next (stop + lead) - pos)
        out := out.push (.text (← String.fromUTF8? bytes))
    pos := next
  let text := String.join (out.toList.map leafText)
  guard (!text.trimAscii.isEmpty && PILean.Sha256.hex (PILean.Sha256.hashString text) == digest)
  return out

end PILeanVerso
