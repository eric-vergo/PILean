/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Lake.DSL.Syntax
import Lake.Toml.Load

/-!
# Code that the manual shows and does not elaborate

A page shows some code that is not an example of the page: the `import` lines at the top of a file,
the lines of a `lakefile.lean` or a `lakefile.toml`, a command of a shell, and a whole file of the
repository. This module finds the kinds of the words in such code when the manual is built:

* `elabFile`: a Lean file. Lean elaborates it, so each name has its kind and its hover.
* `parseLean`: lines of Lean. Lean's own parser reads them, with the syntax of Lake. They are not
  elaborated, so a name has no kind, and the page shows it in the color of the text.
* `parseToml`: lines of a `lakefile.toml`. The parser of Lake reads them.
* `shellPieces`: lines of a shell. A small scanner of this module reads them. It knows the first
  word of a command, options, strings, variables and comments, and no more.

In the first three, a text that the parser refuses is an error. In all four, the pieces put together
are the given text, so a reader copies what the source says; `sameText` checks this.

## Main definitions

* `elabFile`, `parseLean`, `parseToml`, `shellPieces`.
* `Block.leanCode`, `Block.textCode`: the blocks that show the results.
-/

namespace PILeanManual

open Lean Elab
open Verso Doc Elab
open Verso.Genre.Manual
open SubVerso.Highlighting

/-! ### Lean -/

/-- The first error of `msgs`, as text. -/
def firstError? (msgs : MessageLog) : BaseIO (Option String) := do
  let some m := msgs.toList.find? (·.severity matches .error) | return none
  return some s!"line {m.pos.line}: {← m.data.toString}"

/-- Refuses highlighted code that does not have the text `text`. -/
def sameText (hl : Highlighted) (text : String) : Except String Unit :=
  if hl.toString == text then .ok () else .error "the highlighted code does not have this text"

/-- The namespaces that the command `open A B` opens, as they are written; none for another command
and for the other forms of `open`. -/
def openedBy (cmd : Syntax) : Array Name :=
  match cmd with
  | `(command| open $ns:ident*) => ns.map (·.getId)
  | _ => #[]

/-- The code `text`, the lines of a Lean file, as Lean's parser reads it, with the syntax of a
`lakefile.lean` and with the notation of the namespaces that the text opens. -/
def parseLean (text : String) : DocElabM Highlighted := do
  let ictx := Parser.mkInputContext text "<code>"
  let (header, start, headerMsgs) ← Parser.parseHeader ictx
  let mut env := Parser.parserExtension.activateScoped (← getEnv) `Lake.DSL
  let mut stxs : Array Syntax := #[header]
  let mut state := start
  let mut msgs := headerMsgs
  for _ in [0:text.utf8ByteSize + 1] do
    let ctx : Parser.ParserModuleContext :=
      { env, options := {}, openDecls := [.simple `Lake [], .simple `Lake.DSL []] }
    let (cmd, state', msgs') := Parser.parseCommand ictx ctx state msgs
    state := state'
    msgs := msgs'
    stxs := stxs.push cmd
    env := (openedBy cmd).foldl Parser.parserExtension.activateScoped env
    if Parser.isTerminalCommand cmd then break
  if let some e ← firstError? msgs then throwError "Lean's parser refuses this code: {e}"
  let hls ← withTheReader Core.Context ({ · with fileMap := ictx.fileMap }) <|
    highlightMany stxs #[] (stxs.map fun _ => none) (includeUnparsed := true)
      (startPos? := some 0) (endPos? := some text.rawEndPos)
  let hl := hls.foldl (· ++ ·) .empty
  ofExcept (sameText hl text)
  return hl

/-- The Lean file `text`, elaborated in the environment of the page, which must have the modules
that the file imports. The environment of the page does not change. -/
def elabFile (text : String) : DocElabM Highlighted := do
  let ictx := Parser.mkInputContext text "<file>"
  let (header, start, headerMsgs) ← Parser.parseHeader ictx
  let env ← getEnv
  for i in headerToImports header do
    if (env.getModuleIdx? i.module).isNone then
      throwError "the file imports {i.module}, which this page does not import"
  let scope : Command.Scope :=
    { header := "", opts := pp.tagAppFns.set (Elab.async.set {} false) true, isPublic := true }
  let commandState : Command.State :=
    { env, messages := headerMsgs, scopes := [scope], maxRecDepth := defaultMaxRecDepth }
  let ctx : Frontend.Context := { inputCtx := ictx }
  let state ← IO.mkRef { commandState, parserState := start, cmdPos := start.pos }
  let result ← SubVerso.Compat.Frontend.processCommands header ctx state
  if let some e ← firstError? (← state.get).commandState.messages then
    throwError "the file has an error: {e}"
  let result := result.updateLeading text
  let hls ← (Frontend.runCommandElabM <| Command.liftTermElabM <|
    highlightFrontendResult result) ctx state
  let hl := hls.foldl (· ++ ·) .empty
  ofExcept (sameText hl text)
  return hl

open Verso.Output.Html in
/- Lean code with its hovers that is not an example of the page: its names are not in the index of
the examples, and they are not targets of links. -/
block_extension Block.leanCode (code : Highlighted) via withHighlighting where
  data := ToJson.toJson code
  traverse _ _ _ := pure none
  toTeX := some fun _ _ _ data _ => do
    match (fromJson? data : Except String Highlighted) with
    | .ok hl => hl.toTeX (g := Genre.Manual)
    | .error e => reportError s!"Lean code that cannot be read: {e}"; pure .empty
  toHtml := some fun _ _ _ data _ => do
    match (fromJson? data : Except String Highlighted) with
    | .ok hl =>
      withReader (fun c => { c with codeOptions.definitionsAsTargets := false }) <|
        hl.blockHtml (g := Genre.Manual) "manual"
    | .error e => reportError s!"Lean code that cannot be read: {e}"; pure .empty

/-! ### Other text -/

/-- A piece of a text with the class of its color, or without a class. -/
abbrev Piece := Option String × String

/-- The class of a leaf of the syntax tree of TOML below the nodes of the kinds `above`. -/
private def tomlClass (above : List Name) (text : String) : Option String :=
  if above.any fun k => [``Lake.Toml.basicString, ``Lake.Toml.literalString,
      ``Lake.Toml.mlBasicString, ``Lake.Toml.mlLiteralString].contains k then some "string"
  else if above.any fun k => [``Lake.Toml.stdTable, ``Lake.Toml.arrayTable].contains k then
    if above.contains ``Lake.Toml.unquotedKey then some "keyword" else none
  else if above.contains ``Lake.Toml.unquotedKey then some "const"
  else if text == "true" || text == "false" then some "keyword"
  else if (text.front.isDigit || text.front == '+' || text.front == '-') then some "number"
  else none

/-- The leaves of a syntax tree with their ranges and their classes, in order. -/
private partial def tomlLeaves (above : List Name) (acc : Array (Option String × Syntax.Range)) :
    Syntax → Array (Option String × Syntax.Range)
  | .node _ kind args => args.foldl (tomlLeaves (kind :: above)) acc
  | stx@(.atom _ s) | stx@(.ident _ _ (.str _ s) _) =>
    match stx.getRange? with
    | some r => if r.start < r.stop then acc.push (tomlClass above s, r) else acc
    | none => acc
  | _ => acc

/-- The text between two words of TOML: white space, separators and comments. -/
private def tomlGap (text : String) : Array Piece := Id.run do
  let mut out := #[]
  let lines := text.splitOn "\n"
  for h : i in [0:lines.length] do
    let line := lines[i]
    let plain := (line.takeWhile (· != '#')).toString
    let comment := (line.drop plain.length).toString
    let stop := if i + 1 < lines.length then "\n" else ""
    if comment.isEmpty then out := out.push (none, plain ++ stop)
    else out := out ++ #[(none, plain), (some "comment", comment), (none, stop)]
  return out.filter (!·.2.isEmpty)

/-- The lines `text` of a `lakefile.toml`, as Lake's parser reads them. -/
def parseToml (text : String) : IO (Array Piece) := do
  let ictx := Parser.mkInputContext text "lakefile.toml"
  let env ← mkEmptyEnvironment
  let s := Lake.Toml.toml.fn.run ictx { env, options := {} } {} (Parser.mkParserState text)
  if s.hasError || !ictx.atEnd s.pos then
    let line := (ictx.fileMap.toPosition s.pos).line
    throw <| IO.userError s!"Lake's parser refuses this TOML, line {line}: {s.errorMsg.getD {}}"
  let part (a b : String.Pos.Raw) : String := String.Pos.Raw.extract text a b
  let mut out := #[]
  let mut pos : String.Pos.Raw := 0
  for (cls, r) in tomlLeaves [] #[] s.stxStack.back do
    out := (out ++ tomlGap (part pos r.start)).push (cls, part r.start r.stop)
    pos := r.stop
  return out ++ tomlGap (part pos text.rawEndPos)

/-- True for a character of a word of a shell. -/
private def shellWord (c : Char) : Bool :=
  !c.isWhitespace && !['"', '\'', '|', '&', ';', '(', ')', '[', ']', '$', '#'].contains c

/-- The text `text` of a shell as pieces: the first word of a command is a `keyword`, an option is a
`const`, and strings, variables and comments have their own classes. A line that starts with white
space goes on with the command before it. -/
def shellPieces (text : String) : Array Piece := Id.run do
  let cs := text.toList.toArray
  let mut out : Array Piece := #[]
  let mut i := 0
  let mut first := true
  for _ in [0:cs.size] do
    let some c := cs[i]? | break
    let run (p : Char → Bool) (start : Nat) : Nat := Id.run do
      let mut j := start
      while j < cs.size && p cs[j]! do j := j + 1
      return j
    let lineStart := i == 0 || cs[i - 1]? == some '\n'
    if lineStart then first := !(c == ' ' || c == '\t')
    let gap := i == 0 || (cs[i - 1]?.any fun d => d.isWhitespace || d == '[' || d == '(')
    let (cls, stop) : Option String × Nat :=
      if c == '#' && gap then (some "comment", run (· != '\n') i)
      else if c == '"' || c == '\'' then (some "string", min cs.size (run (· != c) (i + 1) + 1))
      else if c == '$' && (cs[i + 1]?.any fun d => d.isAlpha || d == '_') then
        (some "var", run (fun d => d.isAlphanum || d == '_') (i + 1))
      else if shellWord c then
        let stop := run shellWord i
        (if first then some "keyword" else if c == '-' && gap then some "const" else none, stop)
      else (none, i + 1)
    if cls.isSome && cls != some "comment" || shellWord c then first := false
    if ['|', '&', ';'].contains c then first := true
    let piece := String.ofList (cs.extract i stop).toList
    match cls, out.back? with
    | none, some (none, s) => out := out.pop.push (none, s ++ piece)
    | _, _ => out := out.push (cls, piece)
    i := stop
  return out

open Verso.Output (Html) in
/- A text as a block of code; `pieces` has the classes of the colors. The `pre` element has no
class, so it looks like a code block without a language. -/
block_extension Block.textCode (language : String) (pieces : Array Piece) where
  data := ToJson.toJson (language, pieces)
  traverse _ _ _ := pure none
  toTeX := some fun _ _ _ data _ => do
    match (fromJson? data : Except String (String × Array Piece)) with
    | .ok (_, pieces) =>
      pure (.seq #[.raw "\\begin{verbatim}\n", .raw (String.join (pieces.toList.map (·.2))),
        .raw "\n\\end{verbatim}\n"])
    | .error e => reportError s!"a code block that cannot be read: {e}"; pure .empty
  toHtml := some fun _ _ _ data _ => do
    match (fromJson? data : Except String (String × Array Piece)) with
    | .ok (language, pieces) =>
      let words := pieces.map fun (cls, s) => match cls with
        | some c => Html.element "span" #[("class", c)] (.text s)
        | none => .text s
      pure <| .element "pre" #[] <|
        .element "code" #[("class", s!"manual-text language-{language}")] (.seq words)
    | .error e => reportError s!"a code block that cannot be read: {e}"; pure .empty

end PILeanManual
