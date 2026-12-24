/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanManual.StoredCode
import PILeanMathlibExport.Examples
import SubVerso.Module.Decl

/-!
# Reading and writing the example code

Lake's facet `highlighted` of SubVerso elaborates a module again and writes each command with the
kinds of its words. `store` takes the declarations of an entry out of these files and makes the
example that `PILeanManual.StoredCode` reads. It keeps the text of each declaration as it is in the
source file. The theorem has its statement only, without the docstring.

The local variables of an example are numbered in the order in which they appear, so a file does not
depend on the internal names of an elaboration.

## Main definitions

* `prepare`: runs the facet for all modules of the entries.
* `store`: the example of an entry.
* `writeAll`, `checkAll`: write the files, or compare them.
-/

namespace PILeanMathlibExport

open Lean SubVerso.Highlighting
open PILeanManual.StoredCode

/-- The folder of `pilean-mathlib`, from the folder of this package. -/
def root : System.FilePath := ".."

/-- The words and the text of highlighted code, without messages and proof states. -/
partial def leaves : Highlighted → Array Token
  | .token t => #[t]
  | .text s | .unparsed s => if s.isEmpty then #[] else #[{ kind := .unknown, content := s }]
  | .seq hs => hs.flatMap leaves
  | .span _ h | .tactics _ _ _ h => leaves h
  | .point .. => #[]

/-- True for white space. -/
private def isSpace (t : Token) : Bool := t.content.all Char.isWhitespace

/-- The words without the white space at the start and at the end. -/
def trimmed (ts : Array Token) : Array Token :=
  let ts := (ts.toList.dropWhile isSpace).reverse.dropWhile isSpace |>.reverse
  match ts.reverse with
  | t :: before => if t.kind matches .unknown then
      (before.reverse ++ [{ t with content := t.content.trimAsciiEnd.toString }]).toArray
    else ts.toArray
  | [] => #[]

/-- The statement of a theorem: the words after the docstring and before the `:=` of its proof. -/
def statement (ts : Array Token) : Option (Array Token) := do
  let ts := (trimmed ts).toList
  let ts := match ts with
    | t :: more => if t.kind matches .docComment then more else ts
    | [] => ts
  let isProof (t : Token) : Bool := t.content == ":=" && match t.kind with
    | .delim (some n) .. | .keyword (some n) .. => n == ``Lean.Parser.Command.declValSimple
    | _ => false
  guard (ts.any isProof)
  return trimmed (ts.takeWhile (!isProof ·)).toArray

/-- Numbers the local variables of the parts, in the order in which they appear. -/
def numberVariables (parts : Array Part) : Array Part := Id.run do
  let mut numbers : Std.HashMap Name Nat := {}
  let mut out := #[]
  for p in parts do
    let mut code := #[]
    for t in p.code do
      match t.kind with
      | .var ⟨n⟩ type _ =>
        let i := numbers.getD n (numbers.size + 1)
        numbers := numbers.insert n i
        code := code.push { t with kind := .var ⟨.mkSimple s!"v{i}"⟩ type none }
      | _ => code := code.push t
    out := out.push { p with code }
  return out

/-- Runs `lake build` for the highlighted code of all modules of the entries. -/
def prepare : IO Unit := do
  let modules := (entries.flatMap (·.modules)).eraseDups
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let child ← IO.Process.spawn
    { cmd := lake, args := #["build"] ++ (modules.map (s!"+{·}:highlighted")).toArray }
  unless (← child.wait) == 0 do throw <| IO.userError "the highlighted code cannot be built"

/-- The highlighted code of the module `m`, which `prepare` has written. -/
def readModule (m : Name) : IO SubVerso.Module.Module := do
  let path := (m.components.foldl (init := (".lake" : System.FilePath) / "build" / "highlighted")
    fun p c => p / c.toString).addExtension "json"
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.ofExcept (SubVerso.Module.Module.fromJson? json)

/-- The example of an entry, from the highlighted code and the source files. -/
def store (e : Entry) : IO Example := do
  let fail {α : Type} (what : String) : IO α := throw <| IO.userError s!"{e.name}: {what}"
  let mut sources := #[]
  let mut files := #[]
  for m in e.modules do
    let some path := sourcePath? m.toString | fail s!"{m} is not a module of pilean-mathlib"
    let bytes ← readFile (root / path) maxSource
    let some text := String.fromUTF8? bytes | fail s!"{path} is not UTF-8"
    sources := sources.push { module := m.toString, sha256 := digest bytes : Source }
    files := files.push (← readModule m, text)
  let declarations := e.objects.map (Role.object, ·) ++ [(.figure, e.figure), (.theorem, e.theorem)]
  let mut parts : Array Part := #[]
  for (role, name) in declarations do
    let some (i, found) := (List.range files.size).findSome? fun i => do
        let found ← files[i]!.1.findDecl? name
        guard (found.owner? == some name)
        return (i, found)
      | fail s!"the modules do not declare {name}"
    let all := leaves found.code
    let some code := if role == .theorem then statement all else some (trimmed all)
      | fail s!"the statement of {name} is not found"
    let text := String.join (code.toList.map (·.content))
    let [before, _] := files[i]!.2.splitOn text
      | fail s!"the source file does not have the text of {name} once"
    let start := before.utf8ByteSize
    parts := parts.push
      { role, name := name.toString, source := i, start, stop := start + text.utf8ByteSize, code }
  let picture (dark : Bool) : IO String :=
    return digest (← readFile (picturePath root e.name dark) maxSource)
  let mathlib ← IO.ofExcept (mathlibCommit (← readFile (root / "lake-manifest.json") maxFile))
  return { name := e.name, mathlib, light := ← picture false, dark := ← picture true, sources,
           parts := numberVariables parts }

/-- Writes the files of all entries and reads each of them as the manual does. -/
def writeAll : IO Unit := do
  prepare
  for e in entries do
    let path := codePath root e.name
    path.parent.forM IO.FS.createDirAll
    IO.FS.writeFile path (← store e).toText
    discard <| load root e.name
    IO.println s!"with-mathlib/examples/code/{e.name}.json"

/-- The problems of the files: a file that is not the code of its entry, a file that the manual does
not read, and a file without an entry. -/
def checkAll : IO (Array String) := do
  prepare
  let mut problems := #[]
  for e in entries do
    try
      let stored ← readFile (codePath root e.name) maxFile
      if stored != (← store e).toText.toUTF8 then
        problems := problems.push s!"{e.name}: the stored code is not the code of the source files"
      discard <| load root e.name
    catch err => problems := problems.push (toString err)
  let folder := root / "examples" / "code"
  if ← folder.pathExists then
    for f in ← folder.readDir do
      unless entries.any fun e => f.fileName == e.name ++ ".json" do
        problems := problems.push s!"{f.fileName}: no entry has this file"
  return problems

end PILeanMathlibExport
