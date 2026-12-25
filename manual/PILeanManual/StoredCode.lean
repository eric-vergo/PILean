/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Svg.Inert
import PILean.Trust.Json
import PILean.Trust.Sha256
import Std.Data.HashMap
import SubVerso.Highlighting

/-!
# Code of `pilean-mathlib` in a file

The manual shows examples whose theorems need Mathlib, and it does not build Mathlib. So the program
`pilean-mathlib-export` (`with-mathlib/export`) writes the code of each example into a file, with
the kinds of its words, and the manual reads this file. An example has some objects, one figure that
draws them, and one theorem about the figure. The file `with-mathlib/examples/code/NAME.json` holds:

* the name of the example, which is also the name of its pictures `with-mathlib/examples/NAME.svg`
  and `NAME-dark.svg`, with the SHA-256 of the two pictures
* the commit of Mathlib
* the source files, each by its module, with its SHA-256
* the parts of the example, each with its range in its source file
* the different words of the parts, each with its kind and the text of its hover.

A file is untrusted input. `load` reads it with the bounded reader `PILean.Trust.Json`, builds each
path itself from names that it checks, and stops at the first problem. It accepts an example only if

* the source files, the pictures and the commit of Mathlib in `with-mathlib/` are those of the file
* the text of each part is the text of its range in its source file, and declares the name of the
  part
* the statement of the theorem ends where its proof starts, and the source file links the figure to
  the theorem with `figure_links`
* the pictures run no script and load nothing (`PILean.Svg.isInert`).

Thus a file can only be wrong about the kinds and the hovers of the words. The reader has no
docstrings and no nested data for a hover, so the hover is plain text.

`load` does not run Lean. That the theorem is proved is checked by the build of `pilean-mathlib`.
That the kinds and the hovers are those that Lean gives is checked by `lake test` in
`with-mathlib/`, which writes the files again and compares them.

## Main definitions

* `Role`, `Part`, `Example`: an example.
* `load`: reads and checks the file of an example.
* `toText`: the text of the file of an example.
-/

namespace PILeanManual.StoredCode

open SubVerso.Highlighting
open PILean (Sha256.hex Sha256.hash)
open PILean.Trust (Json)

/-- The mark of the form of a file. -/
def format : String := "pilean-stored-code-1"

/-- The largest file of an example that is read, in bytes. -/
def maxFile : Nat := 2 * 1024 * 1024

/-- The largest source file or picture that is read, in bytes. -/
def maxSource : Nat := 8 * 1024 * 1024

/-- What a part of an example is. -/
inductive Role where
  /-- A mathematical object, or a definition that the object needs. -/
  | object
  /-- The figure that draws the object. -/
  | figure
  /-- The statement of the theorem about the figure, without its docstring and its proof. -/
  | theorem
deriving Repr, BEq, Inhabited

/-- The word for a role in a file. -/
def Role.word : Role → String
  | .object => "object"
  | .figure => "figure"
  | .theorem => "theorem"

/-- The role of a word. -/
def Role.ofWord? (s : String) : Option Role :=
  [Role.object, .figure, .theorem].find? (·.word == s)

/-- A source file: a module of `pilean-mathlib` and the SHA-256 of its file. -/
structure Source where
  /-- The module. -/
  module : String
  /-- The SHA-256 of the file, in lowercase hexadecimal digits. -/
  sha256 : String
deriving Repr, BEq, Inhabited

/-- A declaration, or the statement of a theorem. -/
structure Part where
  /-- What the part is. -/
  role : Role
  /-- The full name of the declaration. -/
  name : String
  /-- The index of the source file. -/
  source : Nat
  /-- The first byte of the part in the source file. -/
  start : Nat
  /-- The byte after the part. -/
  stop : Nat
  /-- The words and the text between them. -/
  code : Array Token
deriving Inhabited

/-- An example. -/
structure Example where
  /-- The name of the example, of its file and of its pictures. -/
  name : String
  /-- The commit of Mathlib. -/
  mathlib : String
  /-- The SHA-256 of the light picture. -/
  light : String
  /-- The SHA-256 of the dark picture. -/
  dark : String
  /-- The source files. -/
  sources : Array Source
  /-- The parts, in the order in which a page shows them. -/
  parts : Array Part
deriving Inhabited

/-- The text of a part. -/
def Part.text (p : Part) : String := String.join (p.code.toList.map (·.content))

/-- The code of a part, with its hovers. White space is text. -/
def Part.highlighted (p : Part) : Highlighted :=
  .seq <| p.code.map fun t =>
    if t.kind matches .unknown && t.content.all Char.isWhitespace then .text t.content
    else .token t

/-! ### Words -/

/-- The fields of a word: the word for its kind, its text, and then its name and its hover if they
are not empty. A kind that has no color and no hover on a page is `text`. -/
def fields (t : Token) : Array String :=
  let row (kind : String) (more : List String := []) : Array String :=
    #[kind, t.content] ++ ((more.reverse.dropWhile (·.isEmpty)).reverse).toArray
  match t.kind with
  | .keyword .. => row "keyword"
  | .delim .. => row "delim"
  | .operator .. => row "operator"
  | .bracket .. => row "bracket"
  | .separator .. => row "separator"
  | .const n sig .. => row "const" [n.toString, sig]
  | .anonCtor n sig .. => row "constructor" [n.toString, sig]
  | .var n type _ => row "var" [n.name.toString, type]
  | .wildcard type _ => row "wildcard" ["", type]
  | .withType type => row "typed" ["", type]
  | .num type _ => row "number" ["", type.getD ""]
  | .str _ interpolated => row (if interpolated then "interpolated" else "string")
  | .char _ => row "char"
  | .sort _ => row "sort"
  | .docComment => row "doc"
  | .lineComment | .blockComment | .commentDelim => row "comment"
  | .moduleName _ => row "module"
  | .option .. | .levelVar _ | .levelOp _ | .levelConst _ | .unknown => row "text"

/-- The word with the given fields, the inverse of `fields` on what `fields` writes. -/
def token? (row : Array String) : Option Token := do
  guard (2 ≤ row.size && row.size ≤ 4)
  let content := row[1]!
  let name := row.getD 2 ""
  let hover := row.getD 3 ""
  let kind : Token.Kind ← match row[0]! with
    | "keyword" => some (.keyword none none none)
    | "delim" => some (.delim none none none)
    | "operator" => some (.operator none none none)
    | "bracket" => some (.bracket none none none)
    | "separator" => some (.separator none none none)
    | "const" => some (.const name.toName hover none false none)
    | "constructor" => some (.anonCtor name.toName hover none none)
    | "var" => some (.var ⟨name.toName⟩ hover none)
    | "wildcard" => some (.wildcard hover none)
    | "typed" => some (.withType hover)
    | "number" => some (.num (if hover.isEmpty then none else some hover) none)
    | "interpolated" => some (.str none true)
    | "string" => some (.str none false)
    | "char" => some (.char ' ')
    | "sort" => some (.sort none)
    | "doc" => some .docComment
    | "comment" => some .lineComment
    | "module" => some (.moduleName content.toName)
    | "text" => some .unknown
    | _ => none
  return { kind, content }

/-! ### Names and paths -/

/-- True for a name of an example: lowercase letters, digits and single hyphens between them. -/
def isExampleName (s : String) : Bool :=
  s.length ≤ 100 && (s.splitOn "-").all fun w =>
    !w.isEmpty && w.all fun c => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

/-- True for `n` lowercase hexadecimal digits. -/
def isHex (n : Nat) (s : String) : Bool :=
  s.length == n && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- The file of a module of `pilean-mathlib`, as its path from the folder `with-mathlib`; `none` for
any other name. -/
def sourcePath? (module : String) : Option String := do
  let parts := module.splitOn "."
  guard (parts.head? == some "PILeanMathlib" && module.length ≤ 200)
  guard <| parts.all fun p => !p.isEmpty && p.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'
  return "/".intercalate parts ++ ".lean"

/-- The file of the code of an example, below the folder `with-mathlib`. -/
def codePath (root : System.FilePath) (name : String) : System.FilePath :=
  root / "examples" / "code" / (name ++ ".json")

/-- The picture of an example in the light or the dark theme, below the folder `with-mathlib`. -/
def picturePath (root : System.FilePath) (name : String) (dark : Bool) : System.FilePath :=
  root / "examples" / (name ++ (if dark then "-dark.svg" else ".svg"))

/-- Reads a regular file of at most `limit` bytes. A symbolic link is refused. -/
def readFile (path : System.FilePath) (limit : Nat) : IO ByteArray := do
  let data ← path.symlinkMetadata
  if data.type != .file then throw <| IO.userError s!"{path} is not a regular file"
  if data.byteSize.toNat > limit then
    throw <| IO.userError s!"{path} is larger than {limit} bytes"
  let bytes ← IO.FS.readBinFile path
  if bytes.size > limit then throw <| IO.userError s!"{path} is larger than {limit} bytes"
  return bytes

/-- The SHA-256 of some bytes, in lowercase hexadecimal digits. -/
def digest (bytes : ByteArray) : String := Sha256.hex (Sha256.hash bytes)

/-- The commit of Mathlib in the bytes of the `lake-manifest.json` of `pilean-mathlib`. -/
def mathlibCommit (manifest : ByteArray) : Except String String := do
  let json ← Json.parse manifest
  let some (.arr packages) := json.get? "packages" | throw "the manifest has no packages"
  let some mathlib := packages.find? (fun p => p.get? "name" matches some (.str "mathlib"))
    | throw "the manifest has no Mathlib"
  let some (.str rev) := mathlib.get? "rev" | throw "the manifest has no commit of Mathlib"
  unless isHex 40 rev do throw "the manifest has no commit of Mathlib"
  return rev

/-! ### The text of a file -/

/-- The text of the file of an example. Each source file, each part and each word has
its own line. -/
def Example.toText (e : Example) : String := Id.run do
  let quote (s : String) : String := "\"" ++ Json.escape s ++ "\""
  let mut words : Array String := #[]
  let mut index : Std.HashMap String Nat := {}
  let mut parts : Array String := #[]
  for p in e.parts do
    let mut code : Array Nat := #[]
    for t in p.code do
      let word := "[" ++ ", ".intercalate ((fields t).map quote).toList ++ "]"
      unless index.contains word do
        index := index.insert word words.size
        words := words.push word
      code := code.push (index.getD word 0)
    parts := parts.push <| s!"\{\"role\": {quote p.role.word}, \"name\": {quote p.name}, " ++
      s!"\"source\": {p.source}, \"start\": {p.start}, \"stop\": {p.stop},\n   \"code\": " ++
      s!"{code.toList}}"
  let sources := e.sources.map fun s =>
    s!"\{\"module\": {quote s.module}, \"sha256\": {quote s.sha256}}"
  let list (rows : Array String) : String := "[\n  " ++ ",\n  ".intercalate rows.toList ++ "]"
  return s!"\{\"format\": {quote format},\n \"name\": {quote e.name},\n" ++
    s!" \"mathlib\": {quote e.mathlib},\n" ++
    s!" \"light\": {quote e.light},\n \"dark\": {quote e.dark},\n" ++
    s!" \"sources\": {list sources},\n \"parts\": {list parts},\n \"words\": {list words}}\n"

/-! ### The checks -/

/-- True if `text` has a line of code that declares `name` with one of the words of the role. -/
def declares (role : Role) (name text : String) : Bool :=
  let keywords := match role with
    | .theorem => ["theorem", "lemma"]
    | .figure => ["def"]
    | .object => ["def", "abbrev", "instance", "structure", "inductive"]
  (text.splitOn "\n").any fun line =>
    let words := (line.splitOn " ").dropWhile fun w =>
      ["noncomputable", "protected"].contains w || w.startsWith "@["
    match words with
    | keyword :: word :: _ =>
      keywords.contains keyword && !word.isEmpty && (word == name || name.endsWith ("." ++ word))
    | _ => false

/-- True if the source `text` has a line `figure_links FIGURE THEOREM` for the two names. The line can
end with a clause `trusting` that names Mathlib and Batteries. -/
def links (figure theorem' text : String) : Bool :=
  let last (s : String) : String := (s.splitOn ".").getLast?.getD ""
  let line := s!"figure_links {last figure} {last theorem'}"
  let clauses := ["", " trusting Mathlib", " trusting Mathlib, Batteries"]
  (text.splitOn "\n").any fun l => clauses.any fun c => l == line ++ c

/-- Checks the parts of `e` against the texts `sources` of its source files, and that `e` has an
object, one figure and one theorem, in this order. -/
def Example.check (e : Example) (sources : Array ByteArray) : Except String Unit := do
  for p in e.parts do
    let some bytes := sources[p.source]? | throw s!"{p.name} has no source file"
    unless p.start < p.stop && p.stop ≤ bytes.size do throw s!"{p.name} has a wrong range"
    unless bytes.extract p.start p.stop == p.text.toUTF8 do
      throw s!"the text of {p.name} is not the text in its source file"
    unless declares p.role p.name p.text do throw s!"the text of {p.name} does not declare it"
    if p.role == .theorem then
      let some rest := String.fromUTF8? (bytes.extract p.stop bytes.size)
        | throw s!"{p.name} has a wrong range"
      unless rest.trimAsciiStart.startsWith ":=" do
        throw s!"the statement of {p.name} does not end at its proof"
  let roles := (e.parts.map (·.role)).toList
  unless roles.head? == some .object &&
      roles.dropWhile (· == .object) == [.figure, .theorem] do
    throw "an example has its objects, then one figure and then one theorem"
  let some figure := e.parts.find? (·.role == .figure) | throw "the example has no figure"
  let some theorem' := e.parts.find? (·.role == .theorem) | throw "the example has no theorem"
  let some text := sources[theorem'.source]? >>= (String.fromUTF8? ·)
    | throw s!"{theorem'.name} has no source file"
  unless links figure.name theorem'.name text do
    throw s!"the source file does not link {figure.name} to {theorem'.name} with `figure_links`"

/-- The member `key` of an object, which must be a string. -/
private def string (json : Json) (key : String) : Except String String :=
  match json.get? key with
  | some (.str s) => .ok s
  | _ => .error s!"there is no text \"{key}\""

/-- The member `key` of an object, which must be a number. -/
private def number (json : Json) (key : String) : Except String Nat :=
  match json.get? key with
  | some (.num n) => .ok n
  | _ => .error s!"there is no number \"{key}\""

/-- The member `key` of an object, which must be an array. -/
private def array (json : Json) (key : String) : Except String (Array Json) :=
  match json.get? key with
  | some (.arr xs) => .ok xs
  | _ => .error s!"there is no list \"{key}\""

/-- Reads the bytes of the file of the example `name`. The result is not checked against the source
files and the pictures. -/
def parse (name : String) (bytes : ByteArray) : Except String Example := do
  let json ← Json.parse bytes
  unless (← string json "format") == format do throw s!"the format is not {format}"
  unless (← string json "name") == name do throw "the file is for an example of another name"
  let words ← (← array json "words").mapM fun row => do
    let .arr xs := row | throw "a word is not a list"
    let xs ← xs.mapM fun | .str s => pure s | _ => throw "a word has a field that is not text"
    let some t := token? xs | throw s!"an unknown kind of word: {xs[0]?.getD ""}"
    pure t
  let sources ← (← array json "sources").mapM fun s =>
    return { module := ← string s "module", sha256 := ← string s "sha256" : Source }
  let parts ← (← array json "parts").mapM fun p => do
    let some role := Role.ofWord? (← string p "role") | throw "a part has an unknown role"
    let code ← (← array p "code").mapM fun
      | .num i => match words[i]? with
        | some t => pure t
        | none => throw "a part has a word that is not in the list"
      | _ => throw "a part has a word that is not a number"
    return { role, name := ← string p "name", source := ← number p "source",
             start := ← number p "start", stop := ← number p "stop", code : Part }
  if parts.size > 20 then throw "the example has more than 20 parts"
  return { name, mathlib := ← string json "mathlib", light := ← string json "light",
           dark := ← string json "dark", sources, parts }

/-- An example with the bytes of its two pictures. -/
structure Loaded where
  /-- The example. -/
  code : Example
  /-- The light picture. -/
  light : ByteArray
  /-- The dark picture. -/
  dark : ByteArray

/-- Reads the example `name` below the folder `root` (`with-mathlib`) and checks it against the
source files, the pictures and the commit of Mathlib there. See the module docstring. -/
def load (root : System.FilePath) (name : String) : IO Loaded := do
  unless isExampleName name do throw <| IO.userError s!"{name.quote} is not a name of an example"
  let fail {α : Type} (what : String) : IO α := throw <| IO.userError <|
    s!"the stored code of {name}: {what}. Run `lake exe pilean-mathlib-export` in " ++
    "`with-mathlib/export` after a change of the example"
  let get {α : Type} : Except String α → IO α
    | .ok a => pure a
    | .error e => fail e
  let e ← get (parse name (← readFile (codePath root name) maxFile))
  let commit ← get (mathlibCommit (← readFile (root / "lake-manifest.json") maxFile))
  unless e.mathlib == commit do fail "it was written for another commit of Mathlib"
  let mut sources := #[]
  for s in e.sources do
    let some path := sourcePath? s.module | fail "a source file is not a module of pilean-mathlib"
    let bytes ← readFile (root / path) maxSource
    unless digest bytes == s.sha256 do fail s!"the file {path} has changed"
    sources := sources.push bytes
  get (e.check sources)
  let picture (dark : Bool) (sha256 : String) : IO ByteArray := do
    let bytes ← readFile (picturePath root name dark) maxSource
    unless digest bytes == sha256 do fail "a picture has changed"
    unless (String.fromUTF8? bytes).any PILean.Svg.isInert do
      fail "a picture has a script or loads something"
    return bytes
  return { code := e, light := ← picture false e.light, dark := ← picture true e.dark }

end PILeanManual.StoredCode
