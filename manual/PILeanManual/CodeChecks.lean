/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanManual.CodeColors
import PILeanManual.MathlibExample
import PILeanManual.Meta

/-!
# The checks of the colors and of the stored code

`lake test` runs `codeChecks`:

* the colors of code have enough contrast, and a palette with a pale color is reported
* the pieces of a `lakefile.toml` and of a shell have the right classes
* the manual reads each file in `with-mathlib/examples/code/`, and writes it again byte for byte
* a changed copy of the files of an example is refused, with the right message: `changes` lists the
  changes. A copy without a change is read.
-/

namespace PILeanManual

open StoredCode (Example Part codePath digest load picturePath)

/-- The pieces as text, with the class of each piece that has one. -/
private def marked (pieces : Array Piece) : String :=
  String.join <| pieces.toList.map fun
    | (some c, s) => s!"<{c}:{s}>"
    | (none, s) => s

/-- A change of a copy of the files of an example: what it is, how it is made below the folder of
the copy, and a part of the message of the refusal. -/
structure Change where
  /-- What the change is. -/
  what : String
  /-- Makes the change in a copy with the given folder and example. -/
  make : System.FilePath → Example → IO Unit
  /-- A part of the message. -/
  message : String

/-- Writes the file of the example `e` below `root`. -/
private def write (root : System.FilePath) (e : Example) : IO Unit :=
  IO.FS.writeFile (codePath root e.name) e.toText

/-- Changes the text of the file of the example `e` below `root`; the text must change. -/
private def edit (a b : String) (root : System.FilePath) (e : Example) : IO Unit := do
  let changed := e.toText.replace a b
  if changed == e.toText then throw <| IO.userError s!"the file has no text {a}"
  IO.FS.writeFile (codePath root e.name) changed

/-- Changes the part of the role `role`. -/
private def editPart (role : StoredCode.Role) (f : Part → Part) (root : System.FilePath)
    (e : Example) : IO Unit :=
  write root { e with parts := e.parts.map fun p => if p.role == role then f p else p }

/-- Changes a source file of the example with `f` and records its new SHA-256. -/
private def editSource (i : Nat) (f : String → String) (root : System.FilePath) (e : Example) :
    IO Unit := do
  let some path := (e.sources[i]?).bind (StoredCode.sourcePath? ·.module)
    | throw <| IO.userError "the example has no such source file"
  let text := f (← IO.FS.readFile (root / path))
  IO.FS.writeFile (root / path) text
  write root { e with sources := e.sources.modify i fun s =>
    { s with sha256 := digest text.toUTF8 } }

/-- The changes of an example that the manual must refuse. -/
def changes : List Change := [
  { what := "a source file with one more line"
    make := fun root e => do
      let path := root / (StoredCode.sourcePath? e.sources[0]!.module).get!
      IO.FS.writeFile path ((← IO.FS.readFile path) ++ "\n")
    message := "has changed" },
  { what := "another commit of Mathlib"
    make := fun root e => write root { e with mathlib := "".pushn '0' 40 }
    message := "another commit of Mathlib" },
  { what := "another word in the code"
    make := edit "[\"keyword\", \"theorem\"]" "[\"keyword\", \"axiom\"]"
    message := "is not the text in its source file" },
  { what := "a moved range"
    make := editPart .figure fun p => { p with start := p.start + 1, stop := p.stop + 1 }
    message := "is not the text in its source file" },
  { what := "a statement without its last word"
    make := editPart .theorem fun p =>
      let cut := { p with code := p.code.pop }
      { cut with stop := p.start + cut.text.utf8ByteSize }
    message := "does not end at its proof" },
  { what := "a part with the name of another declaration"
    make := editPart .object fun p => { p with name := p.name ++ "X" }
    message := "does not declare it" },
  { what := "an object in the place of the theorem"
    make := fun root e =>
      let wrong := { e.parts[0]! with role := .theorem }
      write root { e with parts := e.parts.pop.push wrong }
    message := "does not declare it" },
  { what := "an example without its theorem"
    make := fun root e => write root { e with parts := e.parts.pop }
    message := "then one figure and then one theorem" },
  { what := "a theorem that is not linked to the figure"
    make := fun root e =>
      editSource (e.parts.back!.source) (·.replace "\nfigure_links " "\nfigure_lines ") root e
    message := "does not link" },
  { what := "a path outside the package"
    make := fun root e => write root { e with
      sources := e.sources.modify 0 fun s =>
        { s with module := "PILeanMathlib./../../secret" } }
    message := "is not a module of pilean-mathlib" },
  { what := "a changed picture"
    make := fun root e => do
      let path := picturePath root e.name true
      IO.FS.writeFile path ((← IO.FS.readFile path) ++ "\n")
    message := "a picture has changed" },
  { what := "a picture with a script"
    make := fun root e => do
      let path := picturePath root e.name false
      let svg := (← IO.FS.readFile path).replace "</svg>" "<script>alert(1)</script></svg>"
      IO.FS.writeFile path svg
      write root { e with light := digest svg.toUTF8 }
    message := "has a script" },
  { what := "an unknown kind of word"
    make := edit "[\"keyword\", " "[\"script\", "
    message := "an unknown kind of word" },
  { what := "a word that is not in the list"
    make := edit "\"code\": [" "\"code\": [99999, "
    message := "a word that is not in the list" },
  { what := "a file for another example"
    make := fun root e => IO.FS.writeFile (codePath root e.name) { e with name := "other" }.toText
    message := "an example of another name" },
  { what := "a file of another form"
    make := edit StoredCode.format "pilean-stored-code-0"
    message := "the format is not" },
  { what := "a key that is there twice"
    make := edit "{\"format\"" "{\"mathlib\": \"\", \"format\""
    message := "is repeated" },
  { what := "a deeply nested file"
    make := fun root e => IO.FS.writeFile (codePath root e.name) ("".pushn '[' 1000000)
    message := "nested too deeply" },
  { what := "a file that ends too early"
    make := fun root e =>
      IO.FS.writeFile (codePath root e.name) (e.toText.take (e.toText.length / 2)).toString
    message := "the stored code of" },
  { what := "a file that is too large"
    make := fun root e =>
      IO.FS.writeFile (codePath root e.name) (e.toText.pushn ' ' StoredCode.maxFile)
    message := "is larger than" },
  { what := "a symbolic link"
    make := fun root e => do
      let path := codePath root e.name
      IO.FS.rename path (path.withExtension "txt")
      discard <| IO.Process.run
        { cmd := "ln", args := #["-s", e.name ++ ".txt", path.toString] }
    message := "is not a regular file" }]

/-- Copies the files of the example `e` from `mathlibRoot` to `root`. -/
private def copyExample (root : System.FilePath) (e : Example) : IO Unit := do
  let pictures := [picturePath "." e.name false, picturePath "." e.name true]
  let sources := e.sources.toList.filterMap fun s => StoredCode.sourcePath? s.module
  let paths : List System.FilePath :=
    ⟨"lake-manifest.json"⟩ :: codePath "." e.name :: (pictures ++ sources.map (⟨·⟩))
  for path in paths do
    (root / path).parent.forM IO.FS.createDirAll
    IO.FS.writeBinFile (root / path) (← IO.FS.readBinFile (mathlibRoot / path))

/-- Runs the checks of this module (see the module docstring). -/
def codeChecks (check : Bool → String → IO Unit) : IO Unit := do
  let low := lightCode.lowContrasts ++ darkCode.lowContrasts
  for l in low do IO.println s!"  {l}"
  check low.isEmpty "each color of code has enough contrast with its backgrounds"
  check (!{ lightCode with comment := "#8b9ba8" }.lowContrasts.isEmpty &&
      (contrast? "#000000" "#ffffff").any (fun c => 20.99 < c && c < 21.01))
    "a pale color is reported"
  let toml := "[[require]] # a # b\nname = \"p#q\"\nrev = '<commit>'\nx.y = [12, true]\n"
  let shell := "lake exe a-b --out \"x y\" $DIR # the folder\nb | c\n  --d [--e E]\n"
  let refused ← (do discard <| parseToml "[[require]\n"; return false) <|> pure true
  check (marked (← parseToml toml) == "[[<keyword:require>]] <comment:# a # b>\n\
      <const:name> = <string:\"p#q\">\n<const:rev> = <string:'<commit>'>\n\
      <const:x>.<const:y> = [<number:12>, <keyword:true>]\n" && refused)
    "the words of a `lakefile.toml` have their colors, and wrong TOML is refused"
  check (marked (shellPieces shell) == "<keyword:lake> exe a-b <const:--out> <string:\"x y\"> \
      <var:$DIR> <comment:# the folder>\n<keyword:b> | <keyword:c>\n  <const:--d> [<const:--e> E]\n")
    "the words of a shell have their colors"
  let names := (← (mathlibRoot / "examples" / "code").readDir).filterMap fun f =>
    if f.fileName.endsWith ".json" then some (f.fileName.dropEnd 5).toString else none
  let names := names.qsort (· < ·)
  check (!names.isEmpty) s!"there is stored code of pilean-mathlib ({names.size} examples)"
  for name in names do
    match ← (load mathlibRoot name).toBaseIO with
    | .ok e =>
      let bytes ← IO.FS.readBinFile (codePath mathlibRoot name)
      check (e.code.toText.toUTF8 == bytes)
        s!"the stored code of {name} agrees with its source files"
    | .error e => check false (toString e)
  let some name := names[0]? | return
  let .ok e ← (load mathlibRoot name).toBaseIO | return
  let scratch : System.FilePath := ".lake" / s!"pilean-manual-stored-{← IO.monoNanosNow}"
  let unchanged : Change :=
    { what := "", make := fun root e => write root e, message := "" }
  for (c, i) in (unchanged :: changes).zipIdx do
    let root := scratch / toString i
    copyExample root e.code
    let said ← (do c.make root e.code; discard <| load root name; return none) <|>
      pure (some "")
    let said ← if said.isNone then pure none else
      match ← (load root name).toBaseIO with
      | .ok _ => pure none
      | .error m => pure (some (toString m))
    if i == 0 then check said.isNone "an unchanged copy of an example is read"
    else
      let ok := said.any fun m => (m.splitOn c.message).length > 1
      unless ok do IO.println s!"  {said}"
      check ok s!"stored code is refused: {c.what}"
  let outside ← (do discard <| load mathlibRoot "../x"; return false) <|> pure true
  check outside "a name of an example that is a path is refused"
  IO.FS.removeDirAll scratch

end PILeanManual
