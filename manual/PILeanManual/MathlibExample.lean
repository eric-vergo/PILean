/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanManual.CodeText
import PILeanManual.StoredCode
import PILeanVersoManual.Common

/-!
# Examples of `pilean-mathlib` in the manual

The directive `mathlibExample` shows an example whose theorem needs Mathlib, which the manual does
not build:

```
:::mathlibExample "subgroups-d6" (alt := "The sixteen subgroups of …")
The caption.
:::
```

The name is that of an entry of `with-mathlib/export/PILeanMathlibExport/Examples.lean`. The block
shows the objects, the figure's code, the picture in the light and the dark theme with the caption,
the statement of the theorem, and a link to the source file of the theorem. A statement of more than
`foldAbove` lines is in a closed `details` element.

The code comes from the file `with-mathlib/examples/code/NAME.json`, which is untrusted input
(`PILeanManual.StoredCode.load`). It is read when Lean elaborates the page, so a wrong file is an
error where the directive is. It is read again when the site is generated, because Lake does not
elaborate a page again when a file of `with-mathlib/` changes. A problem then fails the build of the
site. The pictures go into the folder `-verso-data/pilean-mathlib/` of the site. They are not in
the manifest of the manual's figures, because this build does not draw them.

The figure is not a figure of the manual (`:::figure`): the manual has no theorem about it, so the
page of such a figure would call it an illustration.

The role ``{mathlibFile "examples/lie-e8.svg"}`` links to a file of `with-mathlib/` on GitHub, at
the revision of the site (`mathlibRevision`).
-/

namespace PILeanManual

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre.Manual
open Verso.Output (Html)
open StoredCode (Loaded)

/-- The folder of `pilean-mathlib`, from the folder of the manual. -/
def mathlibRoot : System.FilePath := ".." / "with-mathlib"

/-- The examples that this run has read, with the message of a file that is refused. -/
initialize mathlibExamples : IO.Ref (Std.HashMap String (Except String Loaded)) ← IO.mkRef {}

/-- The example `name`, which is read once in each run. -/
def mathlibExample? (name : String) : IO (Except String Loaded) := do
  if let some known := (← mathlibExamples.get)[name]? then return known
  let loaded ← (StoredCode.load mathlibRoot name).toBaseIO
  let result := match loaded with
    | .ok e => .ok e
    | .error e => .error (toString e)
  mathlibExamples.modify (·.insert name result)
  return result

/-- The most lines of a statement that a page shows open. -/
def foldAbove : Nat := 14

/-- The file of a picture in the data folder of the site. -/
def mathlibPicture (name : String) (dark : Bool) : String :=
  s!"pilean-mathlib/{name}{if dark then "-dark" else ""}.svg"

/-- The last component of the name of a part. -/
def lastName (p : StoredCode.Part) : String :=
  (p.name.splitOn ".").getLast?.getD ""

/-- The style of the block. -/
def mathlibExampleStyle : String := r#"
.manual-mathlib { margin-block: 1.5rem; }
.manual-mathlib > code.hl.lean.block { margin-block: 1rem; overflow-x: auto; }
.manual-mathlib details > code.hl.lean.block {
  margin-block: 0.5rem 1rem; overflow-x: auto; font-size: 0.76em;
}
.manual-mathlib summary {
  cursor: pointer; min-height: 1.5rem; font-family: var(--verso-text-font-family);
}
.manual-mathlib figure { margin: 1.5rem 0; }
.manual-mathlib-note { font-size: 0.92em; color: var(--verso-muted-color); }
"#

/-- The two pictures of an example, of which the page shows the one of its theme. -/
def mathlibPictures (name alt : String) (e : Loaded) : Html :=
  let picture (dark : Bool) (bytes : ByteArray) : Html :=
    let size := match PILeanVerso.imageSize? .svg bytes with
      | some (w, h) => #[("width", toString w), ("height", toString h)]
      | none => #[]
    .element "img" (#[("class", "pilean-figure-img " ++
        if dark then "pilean-figure-dark" else "pilean-figure-light"),
      ("src", s!"-verso-data/{mathlibPicture name dark}"), ("alt", alt)] ++ size ++
      #[("decoding", "async")]) .empty
  .element "div" #[("class", "pilean-figure-frame pilean-figure-has-dark")] <|
    .seq #[picture false e.light, picture true e.dark]

/-- The revision that the links to `with-mathlib/` name. The generator sets it. A local preview has
no confirmed revision, and its links go to the branch `main`. -/
initialize mathlibRevision : IO.Ref (Option String) ← IO.mkRef none

/-- A link to a file of `with-mathlib/` on GitHub, at the revision of the site.
`tools/site/manual_revision.py` checks the address of each such link. -/
def mathlibLink (file : String) (content : Html) : IO Html := do
  let revision := (← mathlibRevision.get).getD "main"
  return .element "a" #[("class", "manual-mathlib-file"),
    ("href", s!"https://github.com/eric-vergo/PILean/blob/{revision}/with-mathlib/{file}")] content

/-- The line under the statement of a theorem: its name and its source file. -/
def mathlibNote (e : StoredCode.Example) : IO Html := do
  let code (s : String) : Html := .element "code" #[] (.text s)
  let part := e.parts.find? (·.role == .theorem)
  let file := (part.bind fun p =>
    e.sources[p.source]?.bind fun s => StoredCode.sourcePath? s.module).getD ""
  return .element "p" #[("class", "manual-mathlib-note")] <| .seq #[
    .text "Theorem ", code (part.map lastName |>.getD ""), .text " in ",
    ← mathlibLink file (code file)]

block_extension Block.mathlibExample (name : String) (alt : String) via withHighlighting where
  data := ToJson.toJson (name, alt)
  extraCss := {⟨mathlibExampleStyle⟩}
  extraCssFiles := {PILeanVerso.figureCssFile}
  traverse _ data _ := do
    let .ok ((name, _) : String × String) := fromJson? data
      | reportError "An example of pilean-mathlib without its name."; pure none
    match ← mathlibExample? name with
    | .error e => reportError e
    | .ok e =>
      modify (·.modifyHtmlAssets fun a => { a with
        extraDataFiles := a.extraDataFiles.insertMany #[
          { filename := mathlibPicture name false, contents := e.light },
          { filename := mathlibPicture name true, contents := e.dark }] })
    pure none
  toTeX := some fun _ goB _ data contents => do
    let .ok ((name, _) : String × String) := fromJson? data | pure .empty
    let .ok e ← mathlibExample? name | pure .empty
    let code ← e.code.parts.mapM fun p => p.highlighted.toTeX (g := Genre.Manual)
    return .seq (code ++ (← contents.mapM goB))
  toHtml := some fun _ goB _ data contents => do
    let .ok ((name, alt) : String × String) := fromJson? data
      | reportError "An example of pilean-mathlib without its name."; pure .empty
    let .ok e ← mathlibExample? name | pure .empty -- the traversal reports the error
    let code (role : StoredCode.Role) := (e.code.parts.filter (·.role == role)).mapM fun p =>
      withReader (fun c => { c with codeOptions.definitionsAsTargets := false }) <|
        p.highlighted.blockHtml (g := Genre.Manual) "manual"
    let caption := Html.element "figcaption" #[("class", "pilean-figure-caption")]
      (.seq (← contents.mapM goB))
    let statement := Html.seq (← code .theorem)
    let lines := (e.code.parts.filter (·.role == .theorem)).foldl (init := 0) fun n p =>
      n + (p.text.splitOn "\n").length
    let statement := if lines ≤ foldAbove then statement else
      .element "details" #[] (.seq #[
        .element "summary" #[] (.text s!"The theorem ({lines} lines)"), statement])
    return .element "div" #[("class", "manual-mathlib"), ("data-example", name)] <| .seq <|
      (← code .object) ++ (← code .figure) ++ #[
        .element "figure" #[] (.seq #[mathlibPictures name alt e, caption]),
        statement, ← mathlibNote e.code]

/-- The arguments of `mathlibExample`. -/
structure MathlibExampleArgs where
  /-- The name of the example. -/
  name : String
  /-- What a reader who does not see the picture must know from it. -/
  alt : String

instance : FromArgs MathlibExampleArgs DocElabM where
  fromArgs := MathlibExampleArgs.mk <$> .positional `name .string <*> .named `alt .string false

/-- Shows an example of `pilean-mathlib` (see the module docstring). -/
@[directive]
def mathlibExample : DirectiveExpanderOf MathlibExampleArgs
  | ⟨name, alt⟩, contents => do
    if alt.trimAscii.isEmpty then throwError "the text alternative `alt` is empty"
    discard <| StoredCode.load mathlibRoot name
    ``(Verso.Doc.Block.other (Block.mathlibExample $(quote name) $(quote alt))
        #[$(← contents.mapM elabBlock),*])

inline_extension Inline.mathlibFile (file : String) where
  data := .str file
  traverse _ _ _ := pure none
  toTeX := some fun goI _ _ contents => .seq <$> contents.mapM goI
  toHtml := some fun goI _ data contents => do
    let .str file := data
      | reportError "A link to a file of pilean-mathlib without its path."; pure .empty
    mathlibLink file (.seq (← contents.mapM goI))

/-- The argument of `mathlibFile`. -/
structure MathlibFileArgs where
  /-- The path of the file in `with-mathlib/`. -/
  file : String

instance : FromArgs MathlibFileArgs DocElabM where
  fromArgs := MathlibFileArgs.mk <$> .positional `file .string

/-- A link to a file of `with-mathlib/`, which must exist (see the module docstring). -/
@[role]
def mathlibFile : RoleExpanderOf MathlibFileArgs
  | ⟨file⟩, contents => do
    unless ← (mathlibRoot / file).pathExists do
      throwError "with-mathlib/ has no file {file}"
    ``(Verso.Doc.Inline.other (Inline.mathlibFile $(quote file))
        #[$(← contents.mapM elabInline),*])

end PILeanManual
