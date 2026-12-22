/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeAnTeXFonts.Figure
import PILean.Text.Engine
import PILean.Text.TeXOutline
import PILean.Trust.LeantexBuild
import PILean.Trust.Sha256

/-!
# Text set by LeAnTeX

The text engine of every figure by default: a title, an axis label, a tick label, a legend entry,
the text of a node or of a label is a short text of LaTeX with formulas in `$…$`, set by LeAnTeX
(`LeAnTeX.typesetLabel`) and drawn as the outlines of the glyphs of New Computer Modern. The fonts
are part of the program (`LeAnTeX.Fonts.figureFiles`): a figure needs no font file, and its SVG,
PDF and PNG files show the same glyphs and need no font.

* **The box** of a text is the box that LeAnTeX gives (`LeAnTeX.BoxSp`), in scaled points,
  divided by `65536`: exact, in the unit of the size (points in a picture). The width can be zero
  or negative (`PILean.TextEngine`, "The width of a box").
* **Natural width.** Without a width, the lines of a text end only at its forced breaks (`\\`,
  `\break`) and at the ends of its paragraphs. `\hsize`, `\parshape` and a hanging indentation
  do not break lines: such a text has one line that is too wide, and a warning. With a width
  (`TextStyle.width`), the text is a paragraph of that width.
* **Failure.** A text that LeAnTeX cannot set is an error, with LeAnTeX's reason, and so is a
  text with a command that writes a link, a class, a style or an image into the output (`\href`,
  `\url`, `\includegraphics`, `\htmlClass`, `\htmlStyle`): LeAnTeX refuses such a command after
  it expands the macros (`LeAnTeX.Settings.refuseUntrusted`, `labelSettings`), so a macro or a
  group does not hide it. Some of LeAnTeX's reasons:
  a source that is too long or too deep for the limits of `LeAnTeX.Label.settings`, a line at or
  beyond `\maxdimen`, a formula that breaks its lines with `\\` outside an environment
  (`$x\\y$`), typewriter text (the fonts have no typewriter face; `PILean.Text.TeXFull` has), and
  fonts whose bytes are not those of LeAnTeX's manifest. A figure with such a text cannot be
  drawn: the error is an error of the drawing or of the build, never a missing text.
* **Warnings** of LeAnTeX (an overfull line) are the warnings of the text (`TextSet.warnings`).
  A character that no font has is an error, not a box in its place, as for the lettering. A `%`
  without a backslash starts a comment in TeX, so the rest of its line is not set: such a text
  has a warning too (`commentWarning`).
* **Unicode scripts.** The fonts have glyphs for few of the superscript and subscript signs of
  Unicode, so a run of them is set as a script of a formula (`scriptsAsFormulas`): the tick
  label `10⁻³` is set as `10${}^{-3}$`.
* **Pieces.** `pieces` gives the named pieces of a text (`LeAnTeX.Label.pieces`): each glyph,
  and each group of a formula, with its id, its box and its outline. Give a piece a tag with
  `\htmlId{name}{…}` to name it `#name`.
* **Size and weight.** The text is set in the font of its size: New Computer Modern has designs
  for eight points and for ten points, and formulas are scaled. A weight above
  `TextEngine.boldWeight` sets the text in bold.

## The kernel does not see the typesetter

`set` and `pieces` are opaque: compiled code runs LeAnTeX (`setImpl`, `piecesImpl`), and the
kernel cannot unfold them. So a theorem about a figure holds for every measure of its text, and no
proof can depend on how LeAnTeX sets a text; a test checks that no theorem refers to the
implementations (`#assert_typesetter_opaque`, `PILean.Trust.Opacity`, run in `PILeanTest.Axioms`).

## Main definitions

* `PILean.Trust.leantexIdentity`, `leantexRevision`, `labelSettings`, `fontsIdentity`, `fontNotice`,
  `fontReadme`, `writeFonts`.
* `set`, `pieces`: a text set by LeAnTeX, and its pieces.
* `TextEngine.tex`, `TextEngine.texSans`: the engines, with roman and with sans-serif text.
-/

namespace PILean.Trust

/-- The identity of the LeAnTeX of this build: the lowercase hexadecimal SHA-256 of the text of the
build's record of it (`leantexBuildText`). -/
def leantexIdentity : String := Sha256.hex (Sha256.hashString leantexBuildText)

end PILean.Trust

namespace PILean.Text.TeX

open PILean

/-- The revision of the LeAnTeX that the build uses: the commit of its folder, or the revision of
the workspace's manifest (`PILean.Trust.leantexBuild`). The tests check it against
`lake-manifest.json` and `lakefile.lean`. -/
def leantexRevision : String := Trust.leantexBuild.revision

/-- A length in scaled points (`1/65536` of the unit), rounded to the nearest. -/
def spOf (q : Rat) : Int := (q * 65536 + 1 / 2).floor

/-- A length of scaled points in the unit. -/
def ofSp (n : Int) : Rat := (n : Rat) / 65536

/-- The settings of LeAnTeX for a text: the limits of a label (`LeAnTeX.Label.settings`), and a
command that writes a link, a class, a style or an image into the output is an error, also when a
macro or a group hides it (`LeAnTeX.Settings.refuseUntrusted`). `\htmlId` and `\htmlData` name
the pieces of a formula and are accepted. -/
def labelSettings : LeAnTeX.Text.Settings :=
  { LeAnTeX.Label.settings with
    math := { LeAnTeX.Label.settings.math with refuseUntrusted := true, trust := false } }

/-- The style of LeAnTeX for a text style and a family. -/
def labelStyle (family : LeAnTeX.Text.Family) (st : TextStyle) : LeAnTeX.LabelStyle :=
  { size := spOf st.size, family, bold := st.bold, width := st.width.map spOf,
    settings := labelSettings }

/-- The superscript and subscript signs of Unicode with the characters that they raise or lower. -/
def scriptSigns : List (Char × Char × Bool) :=
  ("⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱ".toList.zip "0123456789+-=()ni".toList).map (fun (a, b) => (a, b, true)) ++
  ("₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜ".toList.zip "0123456789+-=()aeoxhklmnpst".toList).map
    (fun (a, b) => (a, b, false))

/-- The text with each run of superscript signs of Unicode outside formulas written as a
superscript of a formula (`10⁻³` as `10${}^{-3}$`), and each run of subscript signs as a
subscript, since the fonts of the text have glyphs for few of these signs. Inside a formula
(`$…$`, `$$…$$`, `\(…\)`, `\[…\]`) the signs are left as they are: the math layout reads them
itself (`$x²$`). A `$` after an odd number of backslashes (`\$`) is a dollar sign. A text without
such signs is unchanged. -/
def scriptsAsFormulas (s : String) : String := Id.run do
  if !s.any (fun c => scriptSigns.any (·.1 == c)) then return s
  let mut out := ""
  let mut run : Option (Bool × String) := none
  let mut slashes := 0
  -- the number of open formulas: `$` toggles, `\(` and `\[` open, `\)` and `\]` close
  let mut dollar := false
  let mut paren := 0
  for c in s.toList do
    let escaped := slashes % 2 == 1
    let inMath := dollar || paren > 0
    match (if inMath then none else scriptSigns.find? (·.1 == c)), run with
    | some (_, d, up), some (up', r) =>
      if up == up' then run := some (up, r.push d)
      else
        out := out ++ close up' r
        run := some (up, String.singleton d)
    | some (_, d, up), none => run := some (up, String.singleton d)
    | none, some (up', r) =>
      out := (out ++ close up' r).push c
      run := none
    | none, none => out := out.push c
    if c == '$' && !escaped then dollar := !dollar
    if escaped && (c == '(' || c == '[') then paren := paren + 1
    if escaped && (c == ')' || c == ']') then paren := paren - 1
    slashes := if c == '\\' then slashes + 1 else 0
  if let some (up, r) := run then out := out ++ close up r
  return out
where
  /-- A run of raised or lowered characters as a formula. -/
  close (up : Bool) (r : String) : String :=
    if up then "${}^{" ++ r ++ "}$" else "${}_{" ++ r ++ "}$"

/-- The warning for a text with a `%` that starts a comment: a `%` after an even number of
backslashes (none, or `\\`, a line break), so that TeX reads the rest of the line as a comment. A
`%` after an odd number (`\%`) is a percent sign. -/
def commentWarning (s : String) : Array String := Id.run do
  let mut slashes := 0
  for c in s.toList do
    if c == '%' && slashes % 2 == 0 then
      return #["a % without a backslash starts a comment, and the rest of the line is not set; \
        write \\% for a percent sign"]
    slashes := if c == '\\' then slashes + 1 else 0
  return #[]

/-- A text set by LeAnTeX with the fonts `fonts` in the family `family`, or the reason that it
cannot be set (see the module docstring). The implementation of `set`. -/
def setImpl (fonts : Thunk (Except String LeAnTeX.Backend.Fonts)) (family : LeAnTeX.Text.Family)
    (s : String) (st : TextStyle) : Except String TextSet := do
  let fonts ← fonts.get.mapError ("the fonts: " ++ ·)
  let l ← (LeAnTeX.typesetLabel fonts (scriptsAsFormulas s) (labelStyle family st)).mapError
    (·.message)
  -- a character that no font has would be drawn as a box: it is an error, as for the lettering
  if let some w := l.warnings.find? (·.startsWith "no font has the character") then throw w
  return { width := ofSp l.box.width, height := ofSp l.box.height, depth := ofSp l.box.depth
           shape := Thunk.mk fun _ =>
             { fill := outline l.fonts l.list LeAnTeX.Label.em (1 / 65536) }
           warnings := commentWarning s ++ l.warnings }

/-- A text set by LeAnTeX (`setImpl`). It is opaque: the kernel cannot unfold it (see the module
docstring). -/
@[implemented_by setImpl]
opaque set (fonts : Thunk (Except String LeAnTeX.Backend.Fonts)) (family : LeAnTeX.Text.Family) :
    String → TextStyle → Except String TextSet

/-- The pieces of a text set by LeAnTeX, or the reason that it cannot be set. The implementation
of `pieces`. -/
def piecesImpl (fonts : Thunk (Except String LeAnTeX.Backend.Fonts))
    (family : LeAnTeX.Text.Family) (s : String) (st : TextStyle) :
    Except String (Array TextPiece) := do
  let fonts ← fonts.get.mapError ("the fonts: " ++ ·)
  let l ← (LeAnTeX.typesetLabel fonts (scriptsAsFormulas s) (labelStyle family st)).mapError
    (·.message)
  return (LeAnTeX.Label.pieces l).map fun p =>
    { id := p.name, tag := p.tag, group := p.isGroup, parent := p.parent, text := p.text
      occurrence := p.occurrence
      box := (ofSp p.box.xMin, ofSp p.box.yMin, ofSp p.box.xMax, ofSp p.box.yMax)
      outline := if p.isGroup then {} else pieceOutline p.outline p.clip (1 / 65536) }

/-- The pieces of a text set by LeAnTeX (`piecesImpl`). It is opaque, like `set`. -/
@[implemented_by piecesImpl]
opaque pieces (fonts : Thunk (Except String LeAnTeX.Backend.Fonts))
    (family : LeAnTeX.Text.Family) : String → TextStyle → Except String (Array TextPiece)

/-- The longest text, in characters, that the lettering draws in place of a text that LeAnTeX
cannot set; a longer one is cut, with an ellipsis, so that a hostile text costs bounded work. -/
def maxFallback : Nat := 1000

/-- What the lettering draws for a text that LeAnTeX cannot set: the text, cut to `maxFallback`
characters with an ellipsis when it is longer. -/
def fallbackText (s : String) : String :=
  if s.length > maxFallback then (s.take maxFallback).toString ++ "…" else s

/-- A text that names font files: the version of New Computer Modern, and the name and the
SHA-256 of each file as the build computed it from the file's bytes (`Trust.leantexFontHash?`).
A file that the build's record does not have, or whose hash there is not the hash of LeAnTeX's
manifest, is named with `unchecked` and the manifest's hash: the fonts of a program are the bytes
of the manifest's hash, or no text is set (`LeAnTeX.Fonts.Embedded.bytes`), so the text names the
fonts of every text that is set. It is computed without reading the fonts. -/
def fontsIdentity (files : List LeAnTeX.Fonts.Embedded) : String :=
  s!"New Computer Modern {LeAnTeX.Fonts.packageVersion}: " ++
    ", ".intercalate (files.map fun f =>
      if Trust.leantexFontHash? f.name == some f.sha256 then s!"{f.name} {f.sha256}"
      else s!"{f.name} unchecked {f.sha256}")

/-- The fonts of the embedded files `files` (`LeAnTeX.Fonts.ofEmbedded`), with the sans-serif
faces for the formulas when `sans` (`LeAnTeX.Backend.Fonts.sans`). -/
def fontsOf (files : List LeAnTeX.Fonts.Embedded) (sans : Bool) :
    Thunk (Except String LeAnTeX.Backend.Fonts) :=
  Thunk.mk fun _ => (LeAnTeX.Fonts.ofEmbedded files).map fun f => if sans then f.sans else f

/-- The engine of LeAnTeX with the fonts of the files `files` (`fontsOf`) in the family `family`,
with sans-serif formulas when `sans`. Its fonts are made from the files that its identity names, so
the identity names the fonts that set its texts. `name` is put in front of its identity. Strings
that LeAnTeX cannot set are measured and drawn by the lettering in `measure` and `shape` (cut to
`maxFallback` characters), which do not fail; `set?` gives the error, and a figure with such a text
cannot be drawn. The identity names LeAnTeX's revision and the identity of the build's record of
LeAnTeX (`Trust.leantexIdentity`: its sources, fonts and `.olean` files). -/
def engine (files : List LeAnTeX.Fonts.Embedded) (family : LeAnTeX.Text.Family) (sans : Bool)
    (name : String) : TextEngine :=
  let fonts := fontsOf files sans
  let id := s!"{name}LeAnTeX {leantexRevision} {Trust.leantexIdentity}; {fontsIdentity files}"
  { measure := fun s size =>
      match set fonts family s (TextEngine.styleOf size 1) with
      | .ok t => toFloat t.width
      | .error _ => TextEngine.lettering.measure (fallbackText s) size
    ascent := 0.75
    descent := 0.25
    shape := fun s size weight =>
      match set fonts family s (TextEngine.styleOf size weight) with
      | .ok t => t.shape.get
      | .error _ => TextEngine.lettering.shape (fallbackText s) size weight
    id
    native := false
    set? := some (set fonts family)
    pieces? := some (pieces fonts family) }
where
  /-- A rational number as a floating-point number. -/
  toFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- The statement that goes with the font files in a program built with PILean (the clause 6 of
the LaTeX Project Public License; `THIRD-PARTY.md`): `LeAnTeX.Fonts.noticeFor` of the fonts for
figures. -/
def fontNotice : String := LeAnTeX.Fonts.noticeFor LeAnTeX.Fonts.figureFiles

/-- The text of `README.txt` beside the font files that `writeFonts` writes: the statement of
`LeAnTeX.Fonts.noticeFor` and the statement of the package's `License.txt` on which of its fonts
are under which license. -/
def fontReadme (files : List LeAnTeX.Fonts.Embedded) : String :=
  LeAnTeX.Fonts.noticeFor files ++ "\nThe package's License.txt states: \"All fonts are \
    distributed under the GUST license except NewCM10-Regular, all NewCMUncial, and all \
    NewCM*Devanagari which are distributed with GPL3 or later plus Font Exception (FE) plus \
    Distribution Exception (DE)\". None of those files is here. The complete package, with its \
    License.txt and README, is at the address above.\n"

/-- Writes the font files of `files` (checked against their SHA-256), the license texts of the
fonts, and `README.txt` (`fontReadme`) into the folder `dir`, which is made if it is not there;
or gives the reason that a file cannot be written. -/
def writeFonts (dir : System.FilePath)
    (files : List LeAnTeX.Fonts.Embedded := LeAnTeX.Fonts.figureFiles) :
    IO (Except String Unit) := do
  IO.FS.createDirAll dir
  for f in files do
    match f.bytes.get with
    | .ok b => IO.FS.writeBinFile (dir / f.name) b
    | .error e => return .error e
  for (n, t) in LeAnTeX.Fonts.licenseTexts do
    IO.FS.writeFile (dir / n) t
  IO.FS.writeFile (dir / "README.txt") (fontReadme files)
  return .ok ()

end PILean.Text.TeX

namespace PILean.TextEngine

/-- The engine of LeAnTeX with the fonts for figures (`LeAnTeX.Fonts.figureFiles`): roman text
of each size, and all formulas. The default text engine of every figure. -/
def tex : TextEngine :=
  Text.TeX.engine LeAnTeX.Fonts.figureFiles .roman false ""

/-- The engine of LeAnTeX with sans-serif text, and formulas drawn with the sans-serif math font
of New Computer Modern. -/
def texSans : TextEngine :=
  Text.TeX.engine LeAnTeX.Fonts.figureFiles .sans true "sans; "

end PILean.TextEngine
