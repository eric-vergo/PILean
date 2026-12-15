/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Svg
import PILean.Png
import PILean.Version
import PILean.Pdf.Read
import PILean.Pdf.Object
import PILean.Trust.Sha256

/-!
# Source information in images

A `Source` says which Lean declaration, in which file and line, made an image. It is written into
SVG, PNG, APNG, GIF and PDF files and read back. `docs/TRUST.md` describes the vocabulary.

## Main definitions

* `Trust.Source`: the record. `Trust.Source.validate` says whether it can be written.
* `Trust.Source.svgNodes`, `Trust.withSourceSvg`: the `<title>`, `<desc>` and `<metadata>`
  elements, as nodes and as text inserted into a document.
* `Trust.withSourcePng`, `Trust.withSourceGif`, `Trust.withSourcePdf`, `Trust.withSource`: the
  source inserted into finished PNG, APNG, GIF and PDF files, so every writer gets it without
  change.
* `Trust.Source.read?`: reads the record back from any of the formats.
* `Trust.MotionSummary`, `Trust.MotionSummary.text`, `Trust.MotionSummary.ofText?`,
  `Trust.cycleText`, `Trust.cycleOfText?`: what a file of a motion records about it.
* `Trust.safeLink?`, `Trust.escapeControl`, `Trust.infoLines`: how a reader shows what it read.

## Implementation notes

* Everything read is untrusted. The reader refuses inputs above `Trust.maxInput` bytes and values
  above `Trust.maxField` bytes. It accepts each key at most once, ignores unknown keys, and never
  interprets a value. SVG is scanned by a small bounded tag scanner that reads only the attributes
  of the `pilean:source` element. There is no general XML parser.
* A `Source` is valid for writing if these conditions hold:

  * no value contains a character that XML 1.0 cannot carry (this includes NUL)
  * no value is longer than `maxField` bytes
  * the fingerprint is 64 lowercase hexadecimal digits.

  The GIF comment is line based, so a GIF also refuses values with a line feed or a carriage return.
  SVG and PNG carry them.
* PNG: one uncompressed `iTXt` chunk per field, keyword `PILean:` followed by the key, inserted
  directly after `IHDR`. The reader examines the chunks before the first `IDAT`, and checks the CRC
  of the chunks that it uses. It does not decode the image.
* GIF: one comment extension after the global color table. Its text is the line `PILean source 1`,
  then one `key=value` line a field, in UTF-8, in sub-blocks of at most 255 bytes.
* PDF: the document information dictionary, added by an incremental update. The update is a new
  object, a cross-reference section for it, and a trailer with `/Info` and `/Prev`. Thus the bytes
  of the file before it are kept. There is one key per field, `/PILean:` followed by the key. Its
  value is a text string (UTF-16BE with its byte order mark, as a hexadecimal string). `/Title` (the
  declaration) and `/Producer` are beside them. The reader follows the newest trailer's `/Info`
  through the cross-reference table with the bounded reader of `PILean.Pdf.Read`.

## References

* PNG Specification, Third Edition (W3C), section "Textual information" (`iTXt`).
* Graphics Interchange Format, Version 89a (CompuServe, 1990), "Comment Extension".
* ISO 32000-1:2008 (PDF 1.7), 7.5.6 "Incremental updates", 14.3.3 "Document information
  dictionary", 7.9.2.2 "Text string type".
* Scalable Vector Graphics (SVG) 1.1: `title`, `desc` and `metadata`. Extensible Markup Language
  (XML) 1.0: character and entity references.
-/

namespace PILean.Trust

/-- The namespace of the `pilean:source` element. -/
def svgNamespace : String := "https://github.com/eric-vergo/PILean/ns/source/1"

/-- The largest input the reader looks at, in bytes. -/
def maxInput : Nat := 64 * 1024 * 1024

/-- The largest value of one field, in bytes of UTF-8. -/
def maxField : Nat := 4096

/-- The first line of the GIF comment. -/
def gifMagic : String := "PILean source 1"


/-! ### The record of a motion -/

/-- The length of a cycle in seconds as a record writes it, exactly: `n` for a whole number,
`n/d` in lowest terms otherwise. -/
def cycleText (q : Rat) : String := if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

/-- The non-negative rational number that a record's cycle writes. It is decimal digits (at most 18,
no leading zero), optionally followed by `/` and a denominator of the same form other than `1`. It
is in lowest terms, so that the text is exactly `cycleText` of the number. It is none for anything
else. A cycle whose text this does not read back cannot be recorded (`MotionSummary.recordable`). -/
def cycleOfText? (t : String) : Option Rat := do
  let digits := fun (d : String) =>
    if d.isEmpty || d.length > 18 || !d.all Char.isDigit || (d.length > 1 && d.startsWith "0")
    then none else d.toNat?
  let q : Rat ← match t.splitOn "/" with
    | [n] => (digits n).map fun n => (n : Rat)
    | [n, d] => do
      let n ← digits n
      let d ← digits d
      if d == 0 then none else some ((n : Rat) / (d : Rat))
    | _ => none
  if cycleText q == t then some q else none

/-- What every file of a motion records about it. The record is in its source record (the key
`motion`, `MotionSummary.text`). It is also in the manifest (the keys `kind`, `keys`, `cycle`,
`captions`, `checks`, `errorsLeft`, `narrow` and, when some key is not a still, `stills`). It has
these fields:

* the number of its key frames
* the length of its cycle in seconds, exactly
* the number of its captions
* the level that its checks were applied at (`fail`, `warn` or `ignore`)
* the number of problems that the strict level (`fail`) treats as errors and that did not stop it.
  This is `errorsLeft`, always `0` at `fail`, where an error stops the motion.
* whether it has a narrow rendition
* the keys that are stills, when some key is not one.

Only a motion recorded with `checks` `fail` was stopped by every error that its checks find. -/
structure MotionSummary where
  /-- The number of key frames. -/
  keys : Nat
  /-- The length of one cycle, in seconds. -/
  cycle : Rat
  /-- The number of captions (one per key frame). -/
  captions : Nat
  /-- The level the motion's checks were applied at: `fail`, `warn` or `ignore`. -/
  checks : String := "fail"
  /-- The number of problems the strict level treats as errors that did not stop the motion (in a
  rendition that was written). -/
  errorsLeft : Nat := 0
  /-- True if the motion has a narrow rendition (files with the suffix `-narrow`). -/
  narrow : Bool := false
  /-- The keys that are stills, in increasing order, when some key is not one (`none`: every key
  is a still). Only the stills have files of their own (`-key-k`, `k` the key). -/
  stills : Option (Array Nat) := none
  deriving BEq, Repr, Inhabited

/-- True if the record says the motion was checked strictly: at the level `fail`, no error left. -/
def MotionSummary.strict (m : MotionSummary) : Bool := m.checks == "fail" && m.errorsLeft == 0

/-- The levels a motion's checks can be applied at, as a record writes them. -/
def motionCheckWords : Array String := #["fail", "warn", "ignore"]

/-- The keys that are stills, as a record writes them: `0,2,3`. -/
def stillsText (ks : Array Nat) : String := ",".intercalate (ks.toList.map toString)

/-- True if the stills of a record are well formed for a motion of `keys` keys. There must be at
least one, in increasing order, each a key of the motion, and not every key. If every key is a
still, the record has none. -/
def stillsOk (keys : Nat) (ks : Array Nat) : Bool :=
  !ks.isEmpty && ks.size < keys && ks.all (· < keys) &&
    (ks.toList.zip ks.toList.tail).all fun (a, b) => a < b

/-- The record of a motion as one value:
`keys=3;cycle=59/10;captions=3;checks=fail;errorsLeft=0;narrow=no`, followed by `;stills=0,2` when
some key is not a still. -/
def MotionSummary.text (m : MotionSummary) : String :=
  s!"keys={m.keys};cycle={cycleText m.cycle};captions={m.captions};checks={m.checks};\
    errorsLeft={m.errorsLeft};narrow={if m.narrow then "yes" else "no"}" ++
    match m.stills with
    | some ks => ";stills=" ++ stillsText ks
    | none => ""

/-- The record of a motion that `MotionSummary.text` writes, read back. It must have these
properties:

* exactly its six fields in its order, then the stills when some key is not one
* the numbers in decimal (at most nine digits, no leading zero)
* the cycle as `cycleOfText?` reads it
* a known level
* stills that `stillsOk` accepts.

It is none for anything else. -/
def MotionSummary.ofText? (t : String) : Option MotionSummary := do
  let num := fun (d : String) =>
    if d.isEmpty || d.length > 9 || !d.all Char.isDigit || (d.length > 1 && d.startsWith "0")
    then none else d.toNat?
  let (fields, stills) ← match t.splitOn ";" with
    | [k, c, n, l, e, w] => some ([k, c, n, l, e, w], none)
    | [k, c, n, l, e, w, st] => do
      let ks ← ((← (st.dropPrefix? "stills=").map (·.toString)).splitOn ",").mapM num
      some ([k, c, n, l, e, w], some ks.toArray)
    | _ => none
  match fields with
  | [k, c, n, l, e, w] =>
    let keys ← num (← (k.dropPrefix? "keys=").map (·.toString))
    let cycle ← cycleOfText? (← (c.dropPrefix? "cycle=").map (·.toString))
    let captions ← num (← (n.dropPrefix? "captions=").map (·.toString))
    let checks := (← (l.dropPrefix? "checks=").map (·.toString))
    if !motionCheckWords.contains checks then none
    let errorsLeft ← num (← (e.dropPrefix? "errorsLeft=").map (·.toString))
    let narrow ← match (← (w.dropPrefix? "narrow=").map (·.toString)) with
      | "yes" => some true
      | "no" => some false
      | _ => none
    if keys == 0 then none
    if checks == "fail" && errorsLeft != 0 then none
    if let some ks := stills then
      if !stillsOk keys ks then none
    let m : MotionSummary := { keys, cycle, captions, checks, errorsLeft, narrow, stills }
    if m.text == t then some m else none
  | _ => none

/-- True if the record of a motion can be written and read back: its text reads back as itself. A
cycle whose numerator or denominator has more than 18 digits cannot be recorded. -/
def MotionSummary.recordable (m : MotionSummary) : Bool := MotionSummary.ofText? m.text == some m

/-- The keys of the fields, in the order they are written. -/
def keys : Array String :=
  #["module", "decl", "file", "line", "column", "repo", "commit", "version", "fingerprint",
    "record", "checker", "standing", "theorems", "trusted", "refused", "motion"]

/-- The value of the key `record` that this writer gives every source record. A record with it
gives the standings `linked`, `linked-floating`, `partial` and `conditional` as the check classifies
the linked theorems, by the rules that `docs/TRUST.md` states. It names the libraries that PILean
trusted for them (`trusted`), with the Lake package of each, and says when the check accepted none
of the linked theorems of an illustration (`refused`). It names the checker that gave the standing
(`checker`).
A record with another known value, or without the key, is of an older format
(`olderSourceRecordFormats`, `readStanding`). -/
def sourceRecordFormat : String := "pilean-record-6"

/-- The values of the key `record` of the older formats that the readers read. Their checks were not
those of the present format: their writers knew no standing `linked-floating` and did not refuse
the features that hide a mark (`PILean.Picture.hidden`), and the writers of `pilean-record-2` knew
no standing `partial` either. -/
def olderSourceRecordFormats : List String := ["pilean-record-5", "pilean-record-2"]

/-- The older formats that carry the standing `partial`, the trusted libraries, the mark `refused`
and the checker (`pilean-record-5`). Their standings with theorems read as `unchecked`
(`readStanding`). -/
def richSourceRecordFormats : List String := ["pilean-record-5"]

/-- The key that an earlier writer gave the theorems of a figure's standing. The readers take it for
`theorems`. -/
def oldTheoremsKey : String := "proves"

/-- A recorded standing as the readers take it:

* `proved`, the word that the first writer gave the standing of a figure with a linked theorem,
  reads as `unchecked`.
* `linked` and `conditional` in a record of an older format (`older`) read as `unchecked` too, and
  so does `partial` in an older format that has it (`rich`). Their writers checked other things than
  the present rules check: they knew no standing `linked-floating`, and some knew no standing
  `partial`. A record of an older format does not say which of the present standings its theorems
  have. Thus `unchecked` (`uncheckedLabel`) claims no check.
* Any other word is kept, and compared whole: `linked-floating` is not `linked`, and in a record of
  an older format it is not a standing that the format has (`standingOk` refuses it). -/
def readStanding (w : String) (older : Bool) (rich : Bool := false) : String :=
  if w == "proved" || (older && (w == "linked" || w == "conditional" || (rich && w == "partial")))
  then "unchecked" else w

/-- Where an image came from: the Lean declaration that built it. -/
structure Source where
  /-- The Lean module of the declaration. -/
  module : String
  /-- The declaration's name. -/
  decl : String
  /-- The file of the declaration, relative to the repository. -/
  file : String
  /-- The line of the declaration (from 1). -/
  line : Nat
  /-- The column of the declaration. -/
  column : Nat
  /-- The repository's URL. -/
  repo : Option String := none
  /-- The commit the image was built from. -/
  commit : Option String := none
  /-- The version of PILean that wrote the image. -/
  version : String
  /-- A SHA-256 fingerprint, 64 lowercase hexadecimal digits. -/
  fingerprint : Option String := none
  /-- The identity of the checker that gave the standing (`PILean.Trust.checkerId`), 64 lowercase
  hexadecimal digits: the SHA-256 of the source texts of the modules that classify the linked
  theorems and write the standing, as the PILean library that the build used was compiled from
  them. -/
  checker : Option String := none
  /-- The figure's standing as the build recorded it: `linked`, `linked-floating`, `partial`,
  `conditional` or `illustration` (`PILean.Trust.Standing.word`). In a record of an older format,
  `unchecked` as the readers take it (`readStanding`). -/
  standing : Option String := none
  /-- For a figure with linked theorems, the theorems of its standing, by full name, in order.
  Names are as Lean writes a name, so with `«` and `»` around a component that needs them. They
  are written as an escaped list (`theoremsText`). -/
  theorems : Option (Array String) := none
  /-- For a figure with linked theorems, the libraries that PILean trusted without checking their
  code for them (`Output.trusted`): each module root with its Lake package
  (`PILean.Trust.trustedRootText`), written as an escaped list (`theoremsText`). None when it
  trusted only Lean's own libraries and PILean's. -/
  trusted : Option (Array String) := none
  /-- True for an illustration to which theorems are linked when the check accepted none of them
  (`Standing.illustration`). It is written as `refused: true`. -/
  refused : Bool := false
  /-- For a file of a motion, the record of the motion (`MotionSummary`), written as one value
  (`MotionSummary.text`). -/
  motion : Option MotionSummary := none
  /-- True if the record was read from a file of an older format (`olderSourceRecordFormats`, or
  without the key `record`). Its standing `linked`, `conditional` or `proved` reads as `unchecked`
  (`readStanding`). A writer refuses such a record. -/
  olderFormat : Bool := false
deriving BEq, Repr, Inhabited

/-- True if `c` is one of the characters that a reader of a source record's list of theorems
never takes as it is (`unescapeListName`): `%`, `,`, `[`, `]`, the backslash, and the control
characters below U+0020. An inert SVG attribute must not hold a backslash (`PILean.Svg.Inert`). -/
def mustEscapeInList (c : Char) : Bool :=
  c == '%' || c == ',' || c == '[' || c == ']' || c == '\\' || c.val < 32

/-- True if `c` is one of the characters that a name is escaped from in a source record's list of
theorems (`theoremsText`): those of `mustEscapeInList`, and the control characters U+007F to
U+009F. A reader takes a character of U+007F to U+009F in both forms, escaped, as this writer
writes it, and as it is, as earlier writers wrote it. -/
def escapedInList (c : Char) : Bool :=
  mustEscapeInList c || (0x7F ≤ c.val && c.val ≤ 0x9F)

/-- The two uppercase hexadecimal digits of a number below 256. -/
def hex2 (n : Nat) : String :=
  let d := fun (k : Nat) => if k < 10 then Char.ofNat (48 + k) else Char.ofNat (55 + k)
  String.ofList [d (n / 16 % 16), d (n % 16)]

/-- The theorems of a linked figure as a source record writes them: `[`, the names separated by `,`,
and `]`. In each name, every character of `escapedInList` is written `%XX` (its code in two
uppercase hexadecimal digits). An example is `[A.b,C.«d e»]`. The text has no backslash, so an SVG
that carries it stays inert. Every list of names has exactly one such text, which `theoremsOfText`
reads back. -/
def theoremsText (ts : Array String) : String :=
  "[" ++ ",".intercalate (ts.toList.map fun t => t.foldl (init := "") fun out c =>
    if escapedInList c then out ++ "%" ++ hex2 c.val.toNat else out.push c) ++ "]"

/-- A name of a record's list, read back. Every `%XX` (two uppercase hexadecimal digits) whose
character is one of `escapedInList` becomes that character. Any other `%`, and any character of
`mustEscapeInList` written as it is, is an error. A control character of U+007F to U+009F written
as it is stands for itself, as earlier writers wrote it. -/
def unescapeListName (t : String) : Except String String := do
  let cs := t.toList.toArray
  let hexVal := fun (c : Char) => if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
  let mut out := ""
  let mut i := 0
  for _ in [0:cs.size] do
    if i ≥ cs.size then break
    let c := cs[i]!
    if c == '%' then
      match (cs[i + 1]?.bind hexVal), (cs[i + 2]?.bind hexVal) with
      | some a, some b =>
        let d := Char.ofNat (16 * a + b)
        if !escapedInList d then throw s!"an escape of a character that is not escaped in {t}"
        out := out.push d
        i := i + 3
      | _, _ => throw s!"a malformed escape in {t}"
    else if mustEscapeInList c then throw s!"a character that must be escaped in {t}"
    else
      out := out.push c
      i := i + 1
  return out

/-- The theorems in the form that earlier writers gave them: names separated by single spaces. Each
name is non-empty, without white space, and does not begin with `[` (as no name that Lean writes
does). Fails on any other text. -/
def theoremsOfSpaced (v : String) : Except String (Array String) :=
  let ts := (v.splitOn " ").toArray
  if v.isEmpty || ts.any (fun t => t.isEmpty || t.any Char.isWhitespace || t.startsWith "[") then
    .error "the theorems are not names separated by single spaces"
  else .ok ts

/-- The theorems that a source record's value lists. A value that begins with `[` is the list that
`theoremsText` writes. It must end with `]`, and `[]` is the empty list. Any other value is the form
that earlier writers gave (`theoremsOfSpaced`). The two cannot be confused. A name as Lean writes it
never begins with `[`: Lean writes such a component between `«` and `»`. -/
def theoremsOfText (v : String) : Except String (Array String) := do
  if v.startsWith "[" then
    unless v.endsWith "]" && v.length ≥ 2 do throw "the list of theorems is not closed"
    let inner := ((v.drop 1).dropEnd 1).toString
    if inner.isEmpty then return #[]
    (inner.splitOn ",").toArray.mapM unescapeListName
  else theoremsOfSpaced v

/-- The fields in writing order as `(key, value)`. Absent options are left out. The key `record`
holds `sourceRecordFormat`, except in a record of an older format. -/
def Source.fields (s : Source) : Array (String × String) :=
  #[("module", s.module), ("decl", s.decl), ("file", s.file), ("line", toString s.line),
    ("column", toString s.column)] ++
  (match s.repo with | some r => #[("repo", r)] | none => #[]) ++
  (match s.commit with | some r => #[("commit", r)] | none => #[]) ++
  #[("version", s.version)] ++
  (match s.fingerprint with | some r => #[("fingerprint", r)] | none => #[]) ++
  (if s.olderFormat then #[] else #[("record", sourceRecordFormat)]) ++
  (match s.checker with | some c => #[("checker", c)] | none => #[]) ++
  (match s.standing with | some r => #[("standing", r)] | none => #[]) ++
  (match s.theorems with | some ts => #[("theorems", theoremsText ts)] | none => #[]) ++
  (match s.trusted with | some ts => #[("trusted", theoremsText ts)] | none => #[]) ++
  (if s.refused then #[("refused", "true")] else #[]) ++
  (match s.motion with | some m => #[("motion", m.text)] | none => #[])

/-- The standing words with theorems that a record of the present format can carry. A reader
compares a recorded word with them whole (`List.contains`), never by a part of it. -/
def theoremStandingWords : List String := ["linked", "linked-floating", "partial", "conditional"]

/-- True if `t` has the shape of a name as Lean writes it (`Lean.Name.toString`): components
separated by single dots, each of them one of

* an identifier: a first character of `Lean.isIdFirst` and then characters of `Lean.isIdRest`
* a number: decimal digits
* a component between `«` and `»`, not empty and without `»`.

So a text outside `«` and `»` has no white space, no control character and no punctuation other
than the dot, `_`, `'`, `!` and `?`: a program that shows the name beside words of its own shows
nothing that reads as more words, unless it is between the guillemets, which mark it as part of
the name. The shape is a property of the text, not of the name: Lean writes a component that holds
`»` as it is, without guillemets, so such a name can be written with this shape too, as the name
whose last component is the text `«x y»`, guillemets included. Two different declarations can thus
be written alike; `PILean.Trust.figuresAlike?` refuses two such figures. -/
def nameShaped (t : String) : Bool := Id.run do
  let cs := t.toList.toArray
  if cs.isEmpty then return false
  let mut i := 0
  for _ in [0:cs.size + 1] do
    -- one component starts at `i`
    let some c := cs[i]? | return false
    if c == Lean.idBeginEscape then
      let mut j := i + 1
      while j < cs.size && cs[j]? != some Lean.idEndEscape do j := j + 1
      if j ≥ cs.size || j == i + 1 then return false
      i := j + 1
    else
      let mut j := i
      while j < cs.size && cs[j]? != some '.' do j := j + 1
      let part := cs.extract i j
      let ident := Lean.isIdFirst c && part.all Lean.isIdRest
      unless ident || (!part.isEmpty && part.all Char.isDigit) do return false
      i := j
    if i == cs.size then return true
    unless cs[i]? == some '.' do return false
    i := i + 1
  return false

/-- True if `p` has the shape of the name of a Lake package as a record writes it: a name
(`nameShaped`), or a text of ASCII letters, digits, `-`, `_` and `.`, as Lean records a package such
as `my-package` in an `.olean` file. -/
def packageShaped (p : String) : Bool :=
  nameShaped p ||
    (!p.isEmpty && p.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

/-- True if `t` has the shape of a trusted library as a record names it (`trustedRootText`):
`R (package P)` or `R (package P, source S as the build recorded it, not checked)`, with `R` a name
(`nameShaped`), `P` the name of a package (`packageShaped`) and `S` a text without white space
other than single spaces and without a control character. -/
def trustedRootShaped (t : String) : Bool :=
  match t.splitOn " (package " with
  | [root, rest] =>
    nameShaped root && rest.endsWith ")" &&
      (let inner := (rest.dropEnd 1).toString
       match inner.splitOn ", source " with
       | [pkg] => packageShaped pkg
       | pkg :: src =>
         let s := ", source ".intercalate src
         packageShaped pkg && s.endsWith " as the build recorded it, not checked" &&
           s.all (fun c => c == ' ' || !(c.isWhitespace || c.val < 32 ||
             (0x7F ≤ c.val && c.val ≤ 0x9F))) && (s.splitOn "  ").length == 1
       | [] => false)
  | _ => false

/-- True if a list of names of a record is well formed: non-empty, distinct names, each made of
characters that XML can carry (`xmlChar`) and of the shape `shaped` (`nameShaped` for theorems,
`trustedRootShaped` for trusted libraries). -/
def namesOk (ts : Array String) (shaped : String → Bool := nameShaped) : Bool :=
  !ts.isEmpty && ts.all (fun t => t.all xmlChar && shaped t) &&
    ts.toList.eraseDups.length == ts.size

/-- True if a recorded standing, list of theorems, list of trusted libraries and mark `refused`
are well formed. These are accepted:

* no standing, no theorems, no libraries and no mark
* `illustration` without theorems or libraries, with the mark `refused` or not (in a record of the
  present format)
* a word of `theoremStandingWords` in a record of the present format, or `unchecked` in a record of
  an older format (`older`, as `readStanding` gives it), with a list of theorems (`namesOk`: each
  has the shape of a Lean name, `nameShaped`), without the mark. In a record of the present format,
  the libraries are absent or a list (`namesOk`: each has the shape `trustedRootShaped`); an older
  format has none, unless it is one that carries them (`rich`).

Anything else is refused. -/
def standingOk (standing : Option String) (theorems : Option (Array String))
    (older : Bool := false) (trusted : Option (Array String) := none) (refused : Bool := false)
    (rich : Bool := false) : Bool :=
  match standing, theorems with
  | none, none => trusted.isNone && !refused
  | some "illustration", none => trusted.isNone && (!refused || !older || rich)
  | some w, some ts =>
    (if older then w == "unchecked" else theoremStandingWords.contains w) && namesOk ts &&
      !refused &&
      (match trusted with
        | some ls => (!older || rich) && namesOk ls trustedRootShaped
        | none => true)
  | _, _ => false

/-- True if `s` is 64 lowercase hexadecimal digits. -/
def isFingerprint (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- True if the value can be written: at most `maxField` bytes, only characters XML 1.0 can
carry. -/
def validValue (v : String) : Bool :=
  v.utf8ByteSize ≤ maxField && v.all xmlChar

/-- Checks that the record can be written to every format. It must have valid values, a fingerprint
of 64 lowercase hexadecimal digits, and a well-formed standing (`standingOk`). The module and the
declaration must have the shape of a Lean name (`nameShaped`), and the file must be non-empty. A
record of an older format is refused. -/
def Source.validate (s : Source) : Except String Unit := do
  if s.olderFormat then throw "a source record of an older format is read, not written"
  for (k, v) in s.fields do
    if !validValue v then throw s!"the value of {k} is too long or has a character XML cannot carry"
  if s.module.isEmpty || s.decl.isEmpty || s.file.isEmpty || s.version.isEmpty then
    throw "module, decl, file and version must not be empty"
  unless nameShaped s.module && nameShaped s.decl do
    throw "the module or the declaration does not have the shape of a Lean name"
  if let some f := s.fingerprint then
    if !isFingerprint f then throw "the fingerprint is not 64 lowercase hexadecimal digits"
  if let some c := s.checker then
    if !isFingerprint c then throw "the checker is not 64 lowercase hexadecimal digits"
  if !standingOk s.standing s.theorems (trusted := s.trusted) (refused := s.refused) then
    throw "the standing is not linked, linked-floating, partial or conditional with its theorems, \
      or illustration without any"
  if let some m := s.motion then
    if !m.recordable then
      throw s!"the record of the motion ({m.text}) does not read back: its cycle has more than 18 \
        digits in its numerator or denominator"

/-- The record from a list of `(key, value)` pairs, as the readers collect them. These rules apply:

* unknown keys are ignored
* a known key twice is an error
* a value above `maxField` bytes, or with a character that XML cannot carry, is an error. The
  writers refuse such a value.
* `line` and `column` are decimal numbers of at most nine digits
* a fingerprint, and a checker, is 64 lowercase hexadecimal digits. A checker is only in a record
  of the present format.
* the theorems are a list in the record's form or in the earlier one (`theoremsOfText`). Under the
  earlier key `proves`, they are in the earlier form only.
* the key `record` is `sourceRecordFormat`, or one of `olderSourceRecordFormats` or absent in a
  record of an older format. Any other value is an error.
* the standing, its theorems, the trusted libraries and the mark `refused` are well formed
  (`standingOk`). A standing `proved`, and in a
  record of an older format a standing `linked` or `conditional`, reads as `unchecked`
  (`readStanding`). A record that writes `unchecked` is refused.
* `module`, `decl`, `file`, `line`, `column` and `version` must be present, and `module` and `decl`
  have the shape of a Lean name (`nameShaped`). -/
def Source.ofFields (kvs : Array (String × String)) : Except String Source := do
  let mut seen : Array String := #[]
  for (k, v) in kvs do
    if keys.contains k || k == oldTheoremsKey then
      if seen.contains k then throw s!"the key {k} occurs twice"
      if v.utf8ByteSize > maxField then throw s!"the value of {k} is too long"
      if !v.all xmlChar then throw s!"the value of {k} has a character XML cannot carry"
      seen := seen.push k
  let find := fun (k : String) => (kvs.find? (·.1 == k)).map (·.2)
  let req := fun (k : String) => match find k with
    | some v => Except.ok v
    | none => Except.error s!"the key {k} is missing"
  let num := fun (k : String) => do
    let v ← req k
    if v.isEmpty || v.length > 9 || !v.all Char.isDigit then
      throw s!"the value of {k} is not a number"
    return v.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  let fp := find "fingerprint"
  if let some f := fp then
    if !isFingerprint f then throw "the fingerprint is not 64 lowercase hexadecimal digits"
  let checker := find "checker"
  if let some c := checker then
    if !isFingerprint c then throw "the checker is not 64 lowercase hexadecimal digits"
  let m ← req "module"
  let d ← req "decl"
  unless nameShaped m && nameShaped d do
    throw "the module or the declaration does not have the shape of a Lean name"
  let f ← req "file"
  let l ← num "line"
  let c ← num "column"
  let v ← req "version"
  let olderFormat ← match find "record" with
    | none => pure true
    | some r =>
      if r == sourceRecordFormat then pure false
      else if olderSourceRecordFormats.contains r then pure true
      else throw s!"the record format {r} is unknown"
  let rich := (find "record").any richSourceRecordFormats.contains
  if checker.isSome && olderFormat && !rich then
    throw "a record of an older format names no checker"
  if find "standing" == some "unchecked" then
    throw "the standing unchecked is what a reader gives an older record; no writer writes it"
  let standing := (find "standing").map (readStanding · olderFormat rich)
  let theorems ← match find "theorems", find oldTheoremsKey with
    | some t, none => some <$> theoremsOfText t
    | none, some t => some <$> theoremsOfSpaced t
    | none, none => pure none
    | some _, some _ => throw s!"the keys theorems and {oldTheoremsKey} occur together"
  let trusted ← match find "trusted" with
    | some t => some <$> theoremsOfText t
    | none => pure none
  let refused ← match find "refused" with
    | some "true" => pure true
    | some v => throw s!"the value of refused is {v}, not true"
    | none => pure false
  if !standingOk standing theorems olderFormat trusted refused rich then
    throw "the standing is not linked, linked-floating, partial or conditional with its theorems, \
      or illustration without any"
  let motion ← match find "motion" with
    | some t => match MotionSummary.ofText? t with
      | some mo => pure (some mo)
      | none => throw "the record of the motion is malformed"
    | none => pure none
  return { module := m, decl := d, file := f, line := l, column := c, repo := find "repo",
           commit := find "commit", version := v, fingerprint := fp, checker, standing, theorems,
           trusted, refused, motion, olderFormat }

/-- `url` if it is safe to offer as a link, or else `none`. A safe `url` satisfies these conditions:

* it starts with `http://` or `https://` (lowercase), and has something after that
* it is at most `maxField` bytes
* it has printable ASCII only (`U+0021 … U+007E`), without `"`, `'`, `` ` ``, `<`, `>` and `\`.

Anything else, including a `javascript:` or `data:` URL, is refused. Characters outside ASCII must
be percent-encoded. -/
def safeLink? (url : String) : Option String :=
  let rest := if url.startsWith "https://" then some (url.drop 8)
    else if url.startsWith "http://" then some (url.drop 7) else none
  match rest with
  | some r =>
    if !r.isEmpty && url.utf8ByteSize ≤ maxField &&
        url.toList.all (fun c => 0x21 ≤ c.val && c.val ≤ 0x7E && !"\"'`<>\\".toList.contains c)
    then some url else none
  | none => none

/-- True if a character must not reach a terminal or a log as it is. These characters are:

* the C0 and C1 control characters and `U+007F`
* the line and paragraph separators `U+2028`, `U+2029` and `U+0085`
* the bidirectional formatting characters (`U+061C`, `U+200E`, `U+200F`, `U+202A` to `U+202E`,
  `U+2066` to `U+2069`)
* the invisible formatting characters `U+00AD`, `U+034F`, `U+115F`, `U+1160`, `U+17B4`, `U+17B5`,
  `U+180B` to `U+180F`, `U+200B` to `U+200D`, `U+2060` to `U+2064`, `U+3164`, `U+FE00` to `U+FE0F`,
  `U+FEFF`, `U+FFA0` and `U+FFF9` to `U+FFFB`.

Each of these can start a terminal escape, end a line, reorder or hide text. -/
def unsafeChar (c : Char) : Bool :=
  let v := c.val
  v < 0x20 || (0x7F ≤ v && v ≤ 0x9F) || v == 0xAD || v == 0x34F || v == 0x61C || v == 0x115F ||
    v == 0x1160 || v == 0x17B4 || v == 0x17B5 || (0x180B ≤ v && v ≤ 0x180F) ||
    (0x200B ≤ v && v ≤ 0x200F) || (0x2028 ≤ v && v ≤ 0x202E) || (0x2060 ≤ v && v ≤ 0x2064) ||
    (0x2066 ≤ v && v ≤ 0x2069) || v == 0x3164 || (0xFE00 ≤ v && v ≤ 0xFE0F) || v == 0xFEFF ||
    v == 0xFFA0 || (0xFFF9 ≤ v && v ≤ 0xFFFB)

/-- The text with every `unsafeChar` and the backslash written as escapes (`\n`, `\r`, `\t`, `\\`,
`\u{..}` in hexadecimal), to show untrusted text on one line. The result has no `unsafeChar`, so it
cannot move the cursor, start a new line, reorder or hide what follows. The command-line tools pass
every string that comes from their input through it before they print it. -/
def escapeControl (s : String) : String :=
  s.foldl (init := "") fun out c =>
    if c == '\n' then out ++ "\\n" else if c == '\r' then out ++ "\\r"
    else if c == '\t' then out ++ "\\t" else if c == '\\' then out ++ "\\\\"
    else if unsafeChar c then
      out ++ "\\u{" ++ String.ofList (Nat.toDigits 16 c.val.toNat) ++ "}"
    else out.push c

/-! ### Bytes -/

/-- The first index at or after `start` where `pat` occurs in `d`. -/
def findBytes (d pat : ByteArray) (start : Nat := 0) : Option Nat := Id.run do
  if pat.size == 0 || d.size < pat.size then return none
  let first := Png.byteAt pat 0
  for i in [start:d.size - pat.size + 1] do
    if Png.byteAt d i == first && d.extract i (i + pat.size) == pat then return some i
  return none

/-- True if `d` has `pat` at index `i`. -/
def hasAt (d : ByteArray) (i : Nat) (pat : String) : Bool :=
  let p := pat.toUTF8
  i + p.size ≤ d.size && d.extract i (i + p.size) == p

/-- True if the byte is XML whitespace. -/
def isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

/-! ### SVG -/

/-- The elements of the source information: `<title>` (the declaration), `<desc>` and
`<metadata>` with the `pilean:source` element. -/
def Source.svgNodes (s : Source) : Array Svg.Node :=
  let attrs := #[("xmlns:pilean", svgNamespace)] ++ s.fields
  #[Svg.el "title" #[] #[.text s.decl],
    Svg.el "desc" #[] #[.text s!"Generated by {s.decl} in {s.file}:{s.line} with PILean \
      {s.version}"],
    Svg.el "metadata" #[] #[Svg.el "pilean:source" attrs]]

/-- The end index of the `>` of the tag whose text starts at `i`, skipping quoted values. -/
def tagEnd (d : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mut quote : UInt8 := 0
  for j in [i:d.size] do
    let b := Png.byteAt d j
    if quote != 0 then
      if b == quote then quote := 0
    else if b == 34 || b == 39 then quote := b
    else if b == 62 then return some j
  return none

/-- The index just after the root's leading `title` element and the `desc` element after it. This
applies when the root's first child is a `title` (or a `desc`). Otherwise it is `e`, the end of the
root's tag.
-/
def afterLeadingTitle (d : ByteArray) (e : Nat) : Nat := Id.run do
  let skip := fun (i : Nat) => Id.run do
    let mut j := i
    for _ in [0:d.size] do
      if j < d.size && (Png.byteAt d j == 32 || Png.byteAt d j == 10 || Png.byteAt d j == 13 ||
          Png.byteAt d j == 9) then j := j + 1
      else break
    return j
  let element := fun (i : Nat) (name : String) =>
    let j := skip i
    if (d.extract j (j + name.length + 2)) == ("<" ++ name ++ ">").toUTF8 then
      (findBytes d ("</" ++ name ++ ">").toUTF8 j).map (· + name.length + 3)
    else none
  let mut pos := e + 1
  if let some p := element pos "title" then pos := p
  if let some p := element pos "desc" then pos := p
  return pos - 1

/-- `svg` with the source information as children of the root element, indented like the writer's
output. They are the first children, or come after the root's leading `title` and `desc` when the
document has them. These are a motion's own title, which then stays the picture's accessible name,
the first `title` child of the root. Fails if the text has no `<svg ` root tag or already has a
source. -/
def withSourceSvg (svg : String) (s : Source) : Except String String := do
  s.validate
  let d := svg.toUTF8
  if (findBytes d "<pilean:source".toUTF8).isSome then throw "the SVG already has a source"
  let some i := findBytes d "<svg ".toUTF8 | throw "no <svg root element"
  let some e := tagEnd d (i + 5) | throw "the <svg tag is not closed"
  let nodes := "\n".intercalate ((s.svgNodes.map (Svg.render 2)).toList)
  let out :=
    if Png.byteAt d (e - 1) == 47 then
      d.extract 0 (e - 1) ++ ">\n".toUTF8 ++ nodes.toUTF8 ++ "\n</svg>".toUTF8 ++
        d.extract (e + 1) d.size
    else
      let at_ := afterLeadingTitle d e
      d.extract 0 (at_ + 1) ++ "\n".toUTF8 ++ nodes.toUTF8 ++ d.extract (at_ + 1) d.size
  match String.fromUTF8? out with
  | some o => return o
  | none => throw "the SVG is not valid UTF-8"

/-- The value of the character reference or entity `name` (the text between `&` and `;`). -/
def entityValue (name : String) : Option Char :=
  match name with
  | "amp" => some '&' | "lt" => some '<' | "gt" => some '>' | "quot" => some '"'
  | "apos" => some '\''
  | _ =>
    if name.startsWith "#x" then
      let h := (name.drop 2).toString
      if h.isEmpty || h.length > 6 || !h.all Char.isHexDigit then none
      else
        let n := h.foldl (fun n c =>
          16 * n + (if c.isDigit then c.toNat - 48 else (c.toLower.toNat - 87))) 0
        (if n ≤ 0x10FFFF && n != 0 then (Char.ofNat n) else none)
    else if name.startsWith "#" then
      let h := (name.drop 1).toString
      if h.isEmpty || h.length > 7 || !h.all Char.isDigit then none
      else
        let n := h.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
        (if n ≤ 0x10FFFF && n != 0 then (Char.ofNat n) else none)
    else none

/-- The attribute value `raw` (UTF-8 bytes) with entities and character references replaced. Fails
on a `<`, an unknown or unterminated entity, a character XML cannot carry, or a result above
`maxField` bytes. -/
def unescapeAttr (raw : ByteArray) : Except String String := do
  let mut out := ByteArray.empty
  let mut i := 0
  for _ in [0:raw.size + 1] do
    if i ≥ raw.size then break
    let b := Png.byteAt raw i
    if b == 60 then throw "a < inside an attribute value"
    else if b == 38 then
      let some j := findBytes raw ";".toUTF8 i | throw "an unterminated entity"
      if j - i > 10 then throw "an unknown entity"
      let some name := String.fromUTF8? (raw.extract (i + 1) j) | throw "an unknown entity"
      let some c := entityValue name | throw "an unknown entity"
      if !xmlChar c then throw "a character reference to a character XML cannot carry"
      out := out ++ (String.singleton c).toUTF8
      i := j + 1
    else
      out := out.push b
      i := i + 1
    if out.size > maxField then throw "an attribute value is too long"
  match String.fromUTF8? out with
  | some v => return v
  | none => throw "an attribute value is not UTF-8"

/-- The attributes of the tag whose attribute list starts at `i`, and the index of its `>`. There
are at most 64 attributes. Every attribute is `name="value"` or `name='value'`, preceded by white
space. A repeated attribute name is an error. -/
def parseAttrs (d : ByteArray) (i : Nat) : Except String (Array (String × String) × Nat) := do
  let mut pos := i
  let mut out : Array (String × String) := #[]
  for _ in [0:d.size + 1] do
    while isSpace (Png.byteAt d pos) && pos < d.size do pos := pos + 1
    if pos ≥ d.size then throw "the tag is not closed"
    let b := Png.byteAt d pos
    if b == 62 then return (out, pos)
    if b == 47 && Png.byteAt d (pos + 1) == 62 then return (out, pos + 1)
    let start := pos
    while pos < d.size && !(isSpace (Png.byteAt d pos) || Png.byteAt d pos == 61 ||
        Png.byteAt d pos == 62 || Png.byteAt d pos == 47) do pos := pos + 1
    if pos == start then throw "a malformed attribute"
    let some name := String.fromUTF8? (d.extract start pos) | throw "a malformed attribute"
    while isSpace (Png.byteAt d pos) && pos < d.size do pos := pos + 1
    if Png.byteAt d pos != 61 then throw "an attribute without a value"
    pos := pos + 1
    while isSpace (Png.byteAt d pos) && pos < d.size do pos := pos + 1
    let q := Png.byteAt d pos
    if q != 34 && q != 39 then throw "an unquoted attribute value"
    let some e := findBytes d ⟨#[q]⟩ (pos + 1) | throw "an unterminated attribute value"
    if e - pos > 8 * maxField then throw "an attribute value is too long"
    let v ← unescapeAttr (d.extract (pos + 1) e)
    if out.any (·.1 == name) then throw s!"the attribute {name} occurs twice"
    if out.size ≥ 64 then throw "too many attributes"
    out := out.push (name, v)
    pos := e + 1
    let n := Png.byteAt d pos
    if !(isSpace n || n == 62 || n == 47) then throw "a malformed attribute list"
  throw "the tag is not closed"

/-- The fields of the one `pilean:source` element of an SVG document (as UTF-8 bytes), outside
comments, processing instructions and CDATA sections. None if there is no such element. Fails on a
second element, on an element whose `xmlns:pilean` is not `svgNamespace`, or on a malformed
attribute list. -/
def svgFields (d : ByteArray) : Except String (Option (Array (String × String))) := do
  let mut found : Option (Array (String × String)) := none
  let mut pos := 0
  for _ in [0:d.size + 1] do
    let some i := findBytes d "<".toUTF8 pos | break
    if hasAt d i "<!--" then
      let some j := findBytes d "-->".toUTF8 (i + 4) | break
      pos := j + 3
    else if hasAt d i "<![CDATA[" then
      let some j := findBytes d "]]>".toUTF8 (i + 9) | break
      pos := j + 3
    else if hasAt d i "<?" then
      let some j := findBytes d "?>".toUTF8 (i + 2) | break
      pos := j + 2
    else if hasAt d i "<pilean:source" && isSpace (Png.byteAt d (i + 14)) ||
        hasAt d i "<pilean:source/" then
      if found.isSome then throw "more than one pilean:source element"
      let (attrs, e) ← parseAttrs d (i + 14)
      if (attrs.find? (·.1 == "xmlns:pilean")).map (·.2) != some svgNamespace then
        throw "the pilean:source element is not in the PILean namespace"
      found := some (attrs.filter (·.1 != "xmlns:pilean"))
      pos := e + 1
    else
      let some e := tagEnd d (i + 1) | break
      pos := e + 1
  return found

/-! ### PNG and APNG -/

/-- The prefix of the keywords of the PNG chunks. -/
def pngPrefix : String := "PILean:"

/-- The `iTXt` chunks of the source, in writing order. -/
def Source.pngChunks (s : Source) : Except String ByteArray := do
  let mut out := ByteArray.empty
  for (k, v) in s.fields do
    let entry : Png.TextEntry := { keyword := pngPrefix ++ k, text := v, international := true }
    out := out ++ (← (Png.textChunk entry).mapError toString)
  return out

/-- The fields of the `iTXt` chunks with keyword `PILean:…` before the first `IDAT` of a PNG or APNG
file. Fails in these cases:

* the file is not a PNG, or ends before `IDAT`
* a source chunk has a wrong CRC, is compressed, has a text that is not UTF-8, or is larger than the
  field cap allows. -/
def pngFields (d : ByteArray) : Except String (Array (String × String)) := do
  if d.size < 8 || d.extract 0 8 != Png.pngSignature then throw "not a PNG file"
  let mut pos := 8
  let mut out : Array (String × String) := #[]
  let mut done := false
  for _ in [0:d.size / 12 + 1] do
    if pos + 8 > d.size then throw "the PNG file ends before its image data"
    let len := Png.getBe32 d pos
    let ty := d.extract (pos + 4) (pos + 8)
    if ty == "IDAT".toUTF8 || ty == "IEND".toUTF8 then done := true; break
    if len > 0x7FFFFFFF || pos + 12 + len > d.size then throw "a PNG chunk is truncated"
    let body := d.extract (pos + 8) (pos + 8 + len)
    if ty == "iTXt".toUTF8 && body.extract 0 7 == pngPrefix.toUTF8 then
      if len > 8 * maxField then throw "a source chunk is too large"
      let crc := Png.crcUpdate (Png.crcUpdate 0xFFFFFFFF ty) body ^^^ 0xFFFFFFFF
      if crc.toNat != Png.getBe32 d (pos + 8 + len) then throw "a source chunk has a wrong CRC"
      let some nul := (List.range body.size).find? (fun j => Png.byteAt body j == 0)
        | throw "a malformed source chunk"
      let some kw := String.fromUTF8? (body.extract 0 nul) | throw "a malformed source chunk"
      if Png.byteAt body (nul + 1) != 0 then throw "a compressed source chunk"
      let some l1 := (List.range' (nul + 3) (body.size - nul - 3)).find?
          (fun j => Png.byteAt body j == 0) | throw "a malformed source chunk"
      let some l2 := (List.range' (l1 + 1) (body.size - l1 - 1)).find?
          (fun j => Png.byteAt body j == 0) | throw "a malformed source chunk"
      let some v := String.fromUTF8? (body.extract (l2 + 1) body.size)
        | throw "a source chunk is not UTF-8"
      out := out.push ((kw.drop 7).toString, v)
    pos := pos + 12 + len
  if !done then throw "the PNG file ends before its image data"
  return out

/-- The PNG or APNG file `d` with the source as `iTXt` chunks directly after `IHDR`. Fails if
the file does not start with a signature and an `IHDR` chunk, or already has a source. -/
def withSourcePng (d : ByteArray) (s : Source) : Except String ByteArray := do
  s.validate
  if d.size < 33 || d.extract 0 8 != Png.pngSignature || Png.getBe32 d 8 != 13 ||
      d.extract 12 16 != "IHDR".toUTF8 then throw "not a PNG file with an IHDR chunk"
  if !(← pngFields d).isEmpty then throw "the PNG file already has a source"
  return d.extract 0 33 ++ (← s.pngChunks) ++ d.extract 33 d.size

/-! ### GIF -/

/-- The text of the GIF comment. Fails if a value has a line feed or a carriage return. -/
def Source.gifText (s : Source) : Except String ByteArray := do
  let mut out := (gifMagic ++ "\n").toUTF8
  for (k, v) in s.fields do
    if v.any (fun c => c == '\n' || c == '\r') then
      throw s!"the value of {k} has a line break, which a GIF comment cannot carry"
    out := out ++ s!"{k}={v}\n".toUTF8
  return out

/-- The comment extension that holds `text` in sub-blocks of at most 255 bytes. -/
def commentExtension (text : ByteArray) : ByteArray := Id.run do
  let mut out : ByteArray := ⟨#[0x21, 0xFE]⟩
  let mut pos := 0
  for _ in [0:text.size / 255 + 1] do
    if pos ≥ text.size then break
    let e := min text.size (pos + 255)
    out := (out.push (e - pos).toUInt8) ++ text.extract pos e
    pos := e
  return out.push 0

/-- The index just after the global color table of the GIF file `d`. Fails on a wrong header. -/
def gifBodyStart (d : ByteArray) (needs89a : Bool) : Except String Nat := do
  let sig := d.extract 0 6
  if d.size < 13 || !(sig == "GIF89a".toUTF8 || (!needs89a && sig == "GIF87a".toUTF8)) then
    throw "not a GIF file (a GIF89a file for writing)"
  let flags := (Png.byteAt d 10).toNat
  let n := if flags &&& 0x80 != 0 then 3 * (1 <<< ((flags &&& 7) + 1)) else 0
  if 13 + n > d.size then throw "the GIF file ends inside its colour table"
  return 13 + n

/-- The sub-blocks starting at `pos` joined, and the index after their terminator. The result is
cut off after `cap` bytes (the second component says it was). -/
def subBlocks (d : ByteArray) (pos cap : Nat) : Except String (ByteArray × Bool × Nat) := do
  let mut p := pos
  let mut out := ByteArray.empty
  let mut cut := false
  for _ in [0:d.size + 1] do
    if p ≥ d.size then throw "the GIF file is truncated"
    let n := (Png.byteAt d p).toNat
    if n == 0 then return (out, cut, p + 1)
    if p + 1 + n > d.size then throw "the GIF file is truncated"
    if out.size + n > cap then cut := true else out := out ++ d.extract (p + 1) (p + 1 + n)
    p := p + 1 + n
  throw "the GIF file is truncated"

/-- The fields of the `PILean source 1` comment before the first image of a GIF file. None if there
is no such comment. Fails on these:

* a truncated file
* an oversized source comment
* text that is not UTF-8, or has a carriage return (which the writer refuses)
* a second source comment. -/
def gifFields (d : ByteArray) : Except String (Option (Array (String × String))) := do
  let mut pos ← gifBodyStart d false
  let mut found : Option (Array (String × String)) := none
  for _ in [0:d.size + 1] do
    if pos ≥ d.size then throw "the GIF file is truncated"
    let b := Png.byteAt d pos
    if b == 0x21 then
      let label := Png.byteAt d (pos + 1)
      let cap := 16 * maxField
      let (data, cut, next) ← subBlocks d (pos + 2) cap
      let line1 := (gifMagic ++ "\n").toUTF8
      if label == 0xFE && (data.extract 0 line1.size == line1 ||
          (cut && data.extract 0 gifMagic.utf8ByteSize == gifMagic.toUTF8)) then
        if cut then throw "the source comment is too large"
        if found.isSome then throw "the GIF file has two source comments"
        let some text := String.fromUTF8? data | throw "the source comment is not UTF-8"
        if text.contains '\r' then throw "the source comment has a carriage return"
        let lines := (text.splitOn "\n").drop 1
        found := some ((lines.filterMap fun l =>
          match l.splitOn "=" with
          | k :: v :: rest => some (k, "=".intercalate (v :: rest))
          | _ => none).toArray)
      pos := next
    else return found
  return found

/-- The GIF89a file `d` with the source as a comment extension after the global color table.
Fails if the file is not a GIF89a file or a value has a line break. -/
def withSourceGif (d : ByteArray) (s : Source) : Except String ByteArray := do
  s.validate
  let start ← gifBodyStart d true
  if (← gifFields d).isSome then throw "the GIF file already has a source"
  return d.extract 0 start ++ commentExtension (← s.gifText) ++ d.extract start d.size

/-! ### PDF -/

/-- The prefix of the keys of the information dictionary's source fields. -/
def pdfPrefix : String := "PILean:"

/-- The source fields of a PDF file's information dictionary (the newest trailer's `/Info`, keys
`/PILean:…`). None if the file has no information dictionary or no such key. Fails if the file is
not a PDF file with a classic cross-reference table that the bounded reader can read
(`Pdf.readXref`). Also fails if a source value is not a text string (`Pdf.textString?`). -/
def pdfFields (d : ByteArray) : Except String (Option (Array (String × String))) := do
  let x ← Pdf.readXref {} d
  match ← Pdf.infoDict? {} d x with
  | some (.dict kvs) =>
    let ours := kvs.filter (·.1.startsWith pdfPrefix)
    if ours.isEmpty then return none
    let mut out : Array (String × String) := #[]
    for (k, v) in ours do
      let .str b := v | throw s!"the value of {k} is not a string"
      if b.size > 2 * maxField + 2 then throw s!"the value of {k} is too long"
      let some t := Pdf.textString? b | throw s!"the value of {k} is not a text string"
      out := out.push ((k.drop pdfPrefix.length).toString, t)
    return some out
  | _ => return none

/-- The information dictionary of a source: `/Title` (the declaration), `/Producer` (PILean and
its version) and one `/PILean:key` per field, each a text string. -/
def Source.pdfInfo (s : Source) : Pdf.Obj :=
  .dict (#[("Title", .str (Pdf.utf16Text s.decl)),
    ("Producer", .str (Pdf.utf16Text s!"PILean {s.version}"))] ++
    s.fields.map fun (k, v) => (pdfPrefix ++ k, .str (Pdf.utf16Text v)))

/-- The PDF file `d` with the source as its information dictionary, added by an incremental update.
The update has these parts:

* the object (numbered `/Size`)
* a cross-reference section with it
* a trailer with `/Size`, `/Root`, `/Info`, `/Prev` and `/ID`. In `/ID`, the first string is kept,
  and the second is the first 16 bytes of the SHA-256 of the file and the object.

Fails if the file cannot be read by the bounded reader, its trailer has no `/Size` or `/Root`, or it
already has a source. -/
def withSourcePdf (d : ByteArray) (s : Source) : Except String ByteArray := do
  s.validate
  let x ← Pdf.readXref {} d
  if (← pdfFields d).isSome then throw "the PDF file already has a source"
  let some n := (x.trailer.get? "Size").bind Pdf.Value.nat? | throw "the trailer has no /Size"
  let some (.ref r g) := x.trailer.get? "Root" | throw "the trailer has no /Root"
  let some prev := x.sections[0]? | throw "no cross-reference section"
  let body := d ++ (if Png.byteAt d (d.size - 1) == 10 then .empty else "\n".toUTF8)
  let off := body.size
  let obj := s!"{n} 0 obj\n{s.pdfInfo.write}\nendobj\n".toUTF8
  let first := match x.trailer.get? "ID" with
    | some (.arr #[.str a, _]) => a
    | _ => (Sha256.hash d).extract 0 16
  let second := (Sha256.hash (body ++ obj)).extract 0 16
  let xref := off + obj.size
  let tail := s!"xref\n{n} 1\n{Pdf.pad10 off} 00000 n \ntrailer\n<< /Size {n + 1} /Root {r} {g} R \
    /Info {n} 0 R /Prev {prev} /ID [{Pdf.hexString first} {Pdf.hexString second}] >>\n\
    startxref\n{xref}\n%%EOF\n"
  return body ++ obj ++ tail.toUTF8

/-! ### Dispatch -/

/-- The format of `d`: a PNG, a GIF, a PDF (`%PDF-` first), or an SVG document (anything else with
`<svg`). It is `none` otherwise. -/
def Source.format? (d : ByteArray) : Option String :=
  if d.extract 0 8 == Png.pngSignature then some "png"
  else if d.extract 0 4 == "GIF8".toUTF8 then some "gif"
  else if d.extract 0 5 == "%PDF-".toUTF8 then some "pdf"
  else if (findBytes d "<svg".toUTF8).isSome then some "svg" else none

/-- The source of an image file, found by its signature. The formats are PNG and APNG (`iTXt`), GIF
(comment), PDF (information dictionary), and SVG (UTF-8 text with an `<svg` tag and a
`pilean:source` element). Fails with a message in these cases:

* the input is above `maxInput` bytes
* it is not one of these formats
* it is damaged where the source is expected
* it has no source
* the source is invalid (see `Source.ofFields`).

Never runs or follows anything that it reads. -/
def Source.read? (d : ByteArray) : Except String Source := do
  if d.size > maxInput then throw "the input is too large"
  match Source.format? d with
  | some "png" =>
    let kvs ← pngFields d
    if kvs.isEmpty then throw "the PNG file has no PILean source chunks"
    Source.ofFields kvs
  | some "gif" =>
    match ← gifFields d with
    | some kvs => Source.ofFields kvs
    | none => throw "the GIF file has no PILean source comment"
  | some "pdf" =>
    match ← pdfFields d with
    | some kvs => Source.ofFields kvs
    | none => throw "the PDF file has no PILean source in its information dictionary"
  | some _ =>
    if !ByteArray.validateUTF8 d then throw "the SVG file is not valid UTF-8"
    match ← svgFields d with
    | some kvs => Source.ofFields kvs
    | none => throw "the SVG file has no pilean:source element"
  | none => throw "not a PNG, GIF, PDF or SVG file"

/-- The source inserted into an image file of any of the formats (PNG and APNG, GIF, PDF, SVG as
UTF-8 text), found by its signature. See `withSourcePng`, `withSourceGif`, `withSourcePdf` and
`withSourceSvg`. -/
def withSource (d : ByteArray) (s : Source) : Except String ByteArray :=
  match Source.format? d with
  | some "png" => withSourcePng d s
  | some "gif" => withSourceGif d s
  | some "pdf" => withSourcePdf d s
  | some _ =>
    match String.fromUTF8? d with
    | some t => (withSourceSvg t s).map String.toUTF8
    | none => .error "the SVG file is not valid UTF-8"
  | none => .error "not a PNG, GIF, PDF or SVG file"

/-! ### Showing -/

/-- What `pilean-info` prints for a source record of an older format, after its fields. -/
def olderRecordLine : String :=
  s!"record: an older format, not {sourceRecordFormat}; a standing that it wrote linked, \
    partial, conditional or proved is read as unchecked"

/-- The keys of a record that hold what the build recorded of a figure's standing. `pilean-info`
marks each as recorded, not checked: it reads the record and checks no theorem. -/
def standingKeys : List String := ["checker", "standing", "theorems", "trusted", "refused"]

/-- The lines `key: value` of the source in a file, one per field, with control characters in values
shown as escapes (`escapeControl`). Each line of `standingKeys` ends with `(recorded by the build,
not checked here)`. A record of an older format ends with `olderRecordLine`. This is what
`lake exe pilean-info` prints. Fails as `Source.read?` does. -/
def infoLines (d : ByteArray) : Except String (Array String) := do
  let s ← Source.read? d
  let older := if s.olderFormat then #[olderRecordLine] else #[]
  return s.fields.map (fun (k, v) => k ++ ": " ++ escapeControl v ++
    if standingKeys.contains k then " (recorded by the build, not checked here)" else "") ++ older

end PILean.Trust
