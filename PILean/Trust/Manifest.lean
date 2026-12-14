/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Json
import PILean.Trust.Fingerprint

/-!
# The manifest of a build

`manifest.json` lists the files that `pilean-build` wrote: one `ManifestEntry` per file, sorted by
path. `ManifestEntry.toJson` writes an entry, and `Manifest.parse` reads a manifest back. The reader
treats it as untrusted:

* every key must be present with a value of the correct type
* the paths must be safe (`safePath`)
* the numbers of entries and of bytes are bounded.

## Main definitions

* `ManifestEntry`, `Manifest.render`, `Manifest.parse`
* `motionKeyProblem?`: the key stills a motion's manifest entries must list
* `sanitize`, `safePath`, `outputPath`: the file names
-/

namespace PILean.Trust

/-- The name of the manifest file in the output directory. -/
def manifestName : String := "manifest.json"

/-- The value of the manifest's `format` key. In this format, the theorems of a linked figure are a
JSON array of strings, and a standing is `linked`, `linked-floating`, `partial`, `conditional` or
`illustration`. The files of a motion record it (the keys `kind`, `keys`, `cycle`,
`captions`, `checks`, `errorsLeft` and `narrow`). An entry with a key that the format does not have
is refused. The standings `linked`, `partial` and `conditional` are given as the check classifies
the linked theorems, by the rules that `docs/TRUST.md` states. An entry names the libraries that
PILean trusted for them (`trusted`), each with its Lake package, marks an illustration whose linked
theorems the check refused (`refused`), and names the checker that gave the standing (`checker`).
The files of one declaration record the same standing, theorems, libraries, mark and checker. -/
def manifestFormat : String := "pilean-manifest-9"

/-- The format before the standing `linked-floating` and the refusal of the features that hide a
mark, which `Manifest.parse` reads too. It has the same entries. Its standings with theorems
(`linked`, `partial`, `conditional`) read as `unchecked` (`readStanding` with `rich`); its trusted
libraries, marks `refused` and checkers are read. -/
def richManifestFormat : String := "pilean-manifest-8"

/-- The format before the standing `partial`, which `Manifest.parse` reads too. It has the same
entries. Its standings `linked` and `conditional` read as `unchecked` (`readStanding`). -/
def twoStandingManifestFormat : String := "pilean-manifest-5"

/-- The format before the checks of `figure_links` of `twoStandingManifestFormat`, which
`Manifest.parse` reads too. It has the same entries. Its standings `linked` and `conditional` read
as `unchecked` (`readStanding`). -/
def motionManifestFormat : String := "pilean-manifest-4"

/-- The format before motions, which `Manifest.parse` reads too. It has the same entries without the
keys of a motion. Other keys are ignored, as its reader ignored them. Its standings `linked` and
`conditional` read as `unchecked`. -/
def previousManifestFormat : String := "pilean-manifest-3"

/-- The earlier format of the manifests, which `Manifest.parse` reads too. It has the same entries,
with the theorems of a linked figure as one string of names separated by single spaces. Its
standings `linked` and `conditional` read as `unchecked`. -/
def spacedManifestFormat : String := "pilean-manifest-2"

/-- The format of the manifests that the first writer made, which `Manifest.parse` reads too. It is
as `spacedManifestFormat`, but the standing of a figure with a linked theorem is written `proved`,
and its theorems are under the key `proves`. These are read as `unchecked` and `theorems`. -/
def oldManifestFormat : String := "pilean-manifest-1"

/-- The most entries of a build or of a manifest. -/
def maxEntries : Nat := 4096

/-- The most files a manifest lists (a figure can have several outputs). -/
def maxManifestFiles : Nat := 65536

/-- The largest output file, in bytes (64 MiB). It is the largest file whose source record
`Source.read?` reads (`maxInput`), so that every file that a build writes can be verified. The
builder holds the finished file, source record included, to this limit. -/
def maxOutputBytes : Nat := maxInput

/-- True if the PNG file `d` is animated: an `acTL` chunk comes before its first `IDAT` chunk. Only
the chunk lengths and types are read. It is none if the walk does not reach an `IDAT` chunk. -/
def pngAnimated? (d : ByteArray) : Option Bool := Id.run do
  let mut pos := 8
  for _ in [0:d.size / 12 + 1] do
    if pos + 12 > d.size then return none
    let len := Png.getBe32 d pos
    let ty := d.extract (pos + 4) (pos + 8)
    if ty == "acTL".toUTF8 then return some true
    if ty == "IDAT".toUTF8 then return some false
    pos := pos + 12 + len
  return none

/-- The manifest's name for the format of the bytes `d`, read from them. It is `svg`, `gif`, `pdf`,
`png`, or `apng` for a PNG file with an `acTL` chunk before its image data. `Source.format?` tells
the signatures apart, and `pngAnimated?` tells the two kinds of PNG apart. It is none if it is none
of these. -/
def detectedFormat? (d : ByteArray) : Option String :=
  match Source.format? d with
  | some "png" => (pngAnimated? d).map fun a => if a then "apng" else "png"
  | f => f

/-- A file of a build, as the manifest lists it. -/
structure ManifestEntry where
  /-- The path relative to the output directory, with `/` as separator. -/
  path : String
  /-- The format: `svg`, `png`, `apng`, `gif` or `pdf`. -/
  format : String
  /-- The size of the file in bytes. -/
  bytes : Nat
  /-- The SHA-256 of the file's bytes, in hexadecimal. -/
  sha256 : String
  /-- The fingerprint recorded in the file. -/
  fingerprint : String
  /-- The module of the declaration that draws the figure. -/
  module : String
  /-- The declaration's name. -/
  decl : String
  /-- The declaration's file, relative to the repository. -/
  file : String
  /-- The declaration's line. -/
  line : Nat
  /-- The declaration's column. -/
  column : Nat
  /-- The version of PILean. -/
  version : String
  /-- The checker recorded in the file (`Source.checker`), if it records one. -/
  checker : Option String := none
  /-- The repository, if the build was given one. -/
  repo : Option String := none
  /-- The commit, if the build was given one. -/
  commit : Option String := none
  /-- For an SVG file that a page can put inline. It holds the light colors (`#rrggbb`) paired with
  the dark ones that the page's dark theme restyles them to (`Output.theme`). It is empty
  otherwise. -/
  darkColours : Array (String × String) := #[]
  /-- The tint opacities paired the same way. -/
  darkOpacities : Array (String × String) := #[]
  /-- The figure's standing recorded in the file (`linked`, `linked-floating`, `partial`,
  `conditional` or `illustration`, or `unchecked` as `readStanding` reads an older format), if it
  has one. -/
  standing : Option String := none
  /-- The theorems of the figure's standing recorded in the file, by full name, in order. -/
  theorems : Option (Array String) := none
  /-- The libraries that PILean trusted for those theorems, recorded in the file
  (`Source.trusted`). -/
  trusted : Option (Array String) := none
  /-- True for an illustration whose linked theorems the check refused (`Source.refused`). -/
  refused : Bool := false
  /-- True if the entry was read from a manifest of a format before `manifestFormat`. Its standing
  `linked`, `conditional` or `proved` reads as `unchecked` (`readStanding`). -/
  olderFormat : Bool := false
  /-- For a file of a motion: its record (`Output.motion`, the same as the file's source record
  holds). It is written as the keys `kind` (`motion`), `keys`, `cycle`, `captions`, `checks`,
  `errorsLeft` and `narrow`. It also has `stills` when some key is not a still. -/
  motion : Option MotionSummary := none
  /-- The warnings that the build printed for the file's figure (`Output.problems`: the problems
  of its checks that do not stop it, and the warnings of its text engine), at most
  `maxManifestWarnings`, each at most `maxField` bytes. Empty for a file without any, and in a
  manifest of an older format. -/
  warnings : Array String := #[]
deriving BEq, Repr, Inhabited

/-- The most warnings of one entry of a manifest. -/
def maxManifestWarnings : Nat := 64

/-- The warnings `ws` as an entry records them: the first `maxManifestWarnings`, each cut to
`maxField` bytes at a character. -/
def manifestWarnings (ws : Array String) : Array String :=
  (ws.extract 0 maxManifestWarnings).map fun w =>
    if w.utf8ByteSize ≤ maxField then w
    else w.toList.foldl (init := "") fun acc c =>
      if (acc.push c).utf8ByteSize ≤ maxField then acc.push c else acc

/-- The keys an entry of a manifest of the format `manifestFormat` can have. -/
def manifestKeys : Array String :=
  #["path", "format", "bytes", "sha256", "fingerprint", "module", "decl", "file", "line", "column",
    "version", "checker", "repo", "commit", "darkColours", "darkOpacities", "standing", "theorems",
    "trusted", "refused", "kind", "keys", "cycle", "captions", "checks", "errorsLeft", "narrow",
    "stills", "warnings"]

/-- True if `c` is a character that a file name can have: a letter, a digit, `.`, `_`, `-`. All are
ASCII. -/
def nameChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '.' || c == '_' ||
    c == '-'

/-- The string with every other character replaced by `_`. -/
def sanitize (s : String) : String := s.map fun c => if nameChar c then c else '_'

/-- True if a manifest path is safe to join to a directory. It must be not empty, and not longer
than 1024 bytes. It has only the characters of `nameChar` and `/`. No component is empty, `.` or
`..`. Thus it is not absolute and does not climb, and it has no backslash and no drive letter. -/
def safePath (p : String) : Bool :=
  !p.isEmpty && p.utf8ByteSize ≤ 1024 && p.all (fun c => nameChar c || c == '/') &&
    (p.splitOn "/").all fun c => !c.isEmpty && c != "." && c != ".."

/-- The path of an output below the output directory. It has the module's components as directories
(dots as slashes). Then it has the declaration (without the module as a prefix) and the output's
suffix as the file stem, and the format's extension. Everything outside `nameChar` is replaced, and
the result must be `safePath`. -/
def outputPath (e : SourceData) (o : Output) : Except String String := do
  let decl := if e.decl.startsWith (e.module ++ ".") then
      (e.decl.drop (e.module.length + 1)).toString else e.decl
  let dirs := (e.module.splitOn ".").map sanitize
  let stem := sanitize decl ++ sanitize o.name ++ "." ++ o.format.ext
  let p := "/".intercalate (dirs ++ [stem])
  if safePath p then return p
  else throw s!"the output of {e.module}.{e.decl} has no safe file name"

/-- The manifest text of an entry: one line, keys in a fixed order, strings escaped. -/
def ManifestEntry.render (m : ManifestEntry) : String :=
  let s := fun (k v : String) => s!"\"{k}\":\"{Json.escape v}\""
  let n := fun (k : String) (v : Nat) => s!"\"{k}\":{v}"
  let opt := fun (k : String) (v : Option String) =>
    match v with | some v => [s k v] | none => []
  let pairs := fun (k : String) (v : Array (String × String)) =>
    if v.isEmpty then [] else
      [s!"\"{k}\":[" ++ ",".intercalate (v.toList.map fun (a, b) =>
        s!"[\"{Json.escape a}\",\"{Json.escape b}\"]") ++ "]"]
  "{" ++ ",".intercalate ([s "path" m.path, s "format" m.format, n "bytes" m.bytes,
    s "sha256" m.sha256, s "fingerprint" m.fingerprint, s "module" m.module, s "decl" m.decl,
    s "file" m.file, n "line" m.line, n "column" m.column, s "version" m.version] ++
    opt "checker" m.checker ++ opt "repo" m.repo ++ opt "commit" m.commit ++
    pairs "darkColours" m.darkColours ++ pairs "darkOpacities" m.darkOpacities ++
    opt "standing" m.standing ++
    (match m.theorems with
      | some ts => [s!"\"theorems\":[" ++
          ",".intercalate (ts.toList.map fun t => s!"\"{Json.escape t}\"") ++ "]"]
      | none => []) ++
    (match m.trusted with
      | some ts => [s!"\"trusted\":[" ++
          ",".intercalate (ts.toList.map fun t => s!"\"{Json.escape t}\"") ++ "]"]
      | none => []) ++
    (if m.refused then ["\"refused\":true"] else []) ++
    (match m.motion with
      | some mo => [s "kind" "motion", n "keys" mo.keys, s "cycle" (cycleText mo.cycle),
          n "captions" mo.captions, s "checks" mo.checks,
          n "errorsLeft" mo.errorsLeft, s!"\"narrow\":{if mo.narrow then "true" else "false"}"] ++
          (match mo.stills with
            | some ks => [s!"\"stills\":[{",".intercalate (ks.toList.map toString)}]"]
            | none => [])
      | none => []) ++
    (if m.warnings.isEmpty then [] else
      [s!"\"warnings\":[" ++
        ",".intercalate (m.warnings.toList.map fun w => s!"\"{Json.escape w}\"") ++ "]"])) ++ "}"

/-- The manifest text of a list of entries (in the given order). -/
def Manifest.render (es : Array ManifestEntry) : String :=
  "{\"format\":\"" ++ manifestFormat ++ "\",\"files\":[" ++
    (if es.isEmpty then "" else "\n  " ++ ",\n  ".intercalate (es.toList.map (·.render)) ++ "\n") ++
    "]}\n"

/-- The entry that a JSON object of a manifest describes. These rules apply:

* Every key must be there with a string or a number as its kind, with some exceptions. The
  exceptions are `repo`, `commit`, the color pairs, `standing` and `theorems` (or `proves`, read as
  `theorems`), and the keys of a motion.
* The hashes are in the form of `isFingerprint`.
* The format is one of `svg`, `png`, `apng`, `gif`, `pdf`.
* The path is `safePath`.
* The module and the declaration have the shape of a Lean name (`nameShaped`).
* The standing with its theorems is well formed (`standingOk`). A standing `proved`, and with
  `older` a standing `linked` or `conditional`, reads as `unchecked` (`readStanding`). An entry
  that writes `unchecked` is refused.

The theorems are an array of strings when `spaced` is false (`manifestFormat`,
`twoStandingManifestFormat`, `motionManifestFormat` and `previousManifestFormat`). They are one
string of names separated by single spaces when it is true (the earlier formats,
`theoremsOfSpaced`). With `current` (`manifestFormat`, `twoStandingManifestFormat` and
`motionManifestFormat`), a key outside `manifestKeys` is refused, and the keys of a motion are
read:

* `kind` is absent or `motion`.
* With `motion`, the number of keys (at least one) and of captions must be there. So must the cycle
  (`cycleOfText?`) and the check level (`fail`, `warn` or `ignore`). So must `errorsLeft` (a number,
  `0` at the level `fail`) and `narrow` (a boolean). `stills` (a list of keys that `stillsOk`
  accepts) can be there.
* Without `motion`, none of them can be there.

The earlier formats have no motion, and their other keys are ignored. -/
def ManifestEntry.ofJson (j : Json) (spaced : Bool := false) (current : Bool := false)
    (older : Bool := false) (rich : Bool := false) : Except String ManifestEntry := do
  if current then
    if let .obj kvs := j then
      if let some (k, _) := kvs.find? (!manifestKeys.contains ·.1) then
        throw s!"the key {k} is not one of this format"
  let str := fun (k : String) => do
    match j.get? k with
    | some (.str s) => return s
    | _ => throw s!"the key {k} must be a string"
  let num := fun (k : String) => do
    match j.get? k with
    | some (.num n) => return n
    | _ => throw s!"the key {k} must be a number"
  let opt := fun (k : String) => do
    match j.get? k with
    | none => return none
    | some (.str s) => return some s
    | _ => throw s!"the key {k} must be a string"
  let pairs := fun (k : String) => do
    match j.get? k with
    | none => return #[]
    | some (.arr xs) => xs.mapM fun
      | .arr #[.str a, .str b] => return (a, b)
      | _ => throw s!"the key {k} must be a list of pairs of strings"
    | _ => throw s!"the key {k} must be a list of pairs of strings"
  let theorems ← match j.get? "theorems", j.get? oldTheoremsKey, spaced with
    | some (.str t), none, true => some <$> theoremsOfSpaced t
    | none, some (.str t), true => some <$> theoremsOfSpaced t
    | some (.arr xs), none, false => some <$> xs.mapM fun
      | .str t => pure t
      | _ => throw "the key theorems must be a list of strings"
    | none, none, _ => pure none
    | some _, some _, _ => throw s!"the keys theorems and {oldTheoremsKey} occur together"
    | none, some _, false => throw s!"the key {oldTheoremsKey} belongs to an earlier format"
    | _, _, true => throw "the key theorems must be a string in this format"
    | _, _, false => throw "the key theorems must be a list of strings"
  let trusted ← if !current then pure none else match j.get? "trusted" with
    | none => pure none
    | some (.arr xs) => some <$> xs.mapM fun
      | .str t => pure t
      | _ => throw "the key trusted must be a list of strings"
    | some _ => throw "the key trusted must be a list of strings"
  let warnings ← match j.get? "warnings" with
    | none => pure #[]
    | some (.arr xs) =>
      if older then throw "the key warnings is not one of this format"
      if xs.size > maxManifestWarnings then throw "the entry has too many warnings"
      xs.mapM fun
        | .str w =>
          if w.utf8ByteSize > maxField || !w.all xmlChar then
            throw "a warning is too long or has a character XML cannot carry"
          else pure w
        | _ => throw "the key warnings must be a list of strings"
    | some _ => throw "the key warnings must be a list of strings"
  let refused ← if !current then pure false else match j.get? "refused" with
    | none => pure false
    | some (.bool true) => pure true
    | some _ => throw "the key refused must be true when it is there"
  let motion ← if !current then pure none else
    match j.get? "kind", (j.get? "keys", j.get? "cycle", j.get? "captions"),
        (j.get? "checks", j.get? "errorsLeft", j.get? "narrow") with
    | none, (none, none, none), (none, none, none) =>
      if (j.get? "stills").isSome then
        throw "the key stills belongs to a motion (kind motion)"
      pure none
    | some (.str "motion"), (some (.num keys), some (.str c), some (.num captions)),
        (some (.str checks), some (.num errorsLeft), some (.bool narrow)) =>
      match cycleOfText? c with
      | some cycle =>
        if keys == 0 then throw "a motion has at least one key"
        if !motionCheckWords.contains checks then
          throw s!"the check level {checks} is not fail, warn or ignore"
        if checks == "fail" && errorsLeft != 0 then
          throw "a motion checked at the level fail has no error left"
        let stills ← match j.get? "stills" with
          | none => pure none
          | some (.arr xs) =>
            let ks ← xs.mapM fun
              | .num k => pure k
              | _ => throw "the key stills must be a list of numbers"
            if !stillsOk keys ks then
              throw "the stills of a motion are keys of it, in increasing order, at least one and \
                not every key"
            pure (some ks)
          | some _ => throw "the key stills must be a list of numbers"
        pure (some { keys, cycle, captions, checks, errorsLeft, narrow, stills })
      | none => throw s!"the cycle {c} is not a non-negative number n or n/d in lowest terms"
    | some (.str "motion"), _, _ =>
      throw "a motion needs the numbers keys, captions and errorsLeft, the strings cycle and checks \
        and the boolean narrow"
    | some (.str k), _, _ => throw s!"the kind {k} is unknown"
    | some _, _, _ => throw "the key kind must be a string"
    | none, _, _ =>
      throw "the keys keys, cycle, captions, checks, errorsLeft and narrow belong to a motion \
        (kind motion)"
  let m : ManifestEntry := {
    path := ← str "path", format := ← str "format", bytes := ← num "bytes",
    sha256 := ← str "sha256", fingerprint := ← str "fingerprint", module := ← str "module",
    decl := ← str "decl", file := ← str "file", line := ← num "line", column := ← num "column",
    version := ← str "version", checker := ← (if current then opt "checker" else pure none),
    repo := ← opt "repo", commit := ← opt "commit",
    darkColours := ← pairs "darkColours", darkOpacities := ← pairs "darkOpacities",
    standing := ← (do
      let w ← opt "standing"
      if w == some "unchecked" then
        throw "the standing unchecked is what a reader gives an older manifest; no writer writes it"
      return w.map (readStanding · older rich)),
    theorems, trusted, refused, motion, olderFormat := older, warnings }
  if !standingOk m.standing m.theorems older trusted refused rich then
    throw "the standing is not linked, linked-floating, partial or conditional with its theorems, \
      or illustration without any"
  unless nameShaped m.module && nameShaped m.decl do
    throw "the module or the declaration does not have the shape of a Lean name"
  if !safePath m.path then throw s!"the path {m.path} is not a safe relative path"
  if (Format.ofName? m.format).isNone then throw s!"the format {m.format} is unknown"
  if !isFingerprint m.sha256 || !isFingerprint m.fingerprint ||
      !(m.checker.all isFingerprint) then
    throw "a hash is not 64 lowercase hexadecimal digits"
  if m.checker.isSome && older && !rich then
    throw "a manifest of an older format names no checker"
  return m

/-- The stem and the key of a key still's path, `X-key-k.svg` or `X-key-k.png` (`X` can end in
`-narrow`). It is none for another path. -/
def keyStillOf? (path : String) : Option (String × Nat) := do
  let base ← if path.endsWith ".svg" || path.endsWith ".png" then
      some (path.dropEnd 4).toString else none
  let parts := base.splitOn "-key-"
  let k ← parts.getLast?
  if parts.length < 2 || k.isEmpty || !k.all Char.isDigit || (k.length > 1 && k.startsWith "0")
    then none
  let stem := "-key-".intercalate parts.dropLast
  return (stem, ← k.toNat?)

/-- Why the entries `es` of one declaration do not list the files of the motion `mo` as its record
says, if they do not. The files of these entries record `mo`. The record says that the entries list
these files:

* the key stills of one stem `X`. These are the SVG and the PNG of each key `0` to `keys - 1`, or of
  each key that the record's `stills` lists. There are no stills of other keys.
* the animated SVG `X.svg`
* exactly when the record says that the motion has a narrow rendition, the same files for the stem
  `X-narrow`. -/
def motionKeyProblem? (decl : String) (mo : MotionSummary) (es : Array ManifestEntry) :
    Option String :=
  let stills := es.filterMap fun m => (keyStillOf? m.path).map fun (s, k) => (s, k, m.format)
  let stems := (stills.map (·.1)).toList.eraseDups
  let mains := stems.filter (!·.endsWith "-narrow")
  let narrows := stems.filter (·.endsWith "-narrow")
  let paths := es.map (·.path)
  if mains.length != 1 then some s!"the files of {decl} record a motion of {mo.keys} keys but list \
    key stills of {mains.length} pictures"
  else if narrows != (if mo.narrow then mains.map (· ++ "-narrow") else []) then
    some s!"the files of {decl} record a motion {if mo.narrow then "with" else "without"} a narrow \
      rendition but list the narrow key stills {narrows}"
  else if !(stems.all fun stem => paths.contains (stem ++ ".svg")) then
    some s!"the files of {decl} record a motion but do not list its animated SVG at each width"
  else stems.findSome? fun stem =>
    let keys := match mo.stills with
      | some ks => ks.toList
      | none => List.range mo.keys
    let want := keys.flatMap fun k => [(k, "svg"), (k, "png")]
    let have_ := (stills.filter (·.1 == stem)).toList.map fun (_, k, f) => (k, f)
    if want.all have_.contains && have_.all want.contains && have_.length == want.length then
      none
    else
      let name := fun (kf : Nat × String) => s!"{stem}-key-{kf.1}.{kf.2}"
      let missing := (want.filter (!have_.contains ·)).map name
      let extra := (have_.filter (!want.contains ·)).map name
      let stillsWords := match mo.stills with
        | some ks => s!", the stills {ks.toList}"
        | none => ", every key a still"
      some s!"the files of {decl} record a motion of {mo.keys} keys{stillsWords}, but its key \
        stills of {stem} are not those: missing {missing}, extra {extra}"

/-- What the files of one declaration must record alike: the standing, the theorems, the trusted
libraries, the mark `refused` and the checker, as one text. -/
def ManifestEntry.standingKey (m : ManifestEntry) : String :=
  toString (repr (m.standing, m.theorems, m.trusted, m.refused, m.checker))

/-- Reads a manifest. Its text must be JSON as `Json.parse` reads it: an object with a known
`format` and a `files` array. The known formats are `manifestFormat`, `richManifestFormat`,
`twoStandingManifestFormat`, `motionManifestFormat` and `previousManifestFormat`. They also include
the earlier
`spacedManifestFormat` and `oldManifestFormat`, whose theorems are one string of names separated
by single spaces. The entries of a format other than `manifestFormat` are marked as of an older
format, and their standings `linked` and `conditional` (and `partial` in `richManifestFormat`) read
as `unchecked`
(`ManifestEntry.olderFormat`). The `files` array must satisfy these
rules:

* it has at most `maxManifestFiles` entries that `ManifestEntry.ofJson` accepts
* no path occurs twice
* the files of one declaration all record the same motion, or none
* the files of one declaration all record the same standing, theorems, trusted libraries, mark
  `refused` and checker (`ManifestEntry.standingKey`)
* the files of a motion list exactly its key stills (`motionKeyProblem?`). -/
def Manifest.parse (d : ByteArray) : Except String (Array ManifestEntry) := do
  let j ← Json.parse d
  let (spaced, current, older) ← match j.get? "format" with
  | some (.str f) =>
    if f == manifestFormat then pure (false, true, false)
    else if f == richManifestFormat || f == twoStandingManifestFormat ||
        f == motionManifestFormat then
      pure (false, true, true)
    else if f == previousManifestFormat then pure (false, false, true)
    else if f == spacedManifestFormat || f == oldManifestFormat then pure (true, false, true)
    else throw s!"unknown manifest format {f}"
  | _ => throw "the manifest has no format"
  let some (.arr files) := j.get? "files" | throw "the manifest has no files list"
  if files.size > maxManifestFiles then throw "the manifest lists too many files"
  let mut out : Array ManifestEntry := #[]
  let mut seen : Std.HashSet String := {}
  let mut motions : Std.HashMap String (Option MotionSummary) := {}
  let mut standings : Std.HashMap String String := {}
  for f in files do
    let m ← ManifestEntry.ofJson f spaced current older
      (rich := match j.get? "format" with | some (.str f) => f == richManifestFormat | _ => false)
    if seen.contains m.path then throw s!"the path {m.path} is listed twice"
    seen := seen.insert m.path
    let key := m.module ++ "\n" ++ m.decl
    match standings[key]? with
    | some k =>
      if k != m.standingKey then
        throw s!"the files of {m.decl} do not all record the same standing, theorems, trusted \
          libraries and checker"
    | none => standings := standings.insert key m.standingKey
    match motions[key]? with
    | some mo =>
      if mo != m.motion then
        throw s!"the files of {m.decl} do not all record the same motion"
    | none => motions := motions.insert key m.motion
    out := out.push m
  for (key, mo) in motions.toArray do
    if let some mo := mo then
      let es := out.filter fun m => m.module ++ "\n" ++ m.decl == key
      if let some why := motionKeyProblem? ((es[0]?.map (·.decl)).getD "") mo es then throw why
  return out

end PILean.Trust
