/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Manifest
import PILean.Trust.Files
import PILean.Pdf.Check
import PILean.Svg.Inert

/-!
# `pilean-build`

Renders every `FigureEntry` of a project to a directory and writes the manifest, or checks that a
directory holds what a build produces. A project's driver is three lines:

```lean
import MyFigures
import PILean.Trust.Build
def main (args : List String) : IO UInt32 := PILean.Trust.buildMain figures% args
```

## Main definitions

* `BuildOptions`, `renderAll`: the files and the manifest of a build, in memory
* `build`: writes them, or with `check := true` compares them with the directory
* `buildMain`: the command line
  `[--out DIR] [--repo URL] [--commit SHA] [--check] [--require-standing] [--require-checked]
  [--allow-unchecked]`
* `unmarkedIllustrations`: the figures `--require-standing` refuses
* `uncheckedMotions`, `uncheckedWords`: the motions refused unless `--allow-unchecked`

## Implementation notes

The output directory is created if necessary and resolved once (`realPath`). Every file is then
written, compared or listed below it without following a symbolic link (`writeInside`,
`locateInside`). Thus a link planted in the directory cannot make the build write or read anywhere
else. Every string from the directory is printed through `escapeControl`.
-/

namespace PILean.Trust

/-- What a build is given besides the entries and the directory. -/
structure BuildOptions where
  /-- The repository's URL, recorded in every file and in the manifest. -/
  repo : Option String := none
  /-- The commit, recorded the same way. -/
  commit : Option String := none
  /-- True if the build compares with the directory and does not write to it. -/
  check : Bool := false
  /-- True if the build refuses to build or check when a figure is an illustration that its
  declaration does not mark as one (`Standing.unmarked`). Every figure must have a linked theorem
  that passes the checks (`figure_links` or `figure_links_weak`) or carry
  `@[figure illustration]`. -/
  requireStanding : Bool := false
  /-- True if the build builds motions that were not checked strictly (`MotionSummary.strict`):
  motions built at a check level other than `fail`, or with errors left. It is off by default.
  Without it, `renderOutput` refuses every output of such a motion. Thus a build (and a site build
  that renders through `renderOutput`) writes only motions stopped by every error that their checks
  find. -/
  allowUnchecked : Bool := false

/-- Why the motion `decl`, recorded as `mo`, is not built by default: the level it was checked at
and the errors left. -/
def uncheckedWords (decl : String) (mo : MotionSummary) : String :=
  s!"{decl} is a motion built at the check level {mo.checks} with {mo.errorsLeft} error\
    {if mo.errorsLeft == 1 then "" else "s"} left at the strict level: build it at the level fail \
    without errors, or pass --allow-unchecked (BuildOptions.allowUnchecked)"

/-- A file of a build: its manifest entry and its bytes. -/
structure BuiltFile where
  /-- The manifest entry. -/
  entry : ManifestEntry
  /-- The bytes of the file, with the source information. -/
  bytes : ByteArray
deriving Inhabited

/-- Renders one output of an entry. It gives the manifest entry, and the bytes with the source
record of the entry inserted (and the fingerprint of the output's specification). It fails in these
cases:

* an SVG output with text that the built-in lettering cannot draw (`Lettering.missing`). The
  figure's PNG, APNG or GIF shows a box for each such character.
* the finished file is larger than `maxOutputBytes`
* its bytes are not of the output's format (`detectedFormat?`). This check makes sure that
  `pilean-verify` accepts every file of a build.
* for an SVG, the finished file is not inert (`Svg.inertProblem?`): it can run script, load
  something or wait for an event
* for a PDF, the finished file fails the structural check (`Pdf.check`)
* unless `opts.allowUnchecked`, an output of a motion whose record says that it was not checked
  strictly (`MotionSummary.strict`).

The entry records the motion of an output of a motion (`Output.motion`). -/
def renderOutput (e : FigureEntry) (o : Output) (opts : BuildOptions) :
    Except String BuiltFile := do
  let path ← outputPath e.toSourceData o
  if !opts.allowUnchecked then
    if let some mo := o.motion () then
      if !mo.strict then throw s!"{path}: {uncheckedWords e.decl mo}"
  if o.format == .svg then
    let lacking := Lettering.missing (Lettering.svgText (String.fromUTF8? o.spec |>.getD ""))
    if !lacking.isEmpty then
      throw s!"{path}: the built-in lettering has no glyph for {String.ofList lacking}, which \
        the raster outputs would draw as boxes"
  let raw ← match o.bytes () with
    | .ok b => pure b
    | .error err => throw s!"{path}: {err}"
  if raw.size > maxOutputBytes then throw s!"{path}: the file is larger than {maxOutputBytes} bytes"
  let src := e.source o opts.repo opts.commit
  let bytes ← (withSource raw src).mapError (s!"{path}: " ++ ·)
  if bytes.size > maxOutputBytes then
    throw s!"{path}: the file with its source record is larger than {maxOutputBytes} bytes"
  if detectedFormat? bytes != some o.format.name then
    throw s!"{path}: the bytes are not a file of the format {o.format.name}"
  if o.format == .svg then
    match String.fromUTF8? bytes with
    | none => throw s!"{path}: the SVG is not UTF-8"
    | some text =>
      if let some why := Svg.inertProblem? text then
        throw s!"{path}: the SVG is not inert ({why})"
  if o.format == .pdf then
    if let .error err := Pdf.check bytes then throw s!"{path}: the PDF is malformed: {err}"
  let m : ManifestEntry := {
    path, format := o.format.name, bytes := bytes.size, sha256 := Sha256.hex (Sha256.hash bytes),
    fingerprint := (src.fingerprint.getD ""), module := e.module, decl := e.decl, file := e.file,
    line := e.line, column := e.column, version := src.version, checker := src.checker,
    repo := opts.repo,
    commit := opts.commit, darkColours := (o.theme ()).1, darkOpacities := (o.theme ()).2,
    standing := src.standing, theorems := src.theorems, trusted := src.trusted,
    refused := src.refused, motion := o.motion (),
    warnings := manifestWarnings (o.problems ()) }
  return { entry := m, bytes }

/-- The declarations of the entries whose figure is an illustration not marked as one
(`Standing.unmarked`), in the entries' order. -/
def unmarkedIllustrations (entries : Array FigureEntry) : Array String :=
  entries.filterMap fun e => if e.standing.unmarked then some e.decl else none

/-- The messages for the entries that are motions not checked strictly (`MotionSummary.strict`).
There is one message for each entry with such an output (every output is examined), in the entries'
order. -/
def uncheckedMotions (entries : Array FigureEntry) : Array String :=
  entries.filterMap fun e => ((e.outputs ()).findSome? fun o =>
    (o.motion ()).bind fun mo => if mo.strict then none else some mo).map (uncheckedWords e.decl)

/-- The problems of the paths `paths` of one build: two outputs with one path, and two outputs whose
paths differ only in the case of ASCII letters, which a file system that ignores case (that of
macOS by default) writes to one file. -/
def pathClashes (paths : Array String) : Array String := Id.run do
  let mut seen : Std.HashMap String String := {}
  let mut out : Array String := #[]
  for p in paths do
    let k := p.toLower
    match seen[k]? with
    | some q =>
      out := out.push (if q == p then s!"two outputs have the path {p}"
        else s!"two outputs have the paths {q} and {p}, which differ only in the case of letters: \
          a file system that ignores case writes them to one file")
    | none => seen := seen.insert k p
  return out

/-- Every file of a build, sorted by path. Unless `opts.allowUnchecked`, it fails first, before
anything is rendered, with one message for each motion of `uncheckedMotions`. With
`opts.requireStanding`, it fails first, before anything is rendered, with one message for each
figure of `unmarkedIllustrations`. It fails with all the messages (one per line) in these cases:

* there are more than `maxEntries` entries, or more than `maxManifestFiles` outputs in all (checked
  before anything is rendered)
* a figure cannot be rendered
* a file is too large or not of its format
* two files have the same path, or paths that differ only in the case of letters
  (`pathClashes`). -/
def renderAll (entries : Array FigureEntry) (opts : BuildOptions := {}) :
    IO (Except String (Array BuiltFile)) := do
  if entries.size > maxEntries then
    return .error s!"more than {maxEntries} figures"
  if !opts.allowUnchecked then
    let bad := uncheckedMotions entries
    if !bad.isEmpty then return .error ("\n".intercalate bad.toList)
  if opts.requireStanding then
    let bad := unmarkedIllustrations entries
    if !bad.isEmpty then
      return .error ("\n".intercalate (bad.toList.map fun d => s!"{d} is an illustration without \
        the marking @[figure illustration]: link a theorem about it with figure_links, or mark \
        it"))
  if entries.foldl (fun n e => n + (e.outputs ()).size) 0 > maxManifestFiles then
    return .error s!"more than {maxManifestFiles} files, more than a manifest may list"
  let mut files : Array BuiltFile := #[]
  let mut errors : Array String := #[]
  for e in entries do
    for o in e.outputs () do
      for w in o.problems () do
        IO.eprintln s!"pilean-build: warning: {escapeControl e.decl}: {escapeControl w}"
      match renderOutput e o opts with
      | .ok f => files := files.push f
      | .error err => errors := errors.push err
  files := files.sortStable fun a b => a.entry.path < b.entry.path
  errors := errors ++ pathClashes (files.map (·.entry.path))
  if errors.isEmpty then return .ok files else return .error ("\n".intercalate errors.toList)

/-- True if the file at `rel` below `root` holds exactly `bytes`. It must be a regular file with no
symbolic link on its way. Its size is read first, so a large file of the wrong size is never read.
-/
def sameFile (root : System.FilePath) (rel : String) (bytes : ByteArray) : IO Bool := do
  match ← locateInside root rel with
  | .ok (some p) =>
    match ← readRegular p bytes.size (followLinks := false) with
    | .ok b => return b == bytes
    | .error _ => return false
  | _ => return false

/-- The lines that `check` prints for a directory (already resolved):

* `missing: PATH` for a file of the build that is not there
* `stale: PATH` for one whose bytes differ (the manifest included), or that is not a regular file
  reached without links
* `extra: PATH` for a file below the directory that the build does not make (other than
  `manifest.json`). A symbolic link counts as a file.

The files of the build come in the order of their paths, with the manifest last. Then come the extra
files, sorted. If the directory cannot be listed completely (`listFiles`), one line
`cannot check: REASON` comes in their place. The result is empty only if the directory holds exactly
what the build makes. -/
def checkLines (files : Array BuiltFile) (manifest : ByteArray) (outDir : System.FilePath) :
    IO (Array String) := do
  let mut lines : Array String := #[]
  let expected : Array (String × ByteArray) :=
    files.map (fun f => (f.entry.path, f.bytes)) ++ #[(manifestName, manifest)]
  for (path, bytes) in expected do
    match ← locateInside outDir path with
    | .ok none => lines := lines.push s!"missing: {path}"
    | _ => if !(← sameFile outDir path bytes) then lines := lines.push s!"stale: {path}"
  if ← outDir.pathExists then
    match ← listFiles outDir with
    | .error e => lines := lines.push s!"cannot check: {e}"
    | .ok present =>
      let known : Std.HashSet String := expected.foldl (fun s (p, _) => s.insert p) {}
      for r in present do
        if !known.contains r then lines := lines.push s!"extra: {r}"
  return lines

/-- Builds into `outDir` (`opts.check = false`). It creates the directory if necessary, resolves it,
and writes every file and `manifest.json` below it with `writeInside`. It prints one line `path` for
each. With `opts.check`, it prints the lines of `checkLines`, or `ok` if there are none. The result
is 1 in these cases, and 0 otherwise:

* a figure cannot be rendered, or a file cannot be written (a message goes to standard error)
* `check` printed a line.

The messages of a build that fails go to standard error, one per line. -/
def build (entries : Array FigureEntry) (outDir : System.FilePath) (opts : BuildOptions := {}) :
    IO UInt32 := do
  match ← renderAll entries opts with
  | .error msg =>
    for line in msg.splitOn "\n" do
      IO.eprintln s!"pilean-build: {escapeControl line}"
    return 1
  | .ok files =>
    let manifest := (Manifest.render (files.map (·.entry))).toUTF8
    if opts.check then
      let root ← if ← outDir.pathExists then IO.FS.realPath outDir else pure outDir
      let lines ← checkLines files manifest root
      for l in lines do IO.println (escapeControl l)
      if lines.isEmpty then IO.println s!"ok: {files.size} files match"
      return if lines.isEmpty then 0 else 1
    else
      IO.FS.createDirAll outDir
      let root ← IO.FS.realPath outDir
      let outputs := files.map (fun f => (f.entry.path, f.bytes)) ++ #[(manifestName, manifest)]
      for (path, bytes) in outputs do
        match ← writeInside root path bytes with
        | .ok () => IO.println path
        | .error e =>
          IO.eprintln s!"pilean-build: {escapeControl e}"
          return 1
      return 0

/-- The usage text of `pilean-build`. -/
def buildUsage : String :=
  "usage: pilean-build [--out DIR] [--repo URL] [--commit SHA] [--check] [--require-standing] \
    [--require-checked] [--allow-unchecked]"

/-- True if the string is 4 to 64 lowercase hexadecimal digits, as a commit is. -/
def isCommit (s : String) : Bool :=
  4 ≤ s.length && s.length ≤ 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The options of a command line, or a message. The options are these:

* `--out DIR` (default `figures`)
* `--repo URL` (`http` or `https`, see `safeLink?`)
* `--commit SHA` (`isCommit`)
* `--check`
* `--require-standing`
* `--require-checked` (the default, accepted for compatibility)
* `--allow-unchecked`. -/
def parseArgs (args : List String) :
    Except String (System.FilePath × BuildOptions) := do
  let mut out : System.FilePath := "figures"
  let mut opts : BuildOptions := {}
  let mut rest := args
  for _ in [0:args.length + 1] do
    match rest with
    | [] => break
    | "--check" :: r => opts := { opts with check := true }; rest := r
    | "--require-standing" :: r => opts := { opts with requireStanding := true }; rest := r
    | "--require-checked" :: r => opts := { opts with allowUnchecked := false }; rest := r
    | "--allow-unchecked" :: r => opts := { opts with allowUnchecked := true }; rest := r
    | "--out" :: d :: r => out := d; rest := r
    | "--repo" :: u :: r =>
      if (safeLink? u).isNone then throw s!"the repository {u} is not an http or https link"
      opts := { opts with repo := some u }; rest := r
    | "--commit" :: c :: r =>
      if !isCommit c then throw s!"the commit {c} is not 4 to 64 lowercase hexadecimal digits"
      opts := { opts with commit := some c }; rest := r
    | a :: _ => throw s!"unexpected {a}"
  return (out, opts)

/-- The `main` of a project's driver. It parses the command line and runs `build`. On a wrong
command line, it gives 2 with the usage. -/
def buildMain (entries : Array FigureEntry) (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"pilean-build: {escapeControl msg}"
    IO.eprintln buildUsage
    return 2
  | .ok (out, opts) =>
    try build entries out opts
    catch e =>
      IO.eprintln s!"pilean-build: {escapeControl (toString e)}"
      return 1

end PILean.Trust
