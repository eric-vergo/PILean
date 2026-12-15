/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Manifest
import PILean.Trust.Files
import PILean.Svg.Inert
import PILean.Trust.Untrusted

/-!
# `pilean-verify`

Checks a directory written by `pilean-build` against its `manifest.json`. The manifest is untrusted
input, as is everything else in the directory. The directory is resolved once (`realPath`).
Everything below it is reached without following a symbolic link (`locateInside`). The manifest must
be a regular file there. It is read with a size cap (`readRegular`) and the bounded reader of
`PILean.Trust.Json`. A path with `..`, an absolute path, a backslash or any other unsafe character
makes the whole manifest invalid before any file is touched. Each listed file must pass these
checks:

* It is a regular file inside the directory, and every directory on its way is a real directory.
* It has the size and the SHA-256 of the manifest.
* Its bytes are of the manifest's format (`detectedFormat?`).
* An SVG file is inert (`Svg.inertProblem?`).
* The source record inside the file (`Source.read?`) agrees with the manifest's fields, fingerprint
  and record of a motion.

The files of a motion must list exactly its key stills (`motionKeyProblem?`, part of the read of
the manifest). A file below the directory that the manifest does not list is reported as extra. The
directory must be listed completely (`listFiles` has a bound on depth and on entries). If it cannot
be, the answer is an error, never `ok`. A path that the manifest's reader accepts (`safePath`: only
ASCII letters and digits, `.`, `_`, `-` and `/`) is printed as it is; any other path, such as the name of an extra
file, is printed as a quoted field. Every other text from the directory (a name, a
library, a checker, a standing's word, a message) is printed as a quoted field
(`Untrusted.quoted`), in which no character can start a line, move the cursor, or hide or pad
text.

An answer of `ok` for every file says two things. The files below the directory are exactly those
that the manifest lists (directories that hold no file are not compared). Each file agrees with its
entry in the fields above. The answer does not say where the files came from. Someone who can write
both the files and the manifest can make a directory that passes. The source record in a file is a
statement by whoever wrote the file, and nothing here is signed.

The check does not render anything. `pilean-build --check` is the check that a file is what the
build produces now.
-/

namespace PILean.Trust

/-- The verdict on one file. -/
inductive Verdict where
  /-- The file and its source record agree with the manifest. -/
  | ok
  /-- No file has the path the manifest gives (spelled exactly as there). -/
  | missing
  /-- The file's size or hash differs. -/
  | changed
  /-- The file, or a directory on its way, is a symbolic link or not a regular file. -/
  | notRegular
  /-- The file's bytes are not of the format the manifest gives (`detectedFormat?`). -/
  | formatDiffers
  /-- An SVG file that is not inert (`Svg.inertProblem?`), which no build writes. -/
  | notInert
  /-- The file has a source record but it differs from the manifest. -/
  | sourceDiffers
  /-- The file has no readable source record. -/
  | noSource
  /-- A file below the directory that the manifest does not list. -/
  | extra
deriving BEq, Repr

/-- The word a verdict is printed as. -/
def Verdict.text : Verdict → String
  | .ok => "ok"
  | .missing => "missing"
  | .changed => "changed"
  | .notRegular => "not a regular file"
  | .formatDiffers => "format differs"
  | .notInert => "not inert"
  | .sourceDiffers => "source differs"
  | .noSource => "no source"
  | .extra => "extra"

/-- True if a source record is the one the manifest entry describes. -/
def ManifestEntry.matches (m : ManifestEntry) (s : Source) : Bool :=
  s.module == m.module && s.decl == m.decl && s.file == m.file && s.line == m.line &&
    s.column == m.column && s.version == m.version && s.repo == m.repo && s.commit == m.commit &&
    s.fingerprint == some m.fingerprint && s.standing == m.standing && s.theorems == m.theorems &&
    s.trusted == m.trusted && s.refused == m.refused && s.motion == m.motion &&
    s.checker == m.checker &&
    s.olderFormat == m.olderFormat

/-- What a line of `pilean-verify` adds after the path of a file that agrees with its manifest. It
is the standing that the file records, as the readers take it, with each name a quoted field
(`Untrusted.quoted`) and the names separated by a comma and a space:

* ` [Claimed by the build: linked to "T₁", "T₂"]` (the lead is `claimLead`)
* ` [Claimed by the build: partial, a partial statement linked by the author: "T₁"]`
* ` [Claimed by the build: conditional, a theorem under hypotheses linked by the author: "T₁"]`
* ` [Claimed by the build: unchecked under the present rules, linked by the author: "T₁"] (an older
  format)`, for a manifest of an older format, whose standings `linked`
  and `conditional` read as `unchecked` (`readStanding`)
* ` [Claimed by the build: illustration]`, or ` [Claimed by the build: illustration, PILean
  refused every theorem that the author linked to it]` for one whose linked theorems the check
  refused.

The libraries that the author chose to trust follow as ` (the author chose to trust: "L₁",
"L₂")` when the file names some, and the checker as ` (PILean checker of the build: "C")` when the
file names one (`checkerText`).

It is nothing for a file that records none. It repeats what the file and the manifest say.
`pilean-verify` checks no theorem. -/
def recordedStanding (m : ManifestEntry) : String :=
  let older := if m.olderFormat then " (an older format)" else ""
  let trust := match m.trusted with
    | some ls => s!" (the author chose to trust: {names ls})"
    | none => ""
  let checker := match m.checker with
    | some c => s!" ({((checkerText (Untrusted.of c).quoted).dropEnd 1).toString})"
    | none => ""
  standingWords m ++ older ++ trust ++ checker
where
  /-- The names as quoted fields, separated by a comma and a space. -/
  names (ts : Array String) : String := ", ".intercalate (ts.map (Untrusted.of · |>.quoted)).toList
  /-- The part of the line before the trusted libraries. -/
  standingWords (m : ManifestEntry) : String :=
  let key := claimLead
  match m.standing, m.theorems with
  | some "linked", some ts => s!" [{key} linked to {names ts}]"
  | some "linked-floating", some ts =>
    s!" [{key} linked with floating parts, the renderer places some parts in floating point: \
      {names ts}]"
  | some "partial", some ts =>
    s!" [{key} partial, a partial statement linked by the author: {names ts}]"
  | some "conditional", some ts =>
    s!" [{key} conditional, a theorem under hypotheses linked by the author: {names ts}]"
  | some "unchecked", some ts =>
    s!" [{key} unchecked under the present rules, linked by the author: {names ts}]"
  | some "illustration", _ =>
    if m.refused then
      s!" [{key} illustration, PILean refused every theorem that the author linked to it]"
    else s!" [{key} illustration]"
  | some w, _ => s!" [{key} {(Untrusted.of w).quoted}]"
  | none, _ => ""

/-- The verdict on one listed file of the directory `root` (already resolved). -/
def verifyFile (root : System.FilePath) (m : ManifestEntry) : IO Verdict := do
  match ← locateInside root m.path with
  | .error _ => return .notRegular
  | .ok none => return .missing
  | .ok (some p) =>
    if m.bytes > maxOutputBytes then return .changed
    match ← readRegular p m.bytes (followLinks := false) with
    | .error _ =>
      let md ← p.symlinkMetadata
      return if md.type == .file then .changed else .notRegular
    | .ok bytes =>
      if bytes.size != m.bytes || Sha256.hex (Sha256.hash bytes) != m.sha256 then
        return .changed
      if detectedFormat? bytes != some m.format then return .formatDiffers
      if m.format == "svg" then
        match String.fromUTF8? bytes with
        | some text => if (Svg.inertProblem? text).isSome then return .notInert
        | none => return .notInert
      match Source.read? bytes with
      | .error _ => return .noSource
      | .ok s => return if m.matches s then .ok else .sourceDiffers

/-- Verifies the directory. The result is the verdict on every file of its manifest, in the
manifest's order, then `extra` for every other file below the directory, sorted. The verdict is
`missing` also for a file found only under another spelling of its name, as a file system that
ignores case finds it. The extra files do not include the manifest itself. A symbolic link counts as
a file and is not followed.

Fails with a message in these cases:

* the directory cannot be resolved
* the manifest cannot be read (it must be a regular file, not a link, of at most `maxJsonInput`
  bytes) or is invalid
* the directory cannot be listed completely (`listFiles`).

Thus a folder whose every file was not seen is never reported as in agreement with its manifest.
Each verdict comes with the manifest entry of its file (none for an extra file). -/
def verifyDirEntries (dir : System.FilePath) :
    IO (Except String (Array (String × Verdict × Option ManifestEntry))) := do
  let root ← try pure (some (← IO.FS.realPath dir)) catch _ => pure none
  let some root := root | return .error s!"cannot read the directory {dir}"
  let mpath := root / manifestName
  match ← readRegular mpath maxJsonInput (followLinks := false) with
  | .error e => return .error e
  | .ok text =>
  match Manifest.parse text with
  | .error e => return .error s!"{mpath}: {e}"
  | .ok entries =>
    let mut out := #[]
    for m in entries do
      out := out.push (m.path, ← verifyFile root m, some m)
    match ← listFiles root with
    | .error e => return .error s!"cannot verify {dir}: {e}"
    | .ok present =>
    -- a file is checked under the name the manifest gives it: on a file system that ignores
    -- case, `locateInside` also finds it under another spelling, which the listing shows
    let onDisk : Std.HashSet String := present.foldl (·.insert ·) {}
    out := out.map fun (p, v, m) =>
      if v == .ok && !onDisk.contains p then (p, .missing, m) else (p, v, m)
    let listed : Std.HashSet String :=
      entries.foldl (fun s m => s.insert m.path) (({} : Std.HashSet String).insert manifestName)
    for r in present do
      if !listed.contains r then out := out.push (r, .extra, none)
    return .ok out

/-- The verdicts of `verifyDirEntries`, without the manifest entries. -/
def verifyDir (dir : System.FilePath) : IO (Except String (Array (String × Verdict))) := do
  return (← verifyDirEntries dir).map (·.map fun (p, v, _) => (p, v))

/-- The `main` of `pilean-verify DIR`. It prints one line `verdict: path` for each file. An `ok`
line is followed by the standing that the file records (`recordedStanding`). The exit code is one of
these:

* 0 if every file is `ok`
* 1 if not every file is `ok`
* 1 also if the manifest is invalid or the directory cannot be listed completely. In these cases, a
  message goes to standard error and no verdict is printed.
* 2 on a wrong command line. -/
def verifyMain (args : List String) : IO UInt32 := do
  let [dir] := args | do
    IO.eprintln "usage: pilean-verify DIR"
    return 2
  try
    match ← verifyDirEntries dir with
    | .error e =>
      IO.eprintln s!"pilean-verify: {(Untrusted.of e).quoted}"
      return 1
    | .ok vs =>
      for (p, v, m) in vs do
        let tail := match v, m with
          | .ok, some m => recordedStanding m
          | _, _ => ""
        let shown := if safePath p then p else (Untrusted.of p).quoted
        IO.println s!"{v.text}: {shown}{tail}"
      return if vs.all (·.2.1 == .ok) then 0 else 1
  catch e =>
    IO.eprintln s!"pilean-verify: {(Untrusted.of (toString e)).quoted}"
    return 1

end PILean.Trust
