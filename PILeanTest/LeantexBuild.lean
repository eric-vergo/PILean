/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Sha256
import PILean.Trust.Json

/-!
# The record of the LeAnTeX that a build uses

`pilean-leantex-build OUT DIR LIB MANIFEST` writes the file `OUT`: the record of the LeAnTeX
package in the folder `DIR`, whose `.olean` files are in the folder `LIB`, as the workspace whose
manifest is `MANIFEST` builds it. PILean's build runs it (the Lake target `leantexBuild`) after
LeAnTeX is built and before PILean's library is compiled, and `PILean.Trust.LeantexBuild` holds the
file's text. The record has these lines, in this order, each list sorted by path:

* `PILean leantex-build 1`, the form of the record;
* `revision R`: the commit of the folder (its `.git/HEAD` when that is a commit, as Lake checks a
  package out), else the `rev` that the manifest records for the package `leantex`; the program
  fails when it finds neither, or when both are there and differ;
* `source P H` for each source file of the package that its libraries are compiled from
  (`LeAnTeX.lean`, `LeAnTeXFonts.lean`, the files `*.lean` below `LeAnTeX/` and `LeAnTeXFonts/`,
  `lakefile.lean`, `lean-toolchain`), the font manifest `fonts/MANIFEST.tsv` and the license files
  of `fonts/` and `fonts/newcomputermodern/License.txt`: the path in the package and the SHA-256
  of the file's bytes;
* `font N S H` for each font file of `fonts/newcomputermodern/`: its name, its size in bytes and
  the SHA-256 of its bytes, computed here;
* `olean P H` for each `.olean` file of the libraries `LeAnTeX` and `LeAnTeXFonts` in `LIB`: its
  path below `LIB` and the SHA-256 of its bytes.

Every hash is computed from the bytes of the files; none is copied from a manifest. The program
reads files only, starts no process, and writes `OUT` only. A path holds no white space (the
program fails on one).

## Main definitions

* `main`.
-/

namespace PILeanTest.LeantexBuild

open PILean PILean.Trust

/-- The files below `dir` (at most 16 levels) whose names end in `ext`, as paths relative to
`base`, with `/` between the parts. -/
partial def filesBelow (base dir : System.FilePath) (ext : String) (depth : Nat := 16) :
    IO (Array String) := do
  if depth == 0 || !(← dir.isDir) then return #[]
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← filesBelow base e.path ext (depth - 1))
    else if e.fileName.endsWith ext then
      let rel := (e.path.toString.drop (base.toString.length + 1)).toString
      out := out.push (rel.replace "\\" "/")
  return out

/-- The lowercase hexadecimal SHA-256 of the file `p`. -/
def fileHash (p : System.FilePath) : IO String := do
  return Sha256.hex (Sha256.hash (← IO.FS.readBinFile p))

/-- The commit of the folder `dir`: its `.git/HEAD` when that is 40 lowercase hexadecimal digits
(a commit checked out, as Lake checks a package out). -/
def headCommit (dir : System.FilePath) : IO (Option String) := do
  let f := dir / ".git" / "HEAD"
  unless ← f.pathExists do return none
  unless !(← f.isDir) do return none
  let t := (← IO.FS.readFile f).trimAscii.toString
  return if t.length == 40 && t.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then some t
    else none

/-- The `rev` that the manifest `m` records for the package `leantex`. -/
def manifestRev (m : System.FilePath) : IO (Option String) := do
  unless ← m.pathExists do return none
  let .ok j := Json.parse (← IO.FS.readBinFile m) | return none
  let some (.arr ps) := j.get? "packages" | return none
  for p in ps do
    if let some (.str "leantex") := p.get? "name" then
      if let some (.str r) := p.get? "rev" then return some r
  return none

/-- Writes the record (see the module docstring). -/
def main (args : List String) : IO UInt32 := do
  let [out, dir, lib, manifest] := args | do
    IO.eprintln "usage: pilean-leantex-build OUT DIR LIB MANIFEST"
    return 2
  let dir : System.FilePath := dir
  let lib : System.FilePath := lib
  let head ← headCommit dir
  let rev ← manifestRev manifest
  let revision ← match head, rev with
    | some h, some r =>
      if h != r then
        IO.eprintln s!"pilean-leantex-build: LeAnTeX's folder is at {h}, but the manifest \
          records {r}"
        return 1
      pure h
    | some h, none => pure h
    | none, some r => pure r
    | none, none =>
      IO.eprintln "pilean-leantex-build: neither LeAnTeX's folder nor the manifest gives a \
        revision"
      return 1
  let mut sources := #["LeAnTeX.lean", "LeAnTeXFonts.lean", "lakefile.lean", "lean-toolchain",
    "fonts/MANIFEST.tsv", "fonts/GUST-FONT-LICENSE.txt", "fonts/LPPL-1.3c.txt",
    "fonts/newcomputermodern/License.txt"]
  sources := sources ++ (← filesBelow dir (dir / "LeAnTeX") ".lean") ++
    (← filesBelow dir (dir / "LeAnTeXFonts") ".lean")
  let fontDir := dir / "fonts" / "newcomputermodern"
  let fonts := ((← fontDir.readDir).filter (·.fileName.endsWith ".otf")).map (·.fileName)
  let oleans := #["LeAnTeX.olean", "LeAnTeXFonts.olean"] ++
    (← filesBelow lib (lib / "LeAnTeX") ".olean") ++
    (← filesBelow lib (lib / "LeAnTeXFonts") ".olean")
  for p in sources ++ fonts ++ oleans do
    if p.any Char.isWhitespace then
      IO.eprintln s!"pilean-leantex-build: the path {p} has white space"
      return 1
  let mut text := s!"PILean leantex-build 1\nrevision {revision}\n"
  for p in sources.qsort (· < ·) do
    text := text ++ s!"source {p} {← fileHash (dir / p)}\n"
  for n in fonts.qsort (· < ·) do
    let b ← IO.FS.readBinFile (fontDir / n)
    text := text ++ s!"font {n} {b.size} {Sha256.hex (Sha256.hash b)}\n"
  for p in oleans.qsort (· < ·) do
    text := text ++ s!"olean {p} {← fileHash (lib / p)}\n"
  let outFile : System.FilePath := out
  if let some d := outFile.parent then IO.FS.createDirAll d
  IO.FS.writeFile outFile text
  return 0

end PILeanTest.LeantexBuild

/-- See `PILeanTest.LeantexBuild.main`. -/
def main (args : List String) : IO UInt32 := PILeanTest.LeantexBuild.main args
