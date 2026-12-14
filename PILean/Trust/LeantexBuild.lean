/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Sha256

/-!
# The LeAnTeX that the build uses

PILean sets text with LeAnTeX (`PILean.Text.TeX`), so the identity of a figure's renderer, the
audit's identity and the trusted libraries name the LeAnTeX of the build. This module holds the
record of it that the build wrote (`.lake/build/leantex/BUILD`, the Lake target `leantexBuild`,
`PILeanTest.LeantexBuild`), as it was when this module was compiled (`include_str`). The record has
LeAnTeX's revision, from the commit of its folder or from the workspace's manifest, and the SHA-256
of each of its source files, font files and `.olean` files, each computed from the bytes. Lake
runs the target again when LeAnTeX's sources, fonts or `.olean` files change, and compiles this
module again when the record changes.

* The text engine of LeAnTeX names the revision, the identity of the record and the SHA-256 of its
  fonts in its identity (`TextEngine.tex`), so every fingerprint of a figure covers them
  (`PILean.Trust.rendererWith`).
* `rendererId` and the audit's identity cover the record (`PILean.Trust.rendererInputs`,
  `PILean.Trust.auditSources`).
* The audit compares the `.olean` files of LeAnTeX that it reads with the record
  (`PILean.Trust.leantexFilesProblem?`): they must be the files that PILean's library was compiled
  against.

## Main definitions

* `leantexBuildText`, `LeantexBuild`, `LeantexBuild.parse?`, `leantexBuild`, `leantexIdentity`.
-/

namespace PILean.Trust

/-- The text of the record of the LeAnTeX that this build uses (see the module docstring). -/
def leantexBuildText : String := include_str "../../.lake/build/leantex/BUILD"

/-- The record of a LeAnTeX build, read from its text (`LeantexBuild.parse?`). -/
structure LeantexBuild where
  /-- The commit of LeAnTeX: 40 lowercase hexadecimal digits. -/
  revision : String := ""
  /-- Each source file, by its path in the package, with its SHA-256. -/
  sources : Array (String × String) := #[]
  /-- Each font file of `fonts/newcomputermodern/`, by name, with its size and its SHA-256. -/
  fonts : Array (String × Nat × String) := #[]
  /-- Each `.olean` file of LeAnTeX's libraries, by its path below the folder of `.olean` files,
  with its SHA-256. -/
  oleans : Array (String × String) := #[]
  deriving Inhabited, BEq, Repr

/-- True if `s` is `n` lowercase hexadecimal digits. -/
def lowerHex (n : Nat) (s : String) : Bool :=
  s.length == n && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The record of its text: the header `PILean leantex-build 1`, the line `revision R`, then lines
`source P H`, `font N S H` and `olean P H` (`PILeanTest.LeantexBuild`), or `none` when a line has
another form, a revision or a hash is not lowercase hexadecimal of its length, a size is not a
number, or a list is empty. -/
def LeantexBuild.parse? (t : String) : Option LeantexBuild := do
  let ls := (t.splitOn "\n").filter (!·.isEmpty)
  guard (ls.head? == some "PILean leantex-build 1")
  let mut b : LeantexBuild := {}
  for l in ls.drop 1 do
    match l.splitOn " " with
    | ["revision", r] =>
      guard (lowerHex 40 r && b.revision.isEmpty)
      b := { b with revision := r }
    | ["source", p, h] =>
      guard (lowerHex 64 h)
      b := { b with sources := b.sources.push (p, h) }
    | ["font", n, s, h] =>
      guard (lowerHex 64 h && !s.isEmpty && s.all Char.isDigit)
      b := { b with fonts := b.fonts.push (n, s.toNat!, h) }
    | ["olean", p, h] =>
      guard (lowerHex 64 h)
      b := { b with oleans := b.oleans.push (p, h) }
    | _ => none
  guard (!b.revision.isEmpty && !b.sources.isEmpty && !b.fonts.isEmpty && !b.oleans.isEmpty)
  return b

/-- The record of the LeAnTeX that this build uses. A test checks that the build's text reads
(`LeantexBuild.parse?`); an empty record names no revision. -/
def leantexBuild : LeantexBuild := (LeantexBuild.parse? leantexBuildText).getD {}

/-- The identity of the LeAnTeX of this build: the lowercase hexadecimal SHA-256 of the text of its
record. -/
def leantexIdentity : String := Sha256.hex (Sha256.hashString leantexBuildText)

/-- The SHA-256 of the font file `name` as the build computed it from the file's bytes, if the
record has the file. -/
def leantexFontHash? (name : String) : Option String :=
  (leantexBuild.fonts.find? (·.1 == name)).map (·.2.2)

end PILean.Trust
