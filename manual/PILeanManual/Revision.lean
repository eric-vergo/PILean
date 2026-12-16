/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean

/-!
# Source identity of the PILean manual

Read the checkout both when Lean elaborates the generator and when it renders the site.
A missing or dirty checkout supplies no identity.
-/

namespace PILeanManual

/-- Run local Git without inherited configuration, external hooks or remote transports. -/
private def gitOutput? (args : Array String) : IO (Option String) := do
  let out ← IO.Process.output {
    cmd := "/usr/bin/env"
    args := #["-i", "PATH=/bin:/usr/bin", "LC_ALL=C", "GIT_CONFIG_NOSYSTEM=1",
      "GIT_CONFIG_GLOBAL=/dev/null", "GIT_ATTR_NOSYSTEM=1", "GIT_NO_LAZY_FETCH=1",
      "GIT_ALLOW_PROTOCOL=", "GIT_OPTIONAL_LOCKS=0", "GIT_TERMINAL_PROMPT=0", "git",
      "--no-replace-objects", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false"]
      ++ args }
  return if out.exitCode == 0 then some out.stdout else none

/-- Only ordinary tracked entries are eligible. Git uses a lowercase flag for
`assume-unchanged` and an S for `skip-worktree`. Either can hide a changed file. -/
def ordinaryIndex (listing : String) : Bool :=
  let rows := listing.trimAsciiEnd.toString.splitOn "\n"
  rows.all (·.startsWith "H ")

/-- Check regular source files in bounded batches. Git hashes raw bytes without filters.
The owner execute bit distinguishes the two regular file modes stored in the Git tree. -/
private def checkBatch (paths hashes executable : Array String) : IO Bool := do
  let some actual ← gitOutput? (#["hash-object", "--no-filters", "--"] ++ paths) | return false
  unless actual == String.join (hashes.toList.map (· ++ "\n")) do return false
  let mode ← IO.Process.output {
    cmd := "/usr/bin/find"
    args := paths ++ #["-prune", "-type", "f", "-perm", "-0100", "-print0"] }
  if mode.exitCode != 0 then return false
  let names := (mode.stdout.splitOn "\x00").filter (!·.isEmpty)
  return names.length == executable.size && executable.all (names.contains ·)

/-- Check index entries, untracked files and raw source bytes independently of Git status. -/
private def matchesTree (rev : String) : IO Bool := do
  unless (← gitOutput? #["ls-files", "--others", "--exclude-standard", "-z", "--", ":/"]) ==
      some "" do return false
  let some tree ← gitOutput? #["ls-tree", "-rz", "--full-tree", rev] | return false
  let root ← IO.FS.realPath ".."
  let mut expected := #[]
  let mut paths := #[]
  let mut hashes := #[]
  let mut executable := #[]
  for row in tree.splitOn "\x00" do
    if row.isEmpty then continue
    let fields :: parts := row.splitOn "\t" | return false
    let [mode, "blob", oid] := fields.splitOn " " | return false
    unless mode == "100644" || mode == "100755" do return false
    let name := "\t".intercalate parts
    if (name.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..") then return false
    let path := root / name
    unless (← IO.FS.realPath path) == path && (← path.metadata).type == .file do return false
    expected := expected.push s!"H {mode} {oid} 0\t{name}\x00"
    let relative := "../" ++ name
    paths := paths.push relative
    hashes := hashes.push oid
    if mode == "100755" then executable := executable.push relative
    if paths.size == 64 then
      unless ← checkBatch paths hashes executable do return false
      paths := #[]
      hashes := #[]
      executable := #[]
  if !paths.isEmpty then
    unless ← checkBatch paths hashes executable do return false
  return !expected.isEmpty && (← gitOutput? #["ls-files", "-svz", "--full-name", "--", ":/"]) ==
    some (String.join expected.toList)

/-- The full commit of a clean checkout when run from the manual package. -/
def cleanRevision? : IO (Option String) := do
  try
    for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
        "GIT_QUARANTINE_PATH", "GIT_SHALLOW_FILE"] do
      if (← IO.getEnv key).isSome then return none
    unless (← gitOutput? #["rev-parse", "--show-prefix"]) == some "manual/\n" do return none
    let head := #["rev-parse", "--verify", "HEAD^{commit}"]
    let some raw ← gitOutput? head | return none
    let rev := raw.trimAscii.toString
    unless rev.length == 40 && rev.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
      return none
    unless ← matchesTree rev do return none
    return if (← gitOutput? head) == some raw then some rev else none
  catch _ => return none

/-- Embed the clean revision when the generator itself is compiled. -/
elab "manual_revision%" : term => return Lean.toExpr (← cleanRevision?)

end PILeanManual
