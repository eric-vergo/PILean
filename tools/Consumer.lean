/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean

/-!
Run `lean --run tools/Consumer.lean` at the repository root. Exercise the real LeAnTeX record
target from a downstream Lake project with only local dependencies.
-/

open System

/-- Write one file of the isolated workspace. -/
private def write (p : FilePath) (text : String) : IO Unit := do
  if let some parent := p.parent then IO.FS.createDirAll parent
  IO.FS.writeFile p text

/-- Build the downstream record, returning the Lake output for failure checks. -/
private def build (dir : FilePath) : IO IO.Process.Output := do
  IO.Process.output {
    cmd := (← IO.getEnv "LAKE").getD "lake"
    args := #["build", "pilean/leantexAuditDir"]
    cwd := dir
    env := #[("GIT_ALLOW_PROTOCOL", some "file")] }

/-- Copy the local dependency to simulate a PILean checkout built separately. -/
private partial def duplicate (src dst : FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    let dest := dst / e.fileName
    if ← e.path.isDir then duplicate e.path dest
    else IO.FS.writeBinFile dest (← IO.FS.readBinFile e.path)

/-- Require the workspace record even when PILean has no nested package checkout. -/
def main : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let packages := dir / ".lake" / "packages"
    let pkg := packages / "pilean"
    let tex := packages / "leantex"
    let toolchain ← IO.FS.readFile "lean-toolchain"
    for p in [dir, pkg, tex] do write (p / "lean-toolchain") toolchain
    write (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage consumer\n\
      require pilean from \".lake/packages/pilean\"\n"
    let lakefile ← IO.FS.readFile "lakefile.lean"
    let [pre, rest] := lakefile.splitOn "require leantex from git"
      | throw <| IO.userError "missing LeAnTeX requirement"
    let [_, post] := rest.splitOn "package pilean where"
      | throw <| IO.userError "missing PILean package"
    write (pkg / "lakefile.lean") (pre ++ "require leantex from \"../leantex\"\n\n\
      package pilean where" ++ post)
    for f in ["PILean/Trust/Sha256.lean", "PILean/Trust/Json.lean",
        "PILeanTest/LeantexBuild.lean"] do
      write (pkg / f) (← IO.FS.readFile f)
    write (tex / "lakefile.lean") "import Lake\nopen Lake DSL\npackage leantex\n\
      lean_lib LeAnTeX\nlean_lib LeAnTeXFonts\n"
    for lib in ["LeAnTeX", "LeAnTeXFonts"] do
      write (tex / (lib ++ ".lean")) s!"import {lib}.Example\n"
      write (tex / lib / "Example.lean") s!"def {lib}.exampleValue := 1\n"
    for f in ["MANIFEST.tsv", "GUST-FONT-LICENSE.txt", "LPPL-1.3c.txt",
        "newcomputermodern/License.txt", "newcomputermodern/example.otf"] do
      write (tex / "fonts" / f) "test"
    let rev := "0123456789012345678901234567890123456789"
    write (tex / ".git" / "HEAD") (rev ++ "\n")
    let result ← build dir
    unless result.exitCode == 0 do throw <| IO.userError (result.stdout ++ result.stderr)
    let record ← IO.FS.readFile (pkg / ".lake" / "build" / "leantex" / "BUILD")
    unless record.contains s!"revision {rev}\n" do throw <| IO.userError record
    let own := pkg / ".lake" / "packages" / "leantex"
    let out := pkg / ".lake" / "build" / "leantex"
    let check := fun (expected : FilePath) => do
      let run ← build dir
      unless run.exitCode == 0 do throw <| IO.userError (run.stdout ++ run.stderr)
      let observed ← IO.FS.readFile (out / "AUDIT_DIR")
      let lib ← IO.FS.realPath (expected / ".lake" / "build" / "lib" / "lean")
      let actual ← IO.FS.realPath (tex / ".lake" / "build" / "lib" / "lean")
      unless observed == s!"{actual}\n{lib}" do
        throw <| IO.userError s!"expected audit folder {lib}, got {observed}"
      unless (← IO.FS.readFile (out / "BUILD")) == record do
        throw <| IO.userError "nested checkout changed the consumer record"
    check tex
    let marker := own / ".lake" / "build" / "lib" / "lean" / "LeAnTeX.olean"
    write marker ""
    check tex
    duplicate tex own
    write (pkg / "lake-manifest.json") "{\"packages\":[]}"
    check own
    write (pkg / "lake-manifest.json")
      "{\"packages\":[{\"name\":\"leantex\",\"rev\":\"1123456789012345678901234567890123456789\"}]}"
    check tex
    write (pkg / "lake-manifest.json") "{\"packages\":[]}"
    check own
    for (name, contents) in [(".git/HEAD", "1123456789012345678901234567890123456789\n"),
        ("lean-toolchain", toolchain ++ "\n"), ("LeAnTeX.lean", "-- changed\n"),
        ("LeAnTeXFonts/Example.lean", "-- changed\n"),
        ("fonts/newcomputermodern/example.otf", "other"),
        (".lake/build/lib/lean/LeAnTeX.olean", "other")] do
      let file := own / name
      let saved ← IO.FS.readBinFile file
      write file contents
      check tex
      IO.FS.writeBinFile file saved
      check own
    let moved := packages / "separate"
    IO.FS.rename own moved
    check tex
    IO.FS.rename moved own
    check own
    write (tex / "lean-toolchain") (toolchain ++ "\n")
    let changed ← build dir
    unless changed.exitCode == 0 && (← IO.FS.readFile (out / "BUILD")) != record do
      throw <| IO.userError "workspace toolchain bytes were ignored"
    write (tex / "lean-toolchain") toolchain
    check own
    write (tex / ".git" / "HEAD") "ref: refs/heads/main\n"
    let failed ← build dir
    unless failed.exitCode != 0 && (failed.stdout ++ failed.stderr).contains
        "neither LeAnTeX's folder nor the manifest gives a revision" do
      throw <| IO.userError "expected the workspace revision check to fail"
