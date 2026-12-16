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
    cmd := "git"
    args := #["--no-replace-objects", "-c", "core.hooksPath=/dev/null",
      "-c", "core.fsmonitor=false"] ++ args
    inheritEnv := false
    env := #[("PATH", some "/bin:/usr/bin"), ("LC_ALL", some "C"),
      ("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null"),
      ("GIT_ATTR_NOSYSTEM", some "1"), ("GIT_NO_LAZY_FETCH", some "1"),
      ("GIT_ALLOW_PROTOCOL", some ""), ("GIT_OPTIONAL_LOCKS", some "0"),
      ("GIT_TERMINAL_PROMPT", some "0")] }
  return if out.exitCode == 0 then some out.stdout else none

/-- Only ordinary tracked entries are eligible. Git uses a lowercase flag for
`assume-unchanged` and an S for `skip-worktree`. Either can hide a changed file. -/
def ordinaryIndex (listing : String) : Bool :=
  let rows := listing.trimAsciiEnd.toString.splitOn "\n"
  rows.all (·.startsWith "H ")

/-- The full commit of a clean checkout when run from the manual package. -/
def cleanRevision? : IO (Option String) := do
  try
    for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
        "GIT_QUARANTINE_PATH", "GIT_SHALLOW_FILE", "GIT_TEMPLATE_DIR", "GIT_CONFIG",
        "GIT_CONFIG_PARAMETERS", "GIT_EXEC_PATH"] do
      if (← IO.getEnv key).isSome then return none
    unless (← gitOutput? #["rev-parse", "--show-prefix"]) == some "manual/\n" do return none
    let head := #["rev-parse", "--verify", "HEAD^{commit}"]
    let some raw ← gitOutput? head | return none
    let rev := raw.trimAscii.toString
    unless rev.length == 40 && rev.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
      return none
    let some entries ← gitOutput? #["ls-files", "-v", "--full-name", "--", ":/"] | return none
    unless ordinaryIndex entries do return none
    unless (← gitOutput? #["status", "--porcelain=v1", "--untracked-files=all",
        "--ignore-submodules=none"]) == some "" do return none
    return if (← gitOutput? head) == some raw then some rev else none
  catch _ => return none

/-- Embed the clean revision when the generator itself is compiled. -/
elab "manual_revision%" : term => return Lean.toExpr (← cleanRevision?)

end PILeanManual
