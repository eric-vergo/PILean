/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILeanTest.Bounds

/-!
# The examples of the manual compile as a reader copies them

The chapter "Drawing Mathlib Objects" of the manual says with which lines a file with its code
starts. They are the first lines of `PILeanMathlibTest.ChapterCalls`. `chapterChecks` puts the
objects and the figure of each example after these lines and compiles the file. The code of an
example is that of the source files, at the places that `examples/code/` names.
-/

namespace PILeanMathlibTest

open Lean

/-- The first lines of `ChapterCalls.lean`: from the first `import` to the last line before the
calls, without the docstring of the module. -/
def chapterHeader (calls : String) : Except String String := do
  let [_, rest] := calls.splitOn "-/\nimport " | throw "no first `import` line"
  let imports :: rest := rest.splitOn "/-!\n" | throw "no docstring"
  let _ :: opens :: _ := (rest.headD "").splitOn "-/\n\n" | throw "no lines after the docstring"
  if (opens.splitOn "open ").length < 2 then throw "no `open` line"
  return "import " ++ imports ++ ((opens.splitOn "\n\n/-!").headD "") ++ "\n"

/-- The code of the objects and of the figure of an example, in a namespace of its own, because two
examples can use one name. -/
def exampleCode (file : System.FilePath) : IO String := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let sources ← IO.ofExcept (json.getObjValAs? (Array Json) "sources")
  let mut code := s!"\nnamespace {file.fileStem.getD ""|>.replace "-" "_"}\n"
  for part in ← IO.ofExcept (json.getObjValAs? (Array Json) "parts") do
    let source := sources[← IO.ofExcept (part.getObjValAs? Nat "source")]!
    let module ← IO.ofExcept (source.getObjValAs? String "module")
    let text ← IO.FS.readFile (modToFilePath "." module.toName "lean")
    let start ← IO.ofExcept (part.getObjValAs? Nat "start")
    let stop ← IO.ofExcept (part.getObjValAs? Nat "stop")
    code := code ++ "\n" ++ String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩ ++ "\n"
  return code ++ s!"\nend {file.fileStem.getD ""|>.replace "-" "_"}\n"

/-- Runs the `lean` of the build on a file; its exit code and its output. -/
def compile (lean : String) (path : System.FilePath) : IO (UInt32 × String) := do
  let r ← IO.Process.output
    { cmd := lean, args := (← PILeanTest.Bounds.leantexDynlibArgs) ++ #[path.toString] }
  return (r.exitCode, r.stdout ++ r.stderr)

/-- The objects and the figures of the chapter's examples compile after the lines that the chapter
gives, and they do not compile without its `open` lines. -/
def chapterChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("the code of the manual's chapter compiles (LEAN is not set)", false)]
  let header ← IO.ofExcept <|
    chapterHeader (← IO.FS.readFile ("PILeanMathlibTest" / "ChapterCalls.lean"))
  let files := ((← System.FilePath.readDir ("examples" / "code")).map (·.path)).filter
    (·.extension == some "json") |>.qsort (·.toString < ·.toString)
  let code := "\n".intercalate (← files.mapM exampleCode).toList
  let scratch ← IO.FS.createTempDir
  let file := scratch / "Chapter.lean"
  IO.FS.writeFile file (header ++ code)
  let (exit, out) ← compile lean file
  unless exit == 0 do IO.eprintln out
  let bare := "\n".intercalate ((header.splitOn "\n").filter (·.startsWith "import "))
  IO.FS.writeFile file (bare ++ "\n" ++ code)
  let (exit', _) ← compile lean file
  IO.FS.removeDirAll scratch
  return #[(s!"the code of the {files.size} examples of the manual's chapter compiles",
      exit == 0 && !files.isEmpty),
    ("this code does not compile without the `open` lines", exit' != 0)]

end PILeanMathlibTest
