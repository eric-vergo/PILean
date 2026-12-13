/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Util.Path

/-!
# The quick start of the README

The README shows two Lean files: a plain export and a recorded export. This check takes both from
`README.md` as they are written, elaborates each with Lean in a scratch folder (the second as the
module `Quick`), and runs the commands that the README shows after them. `pilean-info` must refuse
the plain file, and print the README's lines for the recorded one; `pilean-verify` must print the
README's lines for the folder. The fingerprint line is compared by its form only, 64 lowercase
hexadecimal digits, because the fingerprint changes with the library's sources.

## Main definitions

* `ioChecks`: the checks.
-/

namespace PILeanTest.Readme

/-- The code blocks of a Markdown text whose fence line is exactly "```" followed by `lang`, in
order, each without its fences. A fence line begins with "```"; the one that opens a block names
its language, and the next fence line closes it. -/
def fenced (text lang : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur : Option (String × Array String) := none
  for l in text.splitOn "\n" do
    match cur with
    | none => if l.startsWith "```" then cur := some ((l.drop 3).toString, #[])
    | some (tag, ls) =>
      if l.startsWith "```" then
        if tag == lang then out := out.push ("\n".intercalate ls.toList ++ "\n")
        cur := none
      else cur := some (tag, ls.push l)
  return out

/-- The commands of a console block (lines that begin with `$ `), each with the lines that follow
it up to the next command. -/
def commands (block : String) : Array (String × Array String) := Id.run do
  let mut out : Array (String × Array String) := #[]
  for l in block.splitOn "\n" do
    if l.startsWith "$ " then out := out.push ((l.drop 2).toString, #[])
    else if !l.isEmpty then
      if let some (c, ls) := out.back? then out := out.pop.push (c, ls.push l)
  return out

/-- True if `s` is 64 lowercase hexadecimal digits. -/
def isHex64 (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- True if the printed lines are the README's lines, where `<64 hexadecimal digits>` in a line of
the README stands for any 64 lowercase hexadecimal digits (a fingerprint or a checker). -/
def sameLines (printed want : Array String) : Bool :=
  printed.size == want.size && (printed.zip want).all fun (p, w) =>
    match w.splitOn "<64 hexadecimal digits>" with
    | [pre, post] => p.startsWith pre && p.endsWith post && p.length == pre.length + 64 +
        post.length && isHex64 ((p.drop pre.length).take 64).toString
    | _ => p == w

/-- The lines of a tool's standard output, without empty ones. -/
def outLines (s : String) : Array String :=
  ((s.splitOn "\n").filter (!·.isEmpty)).toArray

/-- Runs the README's quick start in a scratch folder, as `lake test` runs from the repository's
root, and checks what it writes and what the tools print. The tools are those of the folder `bin`,
by default the folder of the running program (the test driver's siblings). -/
def ioChecks (bin : Option System.FilePath := none) : IO (Array (String × Bool)) := do
  let readme ← IO.FS.readFile "README.md"
  let files := (fenced readme "lean").filter (·.startsWith "import PILean")
  let consoles := (fenced readme "").filter (·.startsWith "$ lake exe pilean-info")
  let shown := (consoles[0]?.map commands).getD #[]
  let scratch ← IO.FS.realPath ".lake" <&> (· / s!"pilean-test-readme-{← IO.monoNanosNow}")
  IO.FS.createDirAll scratch
  let lean := (← Lean.findSysroot) / "bin" / "lean"
  let lib ← IO.FS.realPath (".lake" / "build" / "lib" / "lean")
  -- LeAnTeX's modules, and its precompiled libraries loaded as Lake loads them, so that the
  -- quick start's `#eval`s run LeAnTeX as compiled code
  let texBuild ← IO.FS.realPath (".lake" / "packages" / "leantex" / ".lake" / "build" / "lib")
  let texLib := texBuild / "lean"
  let ext := if System.Platform.isWindows then "dll"
    else if System.Platform.isOSX then "dylib" else "so"
  let dynlibs := #["libleantex_LeAnTeX", "libleantex_LeAnTeXFonts"].map fun f =>
    s!"--load-dynlib={(texBuild / s!"{f}.{ext}").toString}"
  let bin := bin.getD ((← IO.appPath).parent.getD ".")
  let compile := fun (name : String) (code : String) => do
    IO.FS.writeFile (scratch / s!"{name}.lean") code
    let r ← IO.Process.output
      { cmd := lean.toString, cwd := scratch, args := dynlibs ++ #["--root=.", s!"{name}.lean"],
        env := #[("LEAN_PATH", some s!"{texLib}:{lib}")] }
    unless r.exitCode == 0 do IO.eprintln s!"readme: {name}.lean: {r.stdout}{r.stderr}"
    return r.exitCode == 0
  let plainOk ← match files[0]? with
    | some code => compile "Plain" code
    | none => pure false
  let quickOk ← match files[1]? with
    | some code => compile "Quick" code
    | none => pure false
  let run := fun (cmd : String) => do
    match cmd.splitOn " " with
    | "lake" :: "exe" :: tool :: args =>
      IO.Process.output { cmd := (bin / tool).toString, cwd := scratch, args := args.toArray }
    | _ => pure { exitCode := 2, stdout := "", stderr := s!"not a tool: {cmd}" }
  let plainInfo ← run "lake exe pilean-info sin.svg"
  let mut agree := shown.size == 2
  for (cmd, want) in shown do
    let r ← run cmd
    unless r.exitCode == 0 && sameLines (outLines r.stdout) want do agree := false
  IO.FS.removeDirAll scratch
  return #[
    ("readme: the quick start shows a plain export and a recorded export",
      files.size == 2 && plainOk && quickOk),
    ("readme: pilean-info refuses the plain export as the README says",
      plainInfo.exitCode == 1 &&
        plainInfo.stderr.trimAscii.toString ==
          "pilean-info: sin.svg: the SVG file has no pilean:source element" &&
        (readme.splitOn "`pilean-info: sin.svg: the SVG file has no pilean:source element`").length
          == 2),
    ("readme: pilean-info and pilean-verify print the README's lines for the recorded export",
      agree)]

end PILeanTest.Readme
