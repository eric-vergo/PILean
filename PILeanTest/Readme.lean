/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Util.Path
import PILeanTest.Bounds

/-!
# The examples of the README and the recorded export of `docs/TRUST.md`

The README shows three Lean files: a picture, a plot and a scene. This check takes them from
`README.md` as they are written and elaborates each with Lean in a scratch folder. The files that they
write must be, byte for byte, the files of `examples/` that the README shows beside them. The README
and the lakefile must name the version of the library (`PILean.version`), and every document that
shows how to require PILean must name the tag of that version (`requiring`).

`docs/TRUST.md` shows a recorded export. This check takes it as it is written, elaborates it as the
module `Quick`, and runs the commands that the text shows after it. `pilean-info` must print the
text's lines for the recorded file, and it must refuse a plain export of the same figure with the
message that the text gives; `pilean-verify` must print the text's lines for the folder. The
fingerprint line is compared by its form only, 64 lowercase hexadecimal digits, because the
fingerprint changes with the library's sources.

## Main definitions

* `requiring`, `requiredTags`: the documents that require PILean, and the tags that they name.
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

/-- True if the printed lines are the lines of a text, where `<64 hexadecimal digits>` in a line of
the text stands for any 64 lowercase hexadecimal digits (a fingerprint or a checker). -/
def sameLines (printed want : Array String) : Bool :=
  printed.size == want.size && (printed.zip want).all fun (p, w) =>
    match w.splitOn "<64 hexadecimal digits>" with
    | [pre, post] => p.startsWith pre && p.endsWith post && p.length == pre.length + 64 +
        post.length && isHex64 ((p.drop pre.length).take 64).toString
    | _ => p == w

/-- The lines of a tool's standard output, without empty ones. -/
def outLines (s : String) : Array String :=
  ((s.splitOn "\n").filter (!·.isEmpty)).toArray

/-- The files that the examples of the README write, each with the file of `examples/` that the README
shows beside its example. -/
def pictures : Array (String × String) :=
  #[("triangle.svg", "picture-triangle.svg"), ("functions.svg", "function-plot.svg"),
    ("functions-dark.svg", "function-plot-dark.svg"), ("pythagoras.svg", "pythagoras.svg")]

/-- The documents that show how a project requires PILean or one of its optional packages. -/
def requiring : Array System.FilePath :=
  #["README.md", "with-mathlib/README.md", "verso/README.md", "verso/manual/README.md",
    "manual/PILeanManual/GettingStarted.lean", "manual/PILeanManual/Guide/Packages.lean",
    "manual/PILeanManual/Guide/MathlibObjects.lean"]

/-- The revisions at which the `require` declarations of a text name the repository of PILean: the
string after `@` in the form of `lakefile.lean`, and the `rev` of the same block in the form of
`lakefile.toml`. A declaration without one gives the empty string. -/
def requiredTags (text : String) : Array String :=
  let quoted := fun (s : String) => ((s.splitOn "\"")[1]?).getD ""
  let url := "\"https://github.com/eric-vergo/PILean\""
  let lean := ((text.splitOn ("git " ++ url)).drop 1).map fun rest =>
    if rest.startsWith " @ " then quoted rest else ""
  let toml := ((text.splitOn "[[require]]").drop 1).filterMap fun rest =>
    let block := (rest.splitOn "```").headD ""
    if (block.splitOn ("git = " ++ url)).length == 2 then
      some (quoted (((block.splitOn "\nrev = ")[1]?).getD ""))
    else none
  (lean ++ toml).toArray

/-- Runs the examples of the README and the recorded export of `docs/TRUST.md` in a scratch folder, as
`lake test` runs from the repository's root, and checks what they write and what the tools print. The
tools are those of the folder `bin`, by default the folder of the running program (the test driver's
siblings). -/
def ioChecks (bin : Option System.FilePath := none) : IO (Array (String × Bool)) := do
  let readme ← IO.FS.readFile "README.md"
  let trust ← IO.FS.readFile "docs/TRUST.md"
  let files := (fenced readme "lean").filter (·.startsWith "import PILean\n")
  let recorded := (fenced trust "lean").filter fun code =>
    code.startsWith "import PILean\n" && (code.splitOn "\n#eval PILean.Trust.build ").length == 2
  let consoles := (fenced trust "").filter (·.startsWith "$ lake exe pilean-info")
  let shown := (consoles[0]?.map commands).getD #[]
  let scratch ← IO.FS.realPath ".lake" <&> (· / s!"pilean-test-readme-{← IO.monoNanosNow}")
  IO.FS.createDirAll scratch
  let lean := (← Lean.findSysroot) / "bin" / "lean"
  let lib ← IO.FS.realPath (".lake" / "build" / "lib" / "lean")
  -- LeAnTeX's modules, and its precompiled libraries loaded as Lake loads them, so that the
  -- quick start's `#eval`s run LeAnTeX as compiled code
  let texLib ← IO.FS.realPath
    (".lake" / "packages" / "leantex" / ".lake" / "build" / "lib" / "lean")
  let dynlibs ← Bounds.leantexDynlibArgs
  let bin := bin.getD ((← IO.appPath).parent.getD ".")
  let compile := fun (name : String) (code : String) => do
    IO.FS.writeFile (scratch / s!"{name}.lean") code
    let r ← IO.Process.output
      { cmd := lean.toString, cwd := scratch, args := dynlibs ++ #["--root=.", s!"{name}.lean"],
        env := #[("LEAN_PATH", some s!"{texLib}:{lib}")] }
    unless r.exitCode == 0 do IO.eprintln s!"readme: {name}.lean: {r.stdout}{r.stderr}"
    return r.exitCode == 0
  let mut compiled := files.size == 3
  for (code, i) in files.zipIdx do
    unless ← compile s!"Example{i + 1}" code do compiled := false
  let mut drawn := true
  for (file, golden) in pictures do
    let written ← try IO.FS.readFile (scratch / file) catch _ => pure ""
    unless written == (← IO.FS.readFile ("examples" / golden)) do
      IO.eprintln s!"readme: {file} differs from examples/{golden}"
      drawn := false
    unless (readme.splitOn s!"\"examples/{golden}\"").length ≥ 2 do
      IO.eprintln s!"readme: examples/{golden} is not shown"
      drawn := false
  let quick := recorded[0]?.getD ""
  let quickOk ← if recorded.size == 1 then compile "Quick" quick else pure false
  -- the same figure as a plain export
  let plainOk ← compile "Plain" ((quick.replace "PILean.Trust.build figures% \"figures\""
    "IO.FS.writeFile \"sin.svg\" fig.toSvg"))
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
  let lakefile ← IO.FS.readFile "lakefile.lean"
  let mut tagged := true
  for file in requiring do
    let tags := requiredTags (← IO.FS.readFile file)
    unless !tags.isEmpty && tags.all (· == s!"v{PILean.version}") do
      IO.eprintln s!"readme: {file} requires PILean at {tags}"
      tagged := false
  return #[
    ("readme: the documents require PILean at the tag of its version", tagged),
    ("readme: the README and the lakefile name the version that the library records in its files",
      (readme.splitOn s!"This is version {PILean.version}.").length == 2 &&
        (lakefile.splitOn s!"\n  version := v!\"{PILean.version}\"\n").length == 2),
    ("readme: the three examples compile as they are written", compiled),
    ("readme: each example writes the picture of the gallery that is beside it", drawn),
    ("readme: the recorded export of docs/TRUST.md compiles as it is written", quickOk),
    ("readme: pilean-info refuses a plain export as docs/TRUST.md says",
      plainOk && plainInfo.exitCode == 1 &&
        plainInfo.stderr.trimAscii.toString ==
          "pilean-info: sin.svg: the SVG file has no pilean:source element" &&
        (trust.splitOn "`pilean-info: sin.svg: the SVG file has no pilean:source element`").length
          == 2),
    ("readme: pilean-info and pilean-verify print the lines of docs/TRUST.md for the recorded export",
      agree)]

end PILeanTest.Readme
