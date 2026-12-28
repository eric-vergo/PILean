/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import PILeanTest.AuditChecks

/-!
# The checks of `pilean-audit`'s relay, grants and identity

* `relayChecks`: what the first process prints of a stand-in for the confined process: an
  over-long forged line at every alignment of its pattern, an over-long line whose parts are each a
  line of the grammar, a valid line after a garbled one, more lines than the bound, valid lines and
  then a crash, a last line without its line feed, and line ends with a carriage return. No line
  of the stand-in is printed in any of them.
* `relayPropertyChecks`: the framing gives the same result however the output is cut into reads;
  and for random byte streams of a stand-in, everything that the first process prints follows the
  grammar, ends with exactly one summary, and either holds every line of the stand-in, each
  byte-identical to a complete line of it, or none of them.
* `grantChecks`: the folders and files that the first process gives the confined process: a hard
  link, a symbolic link, a FIFO and a socket in a build folder are refused and named; a clean Lake
  build folder is read; a damaged `.olean` file and a folder that holds modules of PILean's
  library and of another library are refusals; a build folder that is a file is a refusal; the
  files of a manifest are located inside its folder and never through a symbolic link.
* `copyChecks`: the audit fixtures keep symbolic links and independent files.
* `identityChecks`: in a copy of the repository, a change to a source file that leaves every
  `.olean` file the same still changes the identity after an incremental build, to the identity
  computed again over the files; and a change after the build is refused at run time, by
  `--identity` and by a run of the audit.
* `boundChecks`: the bounds of the output at their exact values and one past them: the bytes of a
  line, the number of lines and the bytes of a run, where the first process reads the confined
  process's output (`ChildOutput`) and where a process prints (`AuditOut.emitText`, in the program
  `pilean-audit-emit`).
* `stopChecks`: how a run of the confined process ends, on stand-ins: at the bound on the whole
  run a stand-in that ignores `SIGTERM` is stopped with the process that it started; a process
  that keeps the output open after the stand-in ended does not hold the first process past the
  bound; and a summary whose exit code is not the exit status is refused.
* `recordChecks`: the names of a record and of a manifest: the escapes of a record's list of
  theorems, the shape of a declaration, a theorem and a trusted library, and the folders of the
  packages of a workspace as Lake names them.
-/

open Lean PILean.Trust PILeanTest.AuditChecks

namespace PILeanTest.AuditRelay

/-- The summary of the lines `figure` and `ok` of one figure. -/
def oneFigureSummary : String :=
  ((({} : AuditCounts).add (.work .figure)).add (.work .ok)).summary

/-- A line `figure` of the stand-in. -/
def figLine : String := (AuditLine.figure (.of "A.b") .linked none none).render

/-- A line `ok` of the stand-in. -/
def okLine : String := (AuditLine.ok (.of "A.b") .linked).render

/-- True if the first process printed only its refusal and its summary: no line of the stand-in. -/
def noChildLine (out : String) : Bool :=
  ((out.splitOn "\n").filter (!·.isEmpty)).all fun l =>
    l.startsWith "refused: " || l.startsWith "summary: "

/-- The stand-in cases and what each refusal says. -/
def relayChecks : IO (Array (String × Bool)) := do
  -- an honest-looking `figure` line far longer than a line of the audit, whose text holds the words
  -- of a line `ok` at every alignment of their pattern
  let forge := fun (pad : Nat) =>
    s!"\{ printf 'figure: \"Fig.a{String.ofList (List.replicate pad 'b')}\" conditional, theorems \
      [\"'; yes 'ok: A linked ' | tr -d '\\n' | head -c 20000000; printf '\"], trusted libraries \
      none\\n%s\\n' '{oneFigureSummary}'; }"
  let forged ← (List.range 13).mapM fun k => relayed "/bin/sh" #["-c", forge k]
  -- a line whose every part of 4 MiB is itself a line `ok` of the grammar
  let (parts, partsOut) ← relayed "/bin/sh" #["-c", s!"yes 'ok: \"AB\" linked ' | tr -d '\\n' | \
    head -c 20971520; printf '\\n%s\\n' '{oneFigureSummary}'"]
  let (afterBad, afterBadOut) ← relayed "/bin/sh" #["-c",
    s!"printf '%s\\nx\\001y\\n%s\\n%s\\n' '{figLine}' '{okLine}' '{oneFigureSummary}'"]
  let (many, manyOut) ← relayed "/bin/sh" #["-c",
    s!"yes '{figLine}' | head -n {maxAuditLines + 10}; printf '%s\\n' '{oneFigureSummary}'"]
  let (dies, diesOut) ← relayed "/bin/sh" #["-c",
    s!"printf '%s\\n%s\\n' '{figLine}' '{okLine}'; kill -9 $$"]
  let (open_, openOut) ← relayed "/bin/sh" #["-c",
    s!"printf '%s\\n%s\\n%s' '{figLine}' '{okLine}' '{oneFigureSummary}'"]
  let (crlf, crlfOut) ← relayed "/bin/sh" #["-c",
    s!"printf '%s\\r\\n' '{figLine}' '{okLine}' '{oneFigureSummary}'"]
  let small := fun (out : String) => out.utf8ByteSize < 8192
  return #[
    ("audit relay: an over-long line that forges lines ok at every alignment of its pattern is one \
      refusal, and no line of the confined process is printed",
      forged.all fun (c, out) => c == 2 && grammarOk out c && noChildLine out && small out &&
        has out s!"refused: the confined process printed a line longer than {maxAuditLineBytes} \
          bytes"),
    ("audit relay: an over-long line whose every part is a line ok of the grammar is one refusal",
      parts == 2 && grammarOk partsOut parts && noChildLine partsOut && small partsOut &&
        has partsOut "a line longer than"),
    ("audit relay: a valid line after a garbled one is not printed, nor any line before it",
      afterBad == 2 && grammarOk afterBadOut afterBad && noChildLine afterBadOut &&
        has afterBadOut "not of the audit's grammar: \"x\\u{1}y\""),
    ("audit relay: more lines than the bound of the output are one refusal, and none is printed",
      many == 2 && grammarOk manyOut many && noChildLine manyOut &&
        has manyOut s!"printed more than {maxAuditLines} lines"),
    ("audit relay: valid lines and then a crash print no line of the confined process",
      dies == 2 && grammarOk diesOut dies && noChildLine diesOut &&
        has diesOut "ended with the exit code"),
    ("audit relay: output that ends inside a line is refused, and no line is printed",
      open_ == 2 && grammarOk openOut open_ && noChildLine openOut &&
        has openOut "ended inside a line"),
    ("audit relay: lines that end with a carriage return are refused, and no line is printed",
      crlf == 2 && grammarOk crlfOut crlf && noChildLine crlfOut)]

/-- A small generator of numbers (a linear congruential generator). -/
def nextRand (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A random byte stream of a stand-in from the seed `seed`: lines of the work, summaries, garbled
lines, bytes that are not UTF-8, carriage returns, empty lines, and sometimes no last line feed. -/
def randomStream (seed : Nat) : ByteArray := Id.run do
  let mut s := nextRand (seed + 1)
  let mut out := ByteArray.empty
  let pieces := #[figLine, okLine, oneFigureSummary, "ok: \"A.b\" linked\r", "", "x",
    (AuditLine.refused .noModule).render, "  established: \"A.b\": x", "summary: figures=1",
    "ok: \"A‮b\" linked"]
  let n := s % 12
  for _ in [0:n] do
    s := nextRand s
    match s % 5 with
    | 0 => out := out ++ (pieces[(s / 7) % pieces.size]?.getD "").toUTF8 ++ ByteArray.mk #[10]
    | 1 => out := out.push (((s / 11) % 256).toUInt8)
    | 2 => out := out ++ okLine.toUTF8 ++ ByteArray.mk #[10]
    | 3 => out := out ++ figLine.toUTF8 ++ ByteArray.mk #[10]
    | _ => out := out.push 10
  s := nextRand s
  if s % 3 == 0 then out := out ++ oneFigureSummary.toUTF8 ++ ByteArray.mk #[10]
  return out

/-- The output read in pieces cut at random places. -/
def feedInPieces (b : ByteArray) (seed : Nat) : ChildOutput := Id.run do
  let mut c : ChildOutput := {}
  let mut s := nextRand (seed + 7)
  let mut i := 0
  for _ in [0:b.size + 1] do
    if i ≥ b.size then break
    s := nextRand s
    let k := 1 + s % 9
    c := c.feed (b.extract i (i + k))
    i := i + k
  return c.close

/-- What a `ChildOutput` keeps, as text to compare. -/
def childOutputText (c : ChildOutput) : String :=
  s!"{c.lines.map (·.1)} {c.summary?} {c.counts.summary} \
    {c.problem?.map fun p => (AuditLine.refused (.childOutput p)).render}"

/-- The complete lines of `b`: the parts before each line feed. -/
def completeLines (b : ByteArray) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut start := 0
  for h : i in [0:b.size] do
    if b[i] == 10 then
      out := out.push (b.extract start i)
      start := i + 1
  return out

/-- The framing is the same however the reads cut the output; and for random streams of a stand-in,
the first process prints lines of the grammar, one summary last, and either every line of the
stand-in but its summary, each byte-identical to a complete line of it, or none of them. -/
def relayPropertyChecks : IO (Array (String × Bool)) := do
  let mut sameFraming := true
  for seed in [0:300] do
    let b := randomStream seed
    unless childOutputText (feedInPieces b seed) == childOutputText (ChildOutput.ofBytes b) do
      sameFraming := false
  let longLine := (String.ofList (List.replicate (maxAuditLineBytes + 5) 'a')).toUTF8
  let longPieces := childOutputText (feedInPieces (longLine.push 10) 3) ==
    childOutputText (ChildOutput.ofBytes (longLine.push 10))
  let (allOrNothing, bad) ← IO.FS.withTempDir fun tmp => do
    let mut allOrNothing := true
    let mut bad := ""
    for seed in [0:40] do
      let b := randomStream (1000 + seed)
      let f := tmp / s!"s{seed}"
      IO.FS.writeBinFile f b
      let (code, out) ← relayed "/bin/cat" #[f.toString]
      let printed := ((out.splitOn "\n").toArray.filter (!·.isEmpty))
      let childLines := (completeLines b).filterMap String.fromUTF8?
      let body := printed.pop
      let relayedOk := body.all (fun l => childLines.contains l) &&
        body == childLines.filter (!·.startsWith "summary:")
      let refusedOk := body.size == 1 && body.all (·.startsWith "refused: ")
      unless grammarOk out code && (relayedOk || refusedOk) do
        allOrNothing := false
        bad := s!"seed {1000 + seed}: {b.data}\n{out}"
    return (allOrNothing, bad)
  unless allOrNothing do IO.eprintln bad
  return #[
    ("audit relay: the framing of the output is the same however the reads cut it",
      sameFraming && longPieces),
    ("audit relay: for random streams, the first process prints lines of the grammar with one \
      summary last, and every line of the stand-in, each byte-identical to a complete line of it, \
      or none of them", allOrNothing)]

/-- The checks of the folders and files that the first process gives the confined process, on
projects built in a temporary folder. -/
def grantRuns (tmp : System.FilePath) : IO (Array (String × Bool)) := do
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let toolchain ← IO.FS.readFile "lean-toolchain"
  let tiny := tmp / "tiny"
  IO.FS.createDirAll (tiny / "Tiny")
  IO.FS.writeFile (tiny / "lean-toolchain") toolchain
  IO.FS.writeFile (tiny / "lakefile.lean") (plainLakefile "tiny" "Tiny")
  IO.FS.writeFile (tiny / "Tiny" / "A.lean") "/-- A fact. -/\ntheorem Tiny.a : True := trivial\n"
  IO.FS.writeFile (tiny / "Tiny" / "B.lean") "/-- A fact. -/\ntheorem Tiny.b : True := trivial\n"
  let b ← IO.Process.output
    { cmd := lake, args := #["build", "Tiny"], cwd := tiny, env := noNetwork }
  unless b.exitCode == 0 do
    IO.eprintln (b.stdout ++ b.stderr)
    return #[("audit grants: the project builds", false)]
  let tinyLib := tiny / ".lake" / "build" / "lib" / "lean"
  -- a copy of the clean build with one change each
  let variant := fun (name : String) => do
    let d := tmp / name
    run! "/bin/cp" #["-R", tiny.toString, d.toString]
    return (d, d / ".lake" / "build" / "lib" / "lean")
  IO.FS.writeFile (tmp / "secret") "stand-in secret 27182818\n"
  let (hard, hardLib) ← variant "hard"
  run! "/bin/ln" #[(tmp / "secret").toString, (hardLib / "x.olean").toString]
  let (sym, symLib) ← variant "sym"
  run! "/bin/ln" #["-s", (tmp / "secret").toString, (symLib / "y.olean").toString]
  let (fifo, fifoLib) ← variant "fifo"
  run! "/usr/bin/mkfifo" #[(fifoLib / "Tiny" / "f").toString]
  let (sock, sockLib) ← variant "sock"
  run! "/usr/bin/python3" #["-I", "-c", "import socket,sys; socket.socket(socket.AF_UNIX).bind(sys.argv[1])",
    (sockLib / "s").toString]
  let (damaged, damagedLib) ← variant "damaged"
  let bOlean ← IO.FS.readBinFile (damagedLib / "Tiny" / "B.olean")
  IO.FS.writeBinFile (damagedLib / "Tiny" / "B.olean")
    (ByteArray.mk #[0x78, 0x78, 0x78, 0x78, 0x78] ++ bOlean.extract 5 bOlean.size)
  let (mixed, mixedLib) ← variant "mixed"
  IO.FS.writeFile (mixedLib / "PILean.olean") ""
  let (onlyPilean, opLib) ← variant "onlypilean"
  IO.FS.createDirAll (onlyPilean / ".lake" / "packages" / "pilean" / ".lake" / "build" / "lib" /
    "lean")
  IO.FS.writeFile (onlyPilean / ".lake" / "packages" / "pilean" / ".lake" / "build" / "lib" /
    "lean" / "PILean.olean") ""
  let _ := opLib
  let notDir := tmp / "notdir"
  emptyProject notDir
  IO.FS.createDirAll (notDir / ".lake" / "build" / "lib")
  IO.FS.writeFile (notDir / ".lake" / "build" / "lib" / "lean") "x"
  let r := fun (d : System.FilePath) => audit #["--project", d.toString] tmp tmp
  let clean ← r tiny
  let hardRun ← r hard
  let symRun ← r sym
  let fifoRun ← r fifo
  let sockRun ← r sock
  let damagedRun ← r damaged
  let mixedRun ← r mixed
  let onlyRun ← r onlyPilean
  let notDirRun ← r notDir
  -- the files of a manifest
  let out := tmp / "out"
  IO.FS.createDirAll (out / "F")
  IO.FS.writeFile (out / "F" / "ok.svg") "x"
  IO.FS.writeFile (tmp / "outside.svg") "x"
  let sysR := AuditSys.real
  let inside ← listedFile sysR out "F/ok.svg"
  let up ← listedFile sysR out "../outside.svg"
  let absolute ← listedFile sysR out "/F/ok.svg"
  let missing ← listedFile sysR out "F/none.svg"
  run! "/bin/ln" #["-s", (tmp / "outside.svg").toString, (out / "F" / "link.svg").toString]
  run! "/bin/ln" #["-s", tmp.toString, (out / "up").toString]
  let link ← listedFile sysR out "F/link.svg"
  let throughLink ← listedFile sysR out "up/outside.svg"
  IO.FS.writeFile (tmp / "other.svg") "x"
  run! "/bin/ln" #[(tmp / "other.svg").toString, (out / "F" / "twice.svg").toString]
  let twice ← listedFile sysR out "F/twice.svg"
  let entry := fun (p : String) =>
    "{\"path\":\"" ++ p ++ "\",\"format\":\"svg\",\"bytes\":1,\"sha256\":\"" ++
      String.ofList (List.replicate 64 '0') ++ "\",\"fingerprint\":\"" ++
      String.ofList (List.replicate 64 '0') ++ "\",\"module\":\"Tiny.A\",\"decl\":\"Tiny.a\"," ++
      "\"file\":\"Tiny/A.lean\",\"line\":1,\"column\":0,\"version\":\"0.1.0\",\"checker\":\"" ++
      String.ofList (List.replicate 64 '0') ++ "\",\"standing\":\"illustration\"}"
  IO.FS.writeFile (out / "manifest.json") ("{\"format\":\"pilean-manifest-9\",\"files\":[" ++
    ",".intercalate (["F/ok.svg", "F/none.svg", "F/sub/ok.svg"].map entry) ++
    "]}")
  let grants ← manifestFiles sysR (out / "manifest.json").toString
  IO.FS.writeFile (out / "linked.json") ("{\"format\":\"pilean-manifest-9\",\"files\":[" ++
    entry "F/link.svg" ++ "]}")
  let linkedGrants ← manifestFiles sysR (out / "linked.json").toString
  -- a manifest that is a second name of a file outside its folder
  IO.FS.writeFile (tmp / "secret2") "stand-in secret 16180339\n"
  run! "/bin/ln" #[(tmp / "secret2").toString, (out / "second.json").toString]
  let secondRun ← audit #["--project", tiny.toString, "--manifest",
    (out / "second.json").toString] tmp tmp
  let checks := #[
    ("audit grants: every run gives lines of the grammar, nothing on the standard error, and the \
      summary last",
      #[clean, hardRun, symRun, fifoRun, sockRun, damagedRun, mixedRun, onlyRun, notDirRun].all
        streamsOk, clean),
    ("audit grants: a clean Lake build folder is read: every file in it has one name",
      clean.exitCode == 1 && has clean.stdout "confined:" &&
        (← oleanFilesWith System.FilePath.readDir System.FilePath.symlinkMetadata tinyLib
          (strict := true)) matches .ok _, clean),
    ("audit grants: a hard link in a build folder is refused and named, before the confined \
      process starts, and the linked file is not read",
      hardRun.exitCode == 2 && has hardRun.stdout "/x.olean\" has 2 names (hard links)" &&
        !has hardRun.stdout "confined:" && !has hardRun.stdout "27182818", hardRun),
    ("audit grants: a symbolic link, a FIFO and a socket in a build folder are refused and named",
      [(symRun, "/y.olean\""), (fifoRun, "/Tiny/f\""), (sockRun, "/s\"")].all fun (o, n) =>
        o.exitCode == 2 && has o.stdout n &&
          has o.stdout "is a symbolic link, a FIFO, a socket or a device" &&
          !has o.stdout "confined:",
      if symRun.exitCode != 2 then symRun else if fifoRun.exitCode != 2 then fifoRun else sockRun),
    ("audit grants: a damaged .olean file is a refusal (exit code 2), not a module left out",
      damagedRun.exitCode == 2 && has damagedRun.stdout "/Tiny/B.olean\" is not an .olean file" &&
        has damagedRun.stdout "A folder that you give is read whole", damagedRun),
    ("audit grants: a build folder with a module of PILean's library and of another library is \
      refused; one with PILean's modules alone is not used, and said so",
      mixedRun.exitCode == 2 && has mixedRun.stdout "holds the module \"PILean\" of PILean's \
        library or of LeAnTeX and the module \"Tiny." && onlyRun.exitCode == 1 &&
        has onlyRun.stdout "not used: \"" &&
        has onlyRun.stdout "which holds modules of PILean's library, or of LeAnTeX, and no other",
      if mixedRun.exitCode != 2 then mixedRun else onlyRun),
    ("audit grants: a build folder that exists but is not a folder is refused",
      notDirRun.exitCode == 2 && has notDirRun.stdout "exists but is not a folder", notDirRun),
    ("audit grants: a manifest's file is granted only as a regular file with one name inside the \
      manifest's folder, reached without a symbolic link",
      (inside matches .ok (some _)) && (up matches .ok none) &&
        (absolute matches .ok (some _)) && (missing matches .ok none) &&
        (link matches .error (.entry (.notPlain _))) &&
        (throughLink matches .error (.entry (.notPlain _))) &&
        (twice matches .error (.entry (.hardLink _ 2))) &&
        (match grants with
          | .ok fs => fs == #[(out / "manifest.json").toString, (out / "F" / "ok.svg").toString]
          | .error _ => false) &&
        (linkedGrants matches .error (.entry (.notPlain _))), clean),
    ("audit grants: a manifest that has a second name (hard link) is refused and named before \
      the confined process starts, and it is not read",
      secondRun.exitCode == 2 && streamsOk secondRun &&
        has secondRun.stdout "/second.json\" has 2 names (hard links)" &&
        !has secondRun.stdout "confined:" && !has secondRun.stdout "16180339", secondRun)]
  for (n, ok, o) in checks do
    unless ok do IO.eprintln s!"{n}:\nexit {o.exitCode}\n{o.stdout}{o.stderr}"
  return checks.map fun (n, ok, _) => (n, ok)

/-- The checks of the grants, in a temporary folder. -/
def grantChecks : IO (Array (String × Bool)) :=
  IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    try grantRuns tmp
    catch e => pure #[(s!"audit grants: the checks ran to their end ({e})", false)]

/-- The identity of the audit's sources in the folder `root`, computed again over its files:
`PILean.lean`, every `.lean` file below `PILean`, the program's root, the lakefile, the
toolchain file and the build's record of LeAnTeX (`auditIdentityOf`). -/
partial def identityOver (root : System.FilePath) : IO String := do
  let rec walk (dir : System.FilePath) (rel : String) : IO (Array String) := do
    let mut out := #[]
    for e in ← dir.readDir do
      if ← e.path.isDir then out := out ++ (← walk e.path s!"{rel}/{e.fileName}")
      else if e.fileName.endsWith ".lean" then out := out.push s!"{rel}/{e.fileName}"
    return out
  let files := (← walk (root / "PILean") "PILean") ++
    #["PILean.lean", "PILeanTest/Audit.lean", "lakefile.lean", "lean-toolchain",
      ".lake/build/leantex/BUILD"]
  let srcs ← files.mapM fun (p : String) => return (p, ← IO.FS.readFile (root / p))
  return auditIdentityOf leanVersionLine srcs

/-- The copies used by the audit tests preserve symbolic links and leave the originals alone. -/
def copyChecks : IO (Array (String × Bool)) := IO.FS.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let src := tmp / "source tree"
  let dst := tmp / "copied tree"
  let file := src / ".lake" / "file"
  IO.FS.createDirAll (src / ".lake")
  IO.FS.writeFile file "original"
  run! "/bin/ln" #["-s", ".lake/file", (src / "link").toString]
  let args := fixtureCopyArgs src dst
  run! "/bin/cp" args
  run! "/bin/cp" (fixtureCopyArgs (src / "link") (dst / "direct"))
  let readLink (p : System.FilePath) : IO Bool := do
    let o ← IO.Process.output { cmd := "/usr/bin/readlink", args := #[p.toString] }
    return o.exitCode == 0 && o.stdout == ".lake/file\n"
  let nested ← readLink (dst / "link")
  let direct ← readLink (dst / "direct")
  let bytes ← IO.FS.readFile (dst / ".lake" / "file")
  IO.FS.writeFile (dst / ".lake" / "file") "changed"
  let original ← IO.FS.readFile file
  let failed ← (run! "/bin/cp" (fixtureCopyArgs (tmp / "absent") (tmp / "other"))).toBaseIO
  return #[
    ("audit copy: only macOS requests a clone", args.contains "-c" == System.Platform.isOSX),
    ("audit copy: a nested file is copied independently",
      bytes == "original" && original == "original"),
    ("audit copy: a symbolic link inside the tree keeps its target", nested),
    ("audit copy: a symbolic link given as the source keeps its target", direct),
    ("audit copy: a missing source is reported", failed matches .error _)]

/-- In a copy of the repository with its build, a comment added to a source file that no `.olean`
file changes for still changes the identity after an incremental build of `pilean-audit`, to the
identity computed again over the files; a change after the build is refused at run time. -/
def identityChecks : IO (Array (String × Bool)) := do
  let lake := (← IO.getEnv "LAKE").getD "lake"
  IO.FS.withTempDir fun tmp => do
    let copy := (← IO.FS.realPath tmp) / "repo"
    IO.FS.createDirAll (copy / "verso" / "manual" / "PILeanVersoManual")
    IO.FS.createDirAll (copy / ".lake")
    for p in ["PILean", "PILeanTest", "PILeanTestAux.lean", "PILean.lean", "lakefile.lean",
        "lean-toolchain", "lake-manifest.json"] do
      run! "/bin/cp" (fixtureCopyArgs p (copy / p))
    run! "/bin/cp" #["verso/manual/PILeanVersoManual/Table.lean",
      (copy / "verso" / "manual" / "PILeanVersoManual" / "Table.lean").toString]
    run! "/bin/cp" (fixtureCopyArgs ".lake/build" (copy / ".lake" / "build"))
    -- the packages (LeAnTeX) with their builds, so that the build needs no network
    run! "/bin/cp" (fixtureCopyArgs ".lake/packages" (copy / ".lake" / "packages"))
    let file := copy / "PILean" / "Trust" / "Sha256Proofs.lean"
    IO.FS.writeFile file ((← IO.FS.readFile file) ++ "\n-- A comment that changes no `.olean` file.\n")
    -- git may use local files only: a build that fetched a package would fail
    let b ← IO.Process.output
      { cmd := lake, args := #["build", "pilean-audit"], cwd := copy,
        env := noNetwork }
    let exe := (copy / ".lake" / "build" / "bin" / "pilean-audit").toString
    let after ← IO.Process.output { cmd := exe, args := #["--identity"] }
    let want ← identityOver copy
    IO.FS.writeFile file ((← IO.FS.readFile file) ++ "-- A change after the build.\n")
    let stale ← IO.Process.output { cmd := exe, args := #["--identity"] }
    let staleRun ← IO.Process.output { cmd := exe, args := #["--lib", "/nonexistent/lib/lean"] }
    let ok1 := b.exitCode == 0 && after.exitCode == 0 && after.stdout == want ++ "\n" &&
      want != auditIdentity
    let ok2 := stale.exitCode == 2 && grammarOk stale.stdout stale.exitCode &&
      has stale.stdout "not the identity that this program was built from"
    let ok3 := staleRun.exitCode == 2 && grammarOk staleRun.stdout staleRun.exitCode &&
      has staleRun.stdout "not the identity that this program was built from" &&
      !has staleRun.stdout "no such folder" && !has staleRun.stdout "the environment sets"
    unless ok1 && ok2 && ok3 do
      IO.eprintln s!"{b.stdout}{b.stderr}\n{after.stdout}{after.stderr}\nwant {want}\n\
        {stale.stdout}{stale.stderr}\n{staleRun.stdout}{staleRun.stderr}"
    return #[
      ("audit identity: after a change to a source file that changes no .olean file, an \
        incremental build gives the identity computed again over the files", ok1),
      ("audit identity: a change to the sources after the build is refused at run time", ok2),
      ("audit identity: a run of the audit, not only --identity, refuses after a change to the \
        sources, before it looks at its command line's folders or the environment", ok3)]

/-! ### The bounds of the output, at their exact values -/

/-- A line `ok` of the grammar of exactly `n` bytes (`n` at least 5). -/
def okLineOf (n : Nat) : String := "ok: " ++ String.ofList (List.replicate (n - 4) 'a')

/-- Runs the program `pilean-audit-emit` (`PILeanTest.AuditEmit`) with `args`: lines `ok` through
the audit's emitter, in a process of its own, because the emitter ends the process at a bound. It
gives the exit code, whether the program printed the refusal of the bounds, and the number of lines
`ok` that its summary counts. -/
def emitted (args : Array String) : IO (UInt32 × Bool × Option Nat) := do
  let exe := ((← IO.appPath).parent.getD ".") / "pilean-audit-emit"
  let o ← IO.Process.output { cmd := exe.toString, args }
  let refused := has o.stdout "refused: a line of the audit would pass the bounds of its output"
  let oks := (linesStarting o.stdout "summary: ").head?.bind fun l =>
    (auditSummary? l).map (·.1.ok)
  return (o.exitCode, refused, oks)

set_option compiler.extract_closed false in
/-- The bounds of the output hold at their exact values and refuse one past them. The large inputs
are made when the check runs, not when the program starts. -/
def boundChecks : IO (Array (String × Bool)) := do
  let nl := ByteArray.mk #[10]
  let bytesOf := fun (n : Nat) => (okLineOf n).toUTF8
  -- a line, where the first process reads: judged as a line, and while it waits for its line feed
  let lineAt := ChildOutput.ofBytes (bytesOf maxAuditLineBytes ++ nl)
  let lineOver := ChildOutput.ofBytes (bytesOf (maxAuditLineBytes + 1) ++ nl)
  let pendingAt := ChildOutput.feed {} (bytesOf maxAuditLineBytes)
  let pendingOver := ChildOutput.feed {} (bytesOf (maxAuditLineBytes + 1))
  let lineOk := lineAt.problem?.isNone && lineAt.lines.size == 1 &&
    (lineOver.problem? matches some (.tooLong _)) && lineOver.lines.isEmpty &&
    pendingAt.problem?.isNone && pendingAt.pending.size == maxAuditLineBytes &&
    (pendingOver.problem? matches some (.tooLong _))
  -- the number of lines: the lines kept and the summary are at most `maxAuditLines - 1`
  let short := "ok: a\n".toUTF8
  let fill := fun (n : Nat) =>
    (List.range n).foldl (fun (c : ChildOutput) _ => c.feed short) {}
  let summary := (oneFigureSummary ++ "\n").toUTF8
  let most := fill (maxAuditLines - 1)
  let linesOk := most.problem?.isNone && most.lines.size == maxAuditLines - 1 &&
    ((most.feed short).problem? matches some .tooMuch) &&
    ((most.feed summary).problem? matches some .tooMuch) &&
    (let below := fill (maxAuditLines - 2)
     (below.feed summary).problem?.isNone && (below.feed summary).summary?.isSome)
  -- the bytes of a run, line feeds counted
  let per := maxAuditLineBytes + 1
  let full := maxAuditBytes / per
  let rest := maxAuditBytes % per
  let big := bytesOf maxAuditLineBytes ++ nl
  let base := (List.range full).foldl (fun (c : ChildOutput) _ => c.feed big) {}
  let exact := base.feed (bytesOf (rest - 1) ++ nl)
  let over := base.feed (bytesOf rest ++ nl)
  let bytesOk := rest > 8 && rest ≤ maxAuditLineBytes && base.problem?.isNone &&
    exact.problem?.isNone && exact.bytes == maxAuditBytes && exact.lines.size == full + 1 &&
    (over.problem? matches some .tooMuch) && over.lines.size == full
  -- where a process prints
  let (lineCode, lineRefused, lineOks) ← emitted #["work", s!"1x{maxAuditLineBytes}"]
  let (overCode, overRefused, overOks) ← emitted #["work", s!"1x{maxAuditLineBytes + 1}"]
  let budgetLines := maxAuditLines - 16
  let (countCode, countRefused, countOks) ← emitted #["work", s!"{budgetLines}x5"]
  let (count1Code, count1Refused, count1Oks) ← emitted #["work", s!"{budgetLines + 1}x5"]
  let budgetBytes := maxAuditBytes - 1024 * 1024
  let n := budgetBytes / per
  let m := budgetBytes % per
  let (sizeCode, sizeRefused, sizeOks) ← emitted
    #["work", s!"{n}x{maxAuditLineBytes}", s!"1x{m - 1}"]
  let (size1Code, size1Refused, size1Oks) ← emitted
    #["work", s!"{n}x{maxAuditLineBytes}", s!"1x{m}"]
  return #[
    ("audit bounds: the first process keeps a line of exactly the most bytes of a line and \
      refuses one byte more, as a complete line and while the line waits for its line feed",
      lineOk),
    ("audit bounds: the first process keeps one line fewer than the most lines of a run, with \
      room for the summary, and refuses the next line and a summary without that room", linesOk),
    ("audit bounds: the first process keeps lines of exactly the most bytes of a run, line feeds \
      counted, and refuses one byte more", bytesOk),
    ("audit bounds: a process of the audit prints a line of exactly the most bytes of a line; \
      for one byte more it prints the refusal of the bounds and ends with the exit code 2",
      lineCode != 2 && !lineRefused && lineOks == some 1 &&
        overCode == 2 && overRefused && overOks == some 0),
    ("audit bounds: the confined process prints exactly the lines of its budget, and the \
      refusal of the bounds in place of one line more",
      countCode != 2 && !countRefused && countOks == some budgetLines &&
        count1Code == 2 && count1Refused && count1Oks == some budgetLines),
    ("audit bounds: the confined process prints exactly the bytes of its budget, line feeds \
      counted, and the refusal of the bounds in place of a line with one byte more",
      m > 8 && m ≤ maxAuditLineBytes && sizeCode != 2 && !sizeRefused && sizeOks == some (n + 1) &&
        size1Code == 2 && size1Refused && size1Oks == some n)]

/-! ### How a run of the confined process ends -/

/-- The process ids, one a line, that a stand-in wrote to the file `f`. -/
def pidsIn (f : System.FilePath) : IO (List String) := do
  let t ← try IO.FS.readFile f catch _ => pure ""
  return (t.splitOn "\n").filter (!·.isEmpty)

/-- Stand-ins for the confined process that do not end as the first process expects. Every stand-in
and every process that it starts ends by itself after a few seconds, and the check waits for them:
none is left. -/
def stopChecks : IO (Array (String × Bool)) := do
  IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    -- past the bound on the whole run, a stand-in that ignores SIGTERM and has started a process
    let stubbornPids := tmp / "stubborn"
    let t0 ← IO.monoMsNow
    let ran ← IO.mkRef (#[] : Array (String × Array String))
    let recording : AuditSys := { AuditSys.real with
      run := fun c a => do ran.modify (·.push (c, a)); AuditSys.real.run c a }
    let (stubborn, stubbornOut) ← relayed "/bin/sh" #["-c", s!"trap '' TERM; echo $$ > \
      '{stubbornPids}'; /bin/sleep 9 & echo $! >> '{stubbornPids}'; wait"] (wall := 1)
      (sys := recording)
    let stubbornMs := (← IO.monoMsNow) - t0
    let stubbornIds ← pidsIn stubbornPids
    let stubbornGone ← stubbornIds.allM (goneWithin · 2)
    -- the group is stopped with SIGKILL by its number, whatever signal the runtime's own kill sends
    let commands ← ran.get
    let groupKilled := stubbornIds.head?.any fun leader =>
      commands.contains ("/bin/kill", #["-KILL", "--", s!"-{leader}"])
    -- a signal that asks the first process to end, while a stand-in runs that would run on: the
    -- stand-in is stopped, also when the stop of its group fails
    let signalled := fun (name : String) (killFails : Bool) => do
      let pids := tmp / name
      let start ← IO.monoMsNow
      let cmds ← IO.mkRef (#[] : Array (String × Array String))
      let sys : AuditSys := { AuditSys.real with
        signals := pure (do return if (← IO.monoMsNow) ≥ start + 1000 then some 15 else none,
          pure ())
        run := fun c a => do
          cmds.modify (·.push (c, a))
          if killFails && c == "/bin/kill" then throw (IO.userError "operation not permitted")
          AuditSys.real.run c a }
      let r ← (relayed "/bin/sh" #["-c", s!"echo $$ > '{pids}'; exec /bin/sleep 9"]
        (wall := 30) (sys := sys)).toBaseIO
      let ms := (← IO.monoMsNow) - start
      let ids ← pidsIn pids
      let gone ← ids.allM (goneWithin · 1)
      let ran ← cmds.get
      let killed := ids.head?.any fun leader =>
        ran.contains ("/bin/kill", #["-KILL", "--", s!"-{leader}"])
      let said := match r with
        | .ok (code, out) => code == 2 && grammarOk out code && noChildLine out &&
            has out "refused: the audit got the signal 15, which asks it to end"
        | .error _ => false
      return (said && ms < 5000 && ids.length == 1 && gone, killed, ids)
    let (sigOk, sigKilled, sigIds) ← signalled "signalled" false
    let (sigFailOk, _, sigFailIds) ← signalled "signalled-fail" true
    -- a process that keeps the output open after the stand-in ended with a complete output
    let heldPids := tmp / "held"
    let t1 ← IO.monoMsNow
    let (held, heldOut) ← relayed "/bin/sh" #["-c", s!"/bin/sleep 6 & echo $! > '{heldPids}'; \
      printf '%s\\n%s\\n%s\\n' '{figLine}' '{okLine}' '{oneFigureSummary}'"] (wall := 2)
    let heldMs := (← IO.monoMsNow) - t1
    -- a summary and an exit status that do not agree
    let unlisted := AuditLine.notListed (.of "A.b")
    let oneFig := (({} : AuditCounts).add (.work .figure)).add unlisted.tag
    let body := [figLine, unlisted.render]
    let (exitLie, exitLieOut) ← relayed "/bin/sh" (standIn (body ++ [oneFig.summary]) 0)
    let (exitTrue, exitTrueOut) ← relayed "/bin/sh" (standIn (body ++ [oneFig.summary]) 1)
    let (sumLie, sumLieOut) ← relayed "/bin/sh"
      (standIn (body ++ [oneFig.summary.replace " exit=1" " exit=0"]) 0)
    let differs := "does not count the lines that it printed or does not give its exit code"
    -- every process of the stand-ins has ended before the check returns
    let all := stubbornIds ++ (← pidsIn heldPids) ++ sigIds ++ sigFailIds
    let allGone ← all.allM (goneWithin · 12)
    return #[
      ("audit stop: at the bound on the whole run, a stand-in that ignores SIGTERM and the \
        process that it started are stopped at once, by /bin/kill -KILL on the group, and the \
        refusal names the bound",
        stubborn == 2 && grammarOk stubbornOut stubborn && stubbornMs < 5000 &&
          stubbornIds.length == 2 && stubbornGone && groupKilled &&
          has stubbornOut "the audit took more than 1 seconds (--wall)"),
      ("audit stop: a process that keeps the output open after the stand-in ended does not hold \
        the first process past the bound on the whole run; the run is a refusal, and no line of \
        the stand-in is printed",
        held == 2 && grammarOk heldOut held && heldMs < 4500 && noChildLine heldOut &&
          has heldOut "the audit took more than 2 seconds (--wall)"),
      ("audit stop: a summary whose exit code is not the exit status of the confined process, or \
        not the exit code of its own counts, is refused; one that agrees is printed",
        oneFig.exitCode == 1 && exitLie == 2 && has exitLieOut differs &&
          noChildLine exitLieOut && sumLie == 2 && has sumLieOut differs &&
          noChildLine sumLieOut && exitTrue == 1 && grammarOk exitTrueOut exitTrue &&
          has exitTrueOut figLine),
      ("audit stop: on a signal that asks the first process to end, a stand-in that would run \
        on is stopped at once, by /bin/kill -KILL on its group, and the refusal names the signal",
        sigOk && sigKilled),
      ("audit stop: when the stop of the group fails on such a signal, the stand-in is still \
        stopped, and the refusal still names the signal, not an error of the system", sigFailOk),
      ("audit stop: every stand-in and every process that one started has ended",
        all.length == 5 && allGone)]

/-! ### The names of a record and of a manifest -/

/-- A manifest of the present format with one entry of the standing `linked`, the theorems
`theorems` and the trusted libraries `trusted` (JSON texts), for the declaration `decl`. -/
def manifestWith (decl theorems : String) (trusted : String := "") : ByteArray :=
  let zero := String.ofList (List.replicate 64 '0')
  ("{\"format\":\"" ++ manifestFormat ++ "\",\"files\":[{\"path\":\"F/a.svg\"," ++
    "\"format\":\"svg\"," ++
    "\"bytes\":1,\"sha256\":\"" ++ zero ++ "\",\"fingerprint\":\"" ++ zero ++ "\"," ++
    "\"module\":\"Tiny.A\",\"decl\":\"" ++ decl ++ "\",\"file\":\"Tiny/A.lean\",\"line\":1," ++
    "\"column\":0,\"version\":\"0.1.0\",\"checker\":\"" ++ zero ++ "\",\"standing\":\"linked\"," ++
    "\"theorems\":[" ++ theorems ++ "]" ++
    (if trusted.isEmpty then "" else ",\"trusted\":[" ++ trusted ++ "]") ++ "}]}").toUTF8

/-- The escapes of a record's list of theorems, the shape of the names that the readers of records
and manifests take, and the folder of a cloned package. -/
def recordChecks : IO (Array (String × Bool)) := do
  let controls := "A.«b\x7Fc\u0080d\u0085e\u009Ff\u00A0»"
  let written := theoremsText #[controls]
  let raw := "[" ++ controls ++ "]"
  let fields := fun (decl theorems : String) => Source.ofFields #[("module", "Tiny.A"),
    ("decl", decl), ("file", "Tiny/A.lean"), ("line", "1"), ("column", "0"), ("version", "0.1.0"),
    ("record", sourceRecordFormat), ("standing", "linked"), ("theorems", theorems)]
  let good := ["A.b", "Fig.Twin.fig_spec", "A.«d e»", "M.«the \"fig\"»", "A.b'", "x.1", "A.b?",
    "_private.M.0.A.b", "A.«x\ny»", "Fig.αβ₁", "«a.b».c"]
  let bad := ["", "A..b", ".A", "A.", "checked by the kernel", "A b", "A.b is proved", "A\nb",
    "«»", "A.«b", "A.b»", "A.1b", "A,b", "A.b\u202E", "A.«b».", "A.«b»c"]
  let roots := ["Helper (package helper)", "PILeanVersoManual (package pilean-verso-manual)",
    "Mathlib (package mathlib, source https://github.com/leanprover-community/mathlib4 at 0123ab \
      as the build recorded it, not checked)", "«My Lib» (package «my-lib»)"]
  let badRoots := ["Helper", "Helper (package the kernel checked this)",
    "Helper (package helper) and it is proved", "is proved (package helper)",
    "Helper (package helper, source x\ny at 0 as the build recorded it, not checked)",
    "Helper (package helper, source x at 0)", "Helper (package )"]
  let alikeFigure := fun (decl : Name) (module : Name) =>
    ({ decl, module, file := "F.lean", line := 1, column := 0, sourceHash := "" } : FigureRecord)
  let spaced := alikeFigure `Fig.Z.«x y» `Fig.A
  let quoted := alikeFigure (.str `Fig.Z "«x y»") `Fig.B
  let writeSvg := withSourceSvg (PILean.Svg.document 10 10 #[])
  let source := fun (module decl : String) =>
    ({ module, decl, file := "M.lean", line := 1, column := 0, version := "1" } : Source)
  let ws ← IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    IO.FS.writeFile (tmp / "lake-manifest.json") "{\"version\": \"1.3.0\", \"packagesDir\": \
      \".lake/packages\", \"name\": \"«ideil-manual»\", \"packages\": [{\"url\": \
      \"https://example.org/PILean.git\", \"type\": \"git\", \"subDir\": \"verso/manual\", \
      \"rev\": \"bfdf\", \"name\": \"«pilean-verso-manual»\"}, {\"url\": \
      \"https://example.org/verso\", \"type\": \"git\", \"subDir\": null, \"rev\": \"94ce\", \
      \"name\": \"verso\"}, {\"type\": \"path\", \"name\": \"ideil\", \"dir\": \"..\"}]}\n"
    let ps ← workspacePackagesIn tmp
    let pkgs := tmp / ".lake" / "packages"
    return ps.any (fun (n, d, src) => n == "«pilean-verso-manual»" &&
        d == (pkgs / "pilean-verso-manual" / "verso" / "manual").toString &&
        src == some "https://example.org/PILean.git at bfdf") &&
      ps.any (fun (n, d, _) => n == "verso" && d == (pkgs / "verso").toString) &&
      !ps.any (fun (_, d, _) => has d "«")
  return #[
    ("audit records: a record's list of theorems escapes the control characters U+007F to U+009F \
      as %XX, and no character above them; a reader takes them escaped and, as earlier writers \
      wrote them, as they are; a control character below U+0020 as it is, and an escape of a \
      character that needs none, are refused",
      written == "[A.«b%7Fc%80d%85e%9Ff\u00A0»]" &&
        (theoremsOfText written).toOption == some #[controls] &&
        (theoremsOfText raw).toOption == some #[controls] &&
        (theoremsOfText "[A.b%A0]").toOption.isNone &&
        (theoremsOfText "[A.«b\x1Fc»]").toOption.isNone &&
        (theoremsOfText "[A.b%41]").toOption.isNone &&
        (theoremsOfText (theoremsText #["A.«b\nc,[d]%\\»"])).toOption ==
          some #["A.«b\nc,[d]%\\»"]),
    ("audit records: a text has the shape of a Lean name only as components separated by dots, \
      each an identifier, a number or a text between guillemets; words with spaces outside \
      guillemets do not",
      good.all nameShaped && bad.all (!nameShaped ·)),
    ("audit records: a trusted library has the shape root, package and, when recorded, source; \
      other words do not",
      roots.all trustedRootShaped && badRoots.all (!trustedRootShaped ·) &&
        roots.all (fun r => r == "«My Lib» (package «my-lib»)" ||
          (r.splitOn " (package ").head?.any nameShaped)),
    ("audit records: the reader of a source record refuses a declaration and a theorem that do \
      not have the shape of a Lean name, and takes those that have it, a quoted name with spaces \
      among them",
      (fields "Tiny.a" "[A.b,C.«d e»]").toOption.isSome &&
        (fields "is checked by the kernel" "[A.b]").toOption.isNone &&
        (fields "Tiny.a" "[the kernel checked it]").toOption.isNone &&
        (fields "Tiny.a" "A.b C.d").toOption.isSome &&
        (fields "Tiny.a" "A.b C..d").toOption.isNone),
    ("audit records: the reader of a manifest refuses a declaration, a theorem and a trusted \
      library that do not have their shape, and takes those that have it",
      (Manifest.parse (manifestWith "Tiny.a" "\"A.b\",\"C.«d e»\"")).toOption.isSome &&
        (Manifest.parse (manifestWith "Tiny.a" "\"A.b\""
          "\"Helper (package helper)\"")).toOption.isSome &&
        (Manifest.parse (manifestWith "the figure is proved" "\"A.b\"")).toOption.isNone &&
        (Manifest.parse (manifestWith "Tiny.a" "\"A.b is checked\"")).toOption.isNone &&
        (Manifest.parse (manifestWith "Tiny.a" "\"A.b\""
          "\"Helper (checked by the kernel)\"")).toOption.isNone),
    ("audit records: a writer of source records refuses a module and a declaration that do not \
      have the shape of a Lean name, and takes those that have it",
      (writeSvg (source "M" "M.«a b»")).toOption.isSome &&
        (writeSvg (source "M" "is proved")).toOption.isNone &&
        (writeSvg (source "checked by the kernel" "M.a")).toOption.isNone),
    ("audit records: two figures that are different declarations are found to be written alike \
      when Lean writes their names with the same characters, and not otherwise; a name whose \
      component holds a closing guillemet is written with the shape of a name",
      spaced.decl != quoted.decl && spaced.decl.toString == quoted.decl.toString &&
        (figuresAlike? #[spaced, quoted]).isSome && (figuresAlike? #[spaced, spaced]).isNone &&
        (figuresAlike? #[spaced, alikeFigure `Fig.Z.other `Fig.B]).isNone &&
        nameShaped quoted.decl.toString),
    ("audit records: the extensions of PILean's figures and links have the number of their \
      layout in their names; a name without a number or with another number is another layout",
      layoutName `PILean.Trust.figureExt == `PILean.Trust.figureExt.layout2 &&
        figureExt.toEnvExtension.name == layoutName `PILean.Trust.figureExt &&
        figureTheoremExt.toEnvExtension.name == layoutName `PILean.Trust.figureTheoremExt &&
        weakTheoremExt.toEnvExtension.name == layoutName `PILean.Trust.weakTheoremExt &&
        otherLayout? #[`Lean.declRangeExt, `PILean.Trust.figureTheoremExt] ==
          some `PILean.Trust.figureTheoremExt &&
        otherLayout? #[`PILean.Trust.figureExt.layout1] == some `PILean.Trust.figureExt.layout1 &&
        (otherLayout? #[`Lean.declRangeExt, `PILean.Trust.figureExt.layout2,
          `PILean.Trust.weakTheoremExt.layout2]).isNone),
    ("audit records: the folder of a package that Lake clones is named without the guillemets \
      of its name in the manifest, with its folder below the clone (subDir)",
      clonedPackageDir "/w/.lake/packages" "«pilean-verso-manual»" (some "verso/manual") ==
          "/w/.lake/packages/pilean-verso-manual/verso/manual" &&
        clonedPackageDir "/w/.lake/packages" "verso" none == "/w/.lake/packages/verso" && ws)]

end PILeanTest.AuditRelay
