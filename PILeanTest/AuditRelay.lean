/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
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
* `identityChecks`: in a copy of the repository, a change to a source file that leaves every
  `.olean` file the same still changes the identity after an incremental build, to the identity
  computed again over the files; and a change after the build is refused at run time.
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
  let b ← IO.Process.output { cmd := lake, args := #["build", "Tiny"], cwd := tiny }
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
  IO.FS.writeFile (out / "manifest.json") ("{\"format\":\"pilean-manifest-8\",\"files\":[" ++
    ",".intercalate (["F/ok.svg", "F/none.svg", "F/sub/ok.svg"].map entry) ++
    "]}")
  let grants ← manifestFiles sysR (out / "manifest.json").toString
  IO.FS.writeFile (out / "linked.json") ("{\"format\":\"pilean-manifest-8\",\"files\":[" ++
    entry "F/link.svg" ++ "]}")
  let linkedGrants ← manifestFiles sysR (out / "linked.json").toString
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
        library and the module \"Tiny." && onlyRun.exitCode == 1 &&
        has onlyRun.stdout "not used: \"" &&
        has onlyRun.stdout "which holds modules of PILean's library and no other",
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
        (linkedGrants matches .error (.entry (.notPlain _))), clean)]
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
`PILean.lean`, every `.lean` file below `PILean`, the program's root, the lakefile and the
toolchain file (`auditIdentityOf`). -/
partial def identityOver (root : System.FilePath) : IO String := do
  let rec walk (dir : System.FilePath) (rel : String) : IO (Array String) := do
    let mut out := #[]
    for e in ← dir.readDir do
      if ← e.path.isDir then out := out ++ (← walk e.path s!"{rel}/{e.fileName}")
      else if e.fileName.endsWith ".lean" then out := out.push s!"{rel}/{e.fileName}"
    return out
  let files := (← walk (root / "PILean") "PILean") ++
    #["PILean.lean", "PILeanTest/Audit.lean", "lakefile.lean", "lean-toolchain"]
  let srcs ← files.mapM fun (p : String) => return (p, ← IO.FS.readFile (root / p))
  return auditIdentityOf leanVersionLine srcs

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
      run! "/bin/cp" #["-c", "-R", p, (copy / p).toString]
    run! "/bin/cp" #["verso/manual/PILeanVersoManual/Table.lean",
      (copy / "verso" / "manual" / "PILeanVersoManual" / "Table.lean").toString]
    run! "/bin/cp" #["-c", "-R", ".lake/build", (copy / ".lake" / "build").toString]
    let file := copy / "PILean" / "Trust" / "Sha256Proofs.lean"
    IO.FS.writeFile file ((← IO.FS.readFile file) ++ "\n-- A comment that changes no `.olean` file.\n")
    let b ← IO.Process.output { cmd := lake, args := #["build", "pilean-audit"], cwd := copy }
    let exe := (copy / ".lake" / "build" / "bin" / "pilean-audit").toString
    let after ← IO.Process.output { cmd := exe, args := #["--identity"] }
    let want ← identityOver copy
    IO.FS.writeFile file ((← IO.FS.readFile file) ++ "-- A change after the build.\n")
    let stale ← IO.Process.output { cmd := exe, args := #["--identity"] }
    let ok1 := b.exitCode == 0 && after.exitCode == 0 && after.stdout == want ++ "\n" &&
      want != auditIdentity
    let ok2 := stale.exitCode == 2 && grammarOk stale.stdout stale.exitCode &&
      has stale.stdout "not the identity that this program was built from"
    unless ok1 && ok2 do
      IO.eprintln s!"{b.stdout}{b.stderr}\n{after.stdout}{after.stderr}\nwant {want}\n\
        {stale.stdout}{stale.stderr}"
    return #[
      ("audit identity: after a change to a source file that changes no .olean file, an \
        incremental build gives the identity computed again over the files", ok1),
      ("audit identity: a change to the sources after the build is refused at run time", ok2)]

end PILeanTest.AuditRelay
