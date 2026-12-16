/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Text.TeXFull
import PILean.Trust.Audit
import PILean.Trust.AuditSources

/-!
# The LeAnTeX that a build uses

* **The record** (`PILean.Trust.leantexBuild`): it reads; its revision is the one that
  `lake-manifest.json` and `lakefile.lean` pin; it has every source file of LeAnTeX's libraries,
  every font file with the SHA-256 that LeAnTeX's manifest gives it (computed from the bytes by
  `pilean-leantex-build`), and every `.olean` file of LeAnTeX's libraries.
* **The identities.** The text engine names the revision and the identity of the record, and no
  font is `unchecked`; `rendererId` and the audit's identity cover the record.
* **The audit** reads LeAnTeX's `.olean` files only when they are the recorded ones
  (`leantexFilesProblem?`): it finds a changed hash, a missing file, and a file of LeAnTeX's roots
  that the record does not list. A consumer uses PILean's separate copy only when
  Lake verifies an identical build record (`tools/Consumer.lean`).
* **The program** `pilean-leantex-build` refuses a folder whose commit differs from the manifest,
  a folder without a revision, and a usage error.

## Main definitions

* `checks`, `ioChecks`.
-/

namespace PILeanTest.LeantexTrust

open PILean PILean.Trust

/-- True if `t` occurs in `s`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The checks that need no file. -/
def checks : Array (String × Bool) :=
  let b := leantexBuild
  let fonts := LeAnTeX.Fonts.fullFiles
  #[("leantex: the build's record reads, with sources, fonts and .olean files",
      (LeantexBuild.parse? leantexBuildText).isSome && b.sources.size > 100 &&
        b.fonts.size == 29 && b.oleans.size > 100 &&
        b.sources.any (·.1 == "LeAnTeX/Backend/Label.lean") &&
        b.oleans.any (·.1 == "LeAnTeXFonts/Full.olean")),
    ("leantex: each font has, in the record, the SHA-256 of LeAnTeX's manifest",
      fonts.all fun f => leantexFontHash? f.name == some f.sha256),
    ("leantex: the engines name the revision, the record and every font, none unchecked",
      [TextEngine.tex, TextEngine.texSans, TextEngine.texFull].all fun e =>
        has e.id s!"LeAnTeX {leantexBuild.revision} {leantexIdentity}" &&
          !has e.id "unchecked"),
    ("leantex: the renderer and the audit's identity cover the record",
      rendererInputs.back? == some ("leantex/BUILD", leantexBuildText) &&
        auditSources.any (· == (".lake/build/leantex/BUILD", leantexBuildText))),
    ("leantex: a record with a line of another form, or without a revision, does not read",
      (LeantexBuild.parse? (leantexBuildText ++ "other line\n")).isNone &&
        (LeantexBuild.parse? ((leantexBuildText.splitOn "\n").filter
          (!·.startsWith "revision") |> "\n".intercalate)).isNone),
    ("leantex: the checked texts name LeAnTeX at its revision as a trusted library",
      has (linkedCheckedText "T") s!"LeAnTeX at revision {leantexBuild.revision}" &&
        builtinLibraries.any (·.name == "LeAnTeX"))]

/-- The checks of the files: the pins, the audit's check of the `.olean` files, and the program. -/
def ioChecks : IO (Array (String × Bool)) := do
  let consumer ← IO.Process.output {
    cmd := "lean", args := #["--run", "tools/Consumer.lean"] }
  unless consumer.exitCode == 0 do IO.eprintln (consumer.stdout ++ consumer.stderr)
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let lakefile ← IO.FS.readFile "lakefile.lean"
  let sys := AuditSys.real
  let dir := buildLeantexDir
  let some (p, _) := leantexBuild.oleans[0]? | return #[("leantex: the record has files", false)]
  let changedOleans := leantexBuild.oleans.map fun (q, h) =>
    (q, if q == p then "0" ++ (h.drop 1).toString else h)
  let changed : LeantexBuild := { leantexBuild with oleans := changedOleans }
  let missingOleans := leantexBuild.oleans.push ("LeAnTeX/Nope.olean", leantexBuild.oleans[0]!.2)
  let missing : LeantexBuild := { leantexBuild with oleans := missingOleans }
  let own ← leantexFilesProblem? sys dir
  let bad ← leantexFilesProblem? sys dir changed
  let gone ← leantexFilesProblem? sys dir missing
  let some (unlisted, _) := leantexBuild.oleans.back?
    | return #[("leantex: the record has files", false)]
  let fewer : LeantexBuild := { leantexBuild with oleans := leantexBuild.oleans.pop }
  let extra ← leantexFilesProblem? sys dir fewer
  -- the folder of LeAnTeX of PILean's own workspace
  let ownDir ← IO.FS.realPath ".lake/packages/leantex/.lake/build/lib/lean"
  let pkgTmp ← IO.FS.createTempDir
  let pkgLib := pkgTmp / ".lake" / "build" / "lib" / "lean"
  let pkgTex := pkgTmp / ".lake" / "packages" / "leantex" / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll pkgLib
  IO.FS.createDirAll pkgTex
  let without ← ownLeantexDir? pkgLib
  IO.FS.writeFile (pkgTex / "LeAnTeX.olean") ""
  let with_ ← ownLeantexDir? pkgLib
  IO.FS.removeDirAll pkgTmp
  -- the program on small folders
  let tmp ← IO.FS.createTempDir
  let exe := ((← IO.appPath).parent.getD ".") / "pilean-leantex-build"
  let mk := fun (head rev : Option String) => do
    let d := tmp / s!"pkg{head.getD "-"}{rev.getD "-"}"
    IO.FS.createDirAll (d / "fonts" / "newcomputermodern")
    IO.FS.createDirAll (d / ".lake")
    if let some h := head then
      IO.FS.createDirAll (d / ".git")
      IO.FS.writeFile (d / ".git" / "HEAD") (h ++ "\n")
    for f in ["LeAnTeX.lean", "LeAnTeXFonts.lean", "lakefile.lean", "lean-toolchain",
        "fonts/MANIFEST.tsv", "fonts/GUST-FONT-LICENSE.txt", "fonts/LPPL-1.3c.txt",
        "fonts/newcomputermodern/License.txt"] do
      IO.FS.writeFile (d / f) "x"
    let m := d / "manifest.json"
    IO.FS.writeFile m (match rev with
      | some r => s!"\{\"packages\": [\{\"name\": \"leantex\", \"rev\": \"{r}\"}]}"
      | none => "{\"packages\": []}")
    let lib := d / "lib"
    IO.FS.createDirAll lib
    IO.FS.writeFile (lib / "LeAnTeX.olean") "o"
    IO.FS.writeFile (lib / "LeAnTeXFonts.olean") "o"
    IO.Process.output
      { cmd := exe.toString, args := #[(d / "BUILD").toString, d.toString, lib.toString,
          m.toString] }
  let a := String.ofList (List.replicate 40 'a')
  let c := String.ofList (List.replicate 40 'c')
  let differ ← mk (some a) (some c)
  let neither ← mk none none
  let fromHead ← mk (some a) none
  let usage ← IO.Process.output { cmd := exe.toString, args := #["x"] }
  let headText ← (do
    let t ← IO.FS.readFile (tmp / s!"pkg{a}-" / "BUILD")
    pure (some t)) <|> pure none
  IO.FS.removeDirAll tmp
  return #[("leantex: a consumer records its workspace and only reuses a matching audit folder",
      consumer.exitCode == 0),
    ("leantex: lake-manifest.json and lakefile.lean pin the revision of the record",
      has manifest s!"\"rev\": \"{leantexBuild.revision}\"" &&
        has lakefile s!"\"{leantexBuild.revision}\"" &&
        Text.TeX.leantexRevision == leantexBuild.revision),
    ("leantex: the audit reads LeAnTeX's .olean files of its build, and refuses a changed hash and \
        a missing file", own.isNone && bad == some p && gone == some "LeAnTeX/Nope.olean"),
    ("leantex: the audit refuses a file of LeAnTeX's roots in its folder that the record does not \
        list", extra == some unlisted),
    ("leantex: the audit's folder of LeAnTeX is that of PILean's own workspace, found from the \
        folder of PILean's .olean files",
      buildLeantexDir == ownDir.toString && without.isNone && with_ == some pkgTex),
    ("leantex: pilean-leantex-build refuses a commit that differs from the manifest, no revision, \
        and a usage error; it takes the commit of the folder",
      differ.exitCode == 1 && neither.exitCode == 1 && usage.exitCode == 2 &&
        fromHead.exitCode == 0 && (headText.map (has · s!"revision {a}\n")).getD false)]

end PILeanTest.LeantexTrust
