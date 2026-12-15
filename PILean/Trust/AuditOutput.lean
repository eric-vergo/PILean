/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Untrusted

/-!
# The lines that `pilean-audit` prints

Every line of the audit's standard output is a value of `AuditLine`, printed by `AuditLine.render`.
Each constructor has its own fixed words, which are written in this file only. Every text that the
audit did not write itself (a name, a statement, a path, a package, an axiom, a message of Lean or of
the file system, a field of a manifest) is an `Untrusted` field of the line. This file cannot read
the text of an `Untrusted` (its field is private to `PILean.Trust.Untrusted`), so it can only show
it as a quoted field (`Untrusted.quoted`). Thus no text of a project can begin a line, end one, or
place words of the audit outside a quoted field.

## The grammar

```
line    := indent tag ":" ( " " body )?
indent  := "  " for the tags established, statement, axioms, trusted libraries, not checked,
           refused link and note, and nothing for every other tag
tag     := own | work
own     := one of the words of `OwnTag.word`: the lines that only the first process prints
work    := one of the words of `WorkTag.word`: the lines of the audit's work
body    := ( text | field )*
text    := printable ASCII other than `"` and `\`, or one of the quotation marks “ and ”
field   := `"` ( printable ASCII other than `"` and `\` | escape )* `"`
escape  := `\"` | `\\` | `\n` | `\r` | `\t` | `\u{` 1 to 6 lowercase hexadecimal digits `}`
```

A line is at most `maxAuditLineBytes` bytes (4 MiB) without its line feed, and a run prints at most
`maxAuditLines` lines and `maxAuditBytes` bytes. The emitter (`AuditOut` in
`PILean.Trust.Audit`) holds every line to these bounds, and the fields and lists of a line are cut
so that no line of the audit comes near the first (`Untrusted.maxShown`, `Untrusted.maxListed`).

The last line is the summary (`AuditCounts.summary`), in the form

```
summary: figures=F ok=O established=E not-established=N differences=D not-registered=R
  not-listed=L refused-links=K not-classified=C refusals=X subset=S self-check=Y exit=Z
```

on one line. Each count is the number of lines of that tag above it; `subset` is `yes` when there
is a line `not audited`, `self-check` is `yes` when there is a line `self-check`, and `exit` is the
exit code (`AuditCounts.exitCode`): 2 if there is a line `refused`, otherwise 1 if there is no line
`figure`, or a line `not established`, `difference`, `not registered`, `not listed` or `not
classified`, otherwise 0.

## Main definitions

* `OwnTag`, `WorkTag`, `AuditTag`, `AuditLine`, `AuditLine.render`
* `AuditCounts`, `AuditCounts.exitCode`, `AuditCounts.summary`
* `auditLineTag?`: the tag of a line that follows the grammar; `workLineTag?`: the tag of a line of
  the work, the only lines of the confined process that the first process prints
* `maxAuditLineBytes`, `maxAuditLines`, `maxAuditBytes`: the bounds of the output
-/

namespace PILean.Trust

/-! ### Bounds -/

/-- The most bytes of a line of the audit's output, without its line feed: 4 MiB. A field is at most
`Untrusted.maxShown` bytes and a note, a list at most `Untrusted.maxListed` fields, and no line has
more than 34 fields, so a line of the audit is below 2.3 MB. -/
def maxAuditLineBytes : Nat := 4 * 1024 * 1024

/-- The most lines that a run of the audit prints. -/
def maxAuditLines : Nat := 1000000

/-- The most bytes that a run of the audit prints, line feeds included: 256 MiB. -/
def maxAuditBytes : Nat := 256 * 1024 * 1024

/-! ### Tags -/

/-- The tags of the lines that only the first process prints: the process that the reader starts.
The first process never prints a line of the confined process with one of these tags
(`workLineTag?`). -/
inductive OwnTag where
  /-- `pilean-audit` -/
  | header
  /-- `lean` -/
  | lean
  /-- `pilean` -/
  | pilean
  /-- `leantex` -/
  | leantex
  /-- `self-check` -/
  | selfCheck
  /-- `not used` -/
  | notUsed
  /-- `reads` -/
  | reads
  /-- `confined` -/
  | confined
  /-- `unconfined` -/
  | unconfined
  /-- `nothing established` -/
  | nothingEstablished
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The tags of the lines of the audit's work: the confined process prints them, or the first
process in a run without confinement. The first process prints its own refusals with the tag
`refused` and its summary with the tag `summary` too. -/
inductive WorkTag where
  /-- `probes` -/
  | probes
  /-- `folder` -/
  | folder
  /-- `loaded` -/
  | loaded
  /-- `not audited` -/
  | notAudited
  /-- `not run` -/
  | notRun
  /-- `trusted` -/
  | trusted
  /-- `kernel` -/
  | kernel
  /-- `figure` -/
  | figure
  /-- `not classified` -/
  | notClassified
  /-- `not established` -/
  | notEstablished
  /-- `refused link` -/
  | refusedLink
  /-- `established` -/
  | established
  /-- `statement` -/
  | statement
  /-- `axioms` -/
  | axioms
  /-- `trusted libraries` -/
  | trustedLibraries
  /-- `not checked` -/
  | notChecked
  /-- `difference` -/
  | difference
  /-- `not registered` -/
  | notRegistered
  /-- `not listed` -/
  | notListed
  /-- `ok` -/
  | ok
  /-- `note` -/
  | note
  /-- `refused` -/
  | refused
  /-- `summary` -/
  | summary
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The tag that starts a line of the audit's output: a tag of the first process or of the work. -/
inductive AuditTag where
  /-- A tag that only the first process prints. -/
  | own (t : OwnTag)
  /-- A tag of the work. -/
  | work (t : WorkTag)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The word of the tag, as a line starts with it. -/
def OwnTag.word : OwnTag → String
  | .header => "pilean-audit"
  | .lean => "lean"
  | .pilean => "pilean"
  | .leantex => "leantex"
  | .selfCheck => "self-check"
  | .notUsed => "not used"
  | .reads => "reads"
  | .confined => "confined"
  | .unconfined => "unconfined"
  | .nothingEstablished => "nothing established"

/-- The word of the tag, as a line starts with it. -/
def WorkTag.word : WorkTag → String
  | .probes => "probes"
  | .folder => "folder"
  | .loaded => "loaded"
  | .notAudited => "not audited"
  | .notRun => "not run"
  | .trusted => "trusted"
  | .kernel => "kernel"
  | .figure => "figure"
  | .notClassified => "not classified"
  | .notEstablished => "not established"
  | .refusedLink => "refused link"
  | .established => "established"
  | .statement => "statement"
  | .axioms => "axioms"
  | .trustedLibraries => "trusted libraries"
  | .notChecked => "not checked"
  | .difference => "difference"
  | .notRegistered => "not registered"
  | .notListed => "not listed"
  | .ok => "ok"
  | .note => "note"
  | .refused => "refused"
  | .summary => "summary"

/-- Every tag of the first process. -/
def OwnTag.all : List OwnTag :=
  [.header, .lean, .pilean, .leantex, .selfCheck, .notUsed, .reads, .confined, .unconfined,
    .nothingEstablished]

/-- Every tag of the work. -/
def WorkTag.all : List WorkTag :=
  [.probes, .folder, .loaded, .notAudited, .notRun, .trusted, .kernel, .figure,
    .notClassified, .notEstablished, .refusedLink, .established, .statement, .axioms,
    .trustedLibraries, .notChecked, .difference, .notRegistered, .notListed, .ok, .note, .refused,
    .summary]

/-- The word of the tag, as a line starts with it. -/
def AuditTag.word : AuditTag → String
  | .own t => t.word
  | .work t => t.word

/-- Every tag. -/
def AuditTag.all : List AuditTag := OwnTag.all.map .own ++ WorkTag.all.map .work

/-- True for the tags of the lines that belong to the figure above them: they are indented by two
spaces. -/
def WorkTag.indented : WorkTag → Bool
  | .established | .statement | .axioms | .trustedLibraries | .notChecked | .refusedLink
  | .note => true
  | _ => false

/-- True for the tags of the lines that are indented by two spaces (`WorkTag.indented`). -/
def AuditTag.indented : AuditTag → Bool
  | .own _ => false
  | .work t => t.indented

/-- What a line starts with: its indentation, its tag's word and `:`. -/
def AuditTag.lead (t : AuditTag) : String :=
  (if t.indented then "  " else "") ++ t.word ++ ":"

/-! ### The parts of lines -/

/-- The standing that the audit gives a figure. -/
inductive AuditStanding where
  /-- `linked` -/
  | linked
  /-- `linked-floating` -/
  | linkedFloating
  /-- `partial` -/
  | partialStatement
  /-- `conditional` -/
  | conditional
  /-- An illustration. -/
  | illustration
  /-- An illustration whose linked theorems the check refused. -/
  | refusedIllustration
  deriving BEq, Inhabited

/-- The standing's word, as the records write it; a refused illustration adds what was refused. -/
def AuditStanding.word : AuditStanding → String
  | .linked => "linked"
  | .linkedFloating => "linked-floating"
  | .partialStatement => "partial"
  | .conditional => "conditional"
  | .illustration => "illustration"
  | .refusedIllustration => "illustration (PILean accepted no linked theorem for it)"

/-- An operation that the confined process tries before it reads a file of the project. -/
inductive Probe where
  /-- Writing a file. -/
  | write (file : Untrusted)
  /-- Binding a socket. -/
  | bind
  /-- Connecting to a port of `127.0.0.1`. -/
  | connect (port : Nat)
  /-- Starting a process. -/
  | spawn
  /-- Reading a file outside the folders. -/
  | read (target : Untrusted)
  deriving Inhabited

/-- The probe, as the output names it. -/
def Probe.render : Probe → String
  | .write f => s!"writing {f.quoted}"
  | .bind => "binding a socket to 127.0.0.1"
  | .connect p => s!"connecting to 127.0.0.1:{p}"
  | .spawn => "starting /usr/bin/touch"
  | .read t => s!"reading {t.quoted}"

/-- Why the audit cannot read an `.olean` file of the folders given. -/
inductive HeaderProblem where
  /-- The file cannot be read. -/
  | unreadable (file : Untrusted)
  /-- The file does not start as an `.olean` file. -/
  | notOlean (file : Untrusted)
  /-- Another Lean wrote the file. -/
  | otherLean (file lean : Untrusted)
  /-- The file's root object is not inside it. -/
  | cut (file : Untrusted)
  /-- The file is larger than the bound. -/
  | tooLarge (file : Untrusted) (bound : Nat)
  deriving Inhabited

/-- The reason, as the output says it. -/
def HeaderProblem.render : HeaderProblem → String
  | .unreadable f => s!"{f.quoted} cannot be read"
  | .notOlean f => s!"{f.quoted} is not an .olean file"
  | .otherLean f l => s!"{f.quoted} was not written by {l.quoted}"
  | .cut f => s!"{f.quoted} is cut or damaged: its root object is not inside the file"
  | .tooLarge f b => s!"{f.quoted} is larger than {b} bytes, the most that the audit reads of one \
      file of a module"

/-- Why the standing of a figure with a theorem is not established. -/
inductive Problem where
  /-- The record names another module than the declaration's. -/
  | recordModule (recorded declared : Untrusted)
  /-- The record names another file than the module's. -/
  | recordFile (recorded expected : Untrusted)
  /-- A link trusts a root that the auditor did not name with `--trust`. -/
  | authorTrust (root dir pkg : Untrusted)
  /-- The standing rests on something that the kernel check cannot take. -/
  | restsOn (what : Untrusted)
  /-- The kernel refuses a declaration. -/
  | kernelRefuses (message : Untrusted)
  /-- A theorem depends on an axiom that is not a standard one. -/
  | axiom_ (thm ax : Untrusted)
  /-- A theorem of the standing has no declaration. -/
  | noDeclaration (thm : Untrusted)
  /-- A mark of the picture is not seen when the audit draws it (`PILean.Picture.visibility`). -/
  | notSeen (what : Untrusted)
  /-- The audit could not rebuild the picture from the kernel's term of its value, so it did not
  draw it (`PILean.Trust.Decode.rebuild`). -/
  | notRebuilt (why : Untrusted)
  deriving Inhabited

/-- The reason, as the output says it. -/
def Problem.render : Problem → String
  | .recordModule r d => s!"its record names the module {r.quoted}, but it is declared in {d.quoted}"
  | .recordFile r e => s!"its record names the file {r.quoted}, but its module's file is {e.quoted}"
  | .authorTrust t dir pkg =>
    s!"the author chose to trust the root {t.quoted} for its theorems. The audit takes a root as \
      given only when you name it with --trust ROOT=PACKAGE. Its modules are read from \
      {dir.quoted} and record the package {pkg.quoted}. That package can be the author's own \
      code: check where its files come from before you take it as given"
  | .restsOn w => s!"its standing rests on {w.quoted}"
  | .kernelRefuses m => s!"the kernel refuses a declaration that its standing rests on: {m.quoted}"
  | .axiom_ t a => s!"{t.quoted} depends on the axiom {a.quoted}, as the audit collects the axioms \
      from the checked declarations"
  | .noDeclaration t => s!"the audit finds no declaration of its theorem {t.quoted}"
  | .notSeen w => s!"the audit drew the picture with its own renderer, and a mark is not seen: \
      {w.quoted}. This check is compiled code, not a proof"
  | .notRebuilt w => s!"the audit could not rebuild the picture from the kernel's term of its \
      value, so it did not draw it: {w.quoted}"

/-- Where a claim that the audit compares comes from: the manifest's entry or the source record of
a file, each by the file's path in the manifest. -/
inductive ClaimSource where
  /-- The manifest's entry of the file. -/
  | manifest (path : Untrusted)
  /-- The source record in the file. -/
  | record (path : Untrusted)
  deriving Inhabited

/-- The place, as the output names it. -/
def ClaimSource.render : ClaimSource → String
  | .manifest p => s!"the manifest's entry {p.quoted}"
  | .record p => s!"the record of {p.quoted}"

/-- A list of texts that can be absent, as the output shows it. -/
def showOptList : Option (Array Untrusted) → String
  | none => "none"
  | some us => s!"[{if us.isEmpty then "" else Untrusted.list us}]"

/-- A difference between the audit and the manifest or the records. -/
inductive Difference where
  /-- The standing differs. -/
  | standing (src : ClaimSource) (claimed : Option Untrusted) (audit : AuditStanding)
  /-- The theorems differ. -/
  | theorems (src : ClaimSource) (claimed audit : Option (Array Untrusted))
  /-- The trusted libraries differ. -/
  | trusted (src : ClaimSource) (claimed audit : Option (Array Untrusted))
  /-- Whether the check refused the links differs. -/
  | refused (src : ClaimSource) (claimed audit : Bool)
  /-- A file's record cannot be read. -/
  | recordUnreadable (path message : Untrusted)
  /-- A file of the manifest is missing. -/
  | recordMissing (path : Untrusted)
  /-- The manifest names a figure of the build that the audit could not classify. -/
  | unclassified (path : Untrusted)
  /-- The manifest cannot be read as a manifest. -/
  | manifestInvalid (message : Untrusted)
  deriving Inhabited

/-- The difference, as the output says it. -/
def Difference.render : Difference → String
  | .standing s c a =>
    s!"{s.render} claims the standing {(c.map (·.quoted)).getD "none"}, the audit gives {a.word}"
  | .theorems s c a =>
    s!"{s.render} claims the theorems {showOptList c}, the audit gives {showOptList a}"
  | .trusted s c a =>
    s!"{s.render} claims the trusted libraries {showOptList c}, the audit gives {showOptList a}"
  | .refused s c a =>
    s!"{s.render} claims refused {c}, the audit gives {a}"
  | .recordUnreadable p m => s!"the record of {p.quoted} cannot be read: {m.quoted}"
  | .recordMissing p => s!"the file {p.quoted} does not exist in the manifest's folder"
  | .unclassified p => s!"the manifest's entry {p.quoted} names a figure of the build that the \
      audit could not classify (the line “not classified” above)"
  | .manifestInvalid m => s!"the manifest is invalid: {m.quoted}"

/-- The kind of folder on the command line. -/
inductive FolderFlag where
  /-- `--lib` -/
  | lib
  /-- `--project` -/
  | project
  deriving BEq, Inhabited

/-- The flag, as written on the command line. -/
def FolderFlag.render : FolderFlag → String
  | .lib => "--lib"
  | .project => "--project"

/-- Why a folder of the command line is too broad for the audit to read. -/
inductive BroadFolder where
  /-- The folder `/`. -/
  | root
  /-- A folder of the system. -/
  | system
  /-- A home folder. -/
  | home
  /-- A folder that holds a home folder. -/
  | holdsHome (home : Untrusted)
  /-- A folder that holds the audit's Lean. -/
  | holdsToolchain
  /-- The folder of temporary files, or one that holds it. -/
  | holdsTemp
  /-- A folder that holds the audit's program or PILean. -/
  | holdsAudit
  /-- The home folder of another user, or a folder inside it. -/
  | otherHome (home : Untrusted)
  /-- A private folder, a folder inside it, or one that holds it. -/
  | privateFolder (dir : Untrusted)
  /-- The root of a volume in `/Volumes`. -/
  | volumeRoot
  deriving Inhabited

/-- The reason, as the output says it. -/
def BroadFolder.render : BroadFolder → String
  | .root => "it is the folder /"
  | .system => "it is a folder of the system"
  | .home => "it is a home folder"
  | .holdsHome h => s!"it holds the home folder {h.quoted}"
  | .holdsToolchain => "it holds the Lean that the audit was built with"
  | .holdsTemp => "it is the folder of temporary files (TMPDIR) or holds it"
  | .holdsAudit => "it holds the audit's own program or its PILean"
  | .otherHome h => s!"it is in the home folder {h.quoted} of another user"
  | .privateFolder d => s!"it is the private folder {d.quoted}, is inside it, or holds it"
  | .volumeRoot => "it is the root of a volume in /Volumes"

/-- A flag of the command line that takes a number. -/
inductive NumberFlag where
  /-- `--timeout` -/
  | timeout
  /-- `--heartbeats` -/
  | heartbeats
  /-- `--wall` -/
  | wall
  deriving Inhabited

/-- The flag, as written on the command line. -/
def NumberFlag.render : NumberFlag → String
  | .timeout => "--timeout"
  | .heartbeats => "--heartbeats"
  | .wall => "--wall"

/-- What is wrong with the command line. -/
inductive ArgProblem where
  /-- An argument that the audit does not know, or a flag without its value. -/
  | unknown (arg : Untrusted)
  /-- A value of `--trust` that is not `ROOT=PACKAGE`. -/
  | trustForm (arg : Untrusted)
  /-- A value of a flag that is not a number. -/
  | notNumber (flag : NumberFlag) (arg : Untrusted)
  /-- A value of a flag that is 0. -/
  | zero (flag : NumberFlag)
  deriving Inhabited

/-- The problem, as the output says it. -/
def ArgProblem.render : ArgProblem → String
  | .unknown a => s!"unknown argument {a.quoted}, or a flag without its value"
  | .trustForm a => s!"--trust {a.quoted}: write ROOT=PACKAGE"
  | .notNumber f a => s!"{f.render} {a.quoted}: not a number"
  | .zero f => s!"{f.render}: give a number above 0"

/-- The usage of the program, on one line. -/
def auditUsageText : String :=
  "usage: pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE] \
    [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--wall SECONDS] \
    [--self-check] [--unconfined], or pilean-audit --identity"

/-- An entry that the first process finds in a folder or among the files that it is about to give
the confined process to read, and that it refuses (`grantProblem?` in `PILean.Trust.Audit`). -/
inductive EntryProblem where
  /-- A regular file with more than one name (hard link). -/
  | hardLink (path : Untrusted) (links : Nat)
  /-- An entry that is neither a regular file nor a folder: a symbolic link, a FIFO, a socket or a
  device. -/
  | notPlain (path : Untrusted)
  deriving Inhabited

/-- The problem, as the output says it. -/
def EntryProblem.render : EntryProblem → String
  | .hardLink p n => s!"the file {p.quoted} has {n} names (hard links). The project's build runs \
      the author's code as you, and that code can give one of your private files a second name \
      inside a build folder, where the confined process could read it. Build the project again so \
      that each file has one name (for example without Lake's cache of build outputs)"
  | .notPlain p => s!"{p.quoted} is a symbolic link, a FIFO, a socket or a device. The audit \
      gives the confined process only folders of regular files and folders, and regular files"

/-- Why the audit stops reading a folder of `.olean` files. -/
inductive WalkProblem where
  /-- A folder cannot be read. -/
  | folder (dir message : Untrusted)
  /-- An entry of a folder cannot be examined. -/
  | entry (path message : Untrusted)
  /-- The folders go deeper than the bound. -/
  | deep (dir : Untrusted) (bound : Nat)
  /-- The folders have more entries than the bound. -/
  | many (dir : Untrusted) (bound : Nat)
  /-- An entry that the audit does not read in a folder that it gives the confined process. -/
  | odd (problem : EntryProblem)
  deriving Inhabited

/-- The problem, as the output says it. -/
def WalkProblem.render : WalkProblem → String
  | .folder d m => s!"the folder {d.quoted} cannot be read: {m.quoted}"
  | .entry p m => s!"the entry {p.quoted} cannot be examined, for example because it was removed \
      while the audit read its folder: {m.quoted}"
  | .deep d b => s!"the folder {d.quoted} has folders more than {b} levels deep"
  | .many d b => s!"the folder {d.quoted} and the folders below it have more than {b} entries"
  | .odd p => p.render

/-- What the confined process may read, as the first process gives it. -/
inductive ReadGrant where
  /-- A folder and everything in it. -/
  | folder (dir : Untrusted)
  /-- One file. -/
  | file (path : Untrusted)
  /-- The files that a manifest lists, each inside the manifest's folder. -/
  | listed (count : Nat) (dir : Untrusted)
  deriving Inhabited

/-- The grant, as the output says it. -/
def ReadGrant.render : ReadGrant → String
  | .folder d => s!"the folder {d.quoted} and everything in it"
  | .file f => s!"the file {f.quoted}"
  | .listed n d => s!"{n} files that the manifest lists, each a regular file inside {d.quoted}"

/-- Why the first process prints no line of the confined process (`childVerdict` in
`PILean.Trust.Audit`). -/
inductive ChildProblem where
  /-- A line that does not follow the grammar with a tag of the work. -/
  | notGrammar (start : Untrusted) (bytes : Nat)
  /-- A line after the summary. -/
  | afterSummary (start : Untrusted) (bytes : Nat)
  /-- A line longer than `maxAuditLineBytes`. -/
  | tooLong (start : Untrusted)
  /-- More lines or bytes than the bounds of the output. -/
  | tooMuch
  /-- Bytes after the last line feed. -/
  | unterminated (start : Untrusted)
  /-- No summary. -/
  | noSummary
  /-- A summary that does not count the lines above it or does not give the exit code. -/
  | summaryDiffers (summary : Untrusted)
  deriving Inhabited

/-- The most bytes of a line of the confined process that a refusal quotes. -/
def childShownBytes : Nat := 1024

/-- The start of a line that a refusal quotes, as the output says it. -/
def startText (start : Untrusted) (bytes : Nat) : String :=
  if bytes > childShownBytes then s!"{start.quoted} (its first {childShownBytes} of {bytes} bytes)"
  else start.quoted

/-- The problem, as the output says it. -/
def ChildProblem.render : ChildProblem → String
  | .notGrammar l n => s!"the confined process printed a line that is not of the audit's grammar: \
      {startText l n}"
  | .afterSummary l n => s!"the confined process printed a line after its summary: {startText l n}"
  | .tooLong l => s!"the confined process printed a line longer than {maxAuditLineBytes} bytes, which \
      the audit never prints: its first {childShownBytes} bytes are {l.quoted}"
  | .tooMuch => s!"the confined process printed more than {maxAuditLines} lines or \
      {maxAuditBytes} bytes, which the audit never prints"
  | .unterminated l => s!"the output of the confined process ended inside a line: {l.quoted}"
  | .noSummary => "the confined process ended without a summary"
  | .summaryDiffers c => s!"the confined process's summary {c.quoted} does not count the lines that \
      it printed or does not give its exit code"

/-- Why the audit stops without establishing anything. -/
inductive Refusal where
  /-- See `Refusal.render`. -/
  | toolchainNotLean (dir lean : Untrusted) (why : HeaderProblem)
  /-- See `Refusal.render`. -/
  | pileanNotThose (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | pileanMissing (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | leantexNotThose (dir file : Untrusted)
  /-- See `Refusal.render`. -/
  | recordUnnumbered (mod ext : Untrusted) (layout : Nat)
  /-- See `Refusal.render`. -/
  | noSuchFolder (flag : FolderFlag) (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | broadFolder (flag : FolderFlag) (dir : Untrusted) (why : BroadFolder)
  /-- See `Refusal.render`. -/
  | toolchainRoot (dir mod toolchain : Untrusted)
  /-- See `Refusal.render`. -/
  | pileanRoot (dir mod pilean : Untrusted)
  /-- See `Refusal.render`. -/
  | leantexRoot (dir mod leantex : Untrusted)
  /-- See `Refusal.render`. -/
  | moduleTwice (mod dir1 dir2 : Untrusted)
  /-- See `Refusal.render`. -/
  | ownCopy (folders : Array Untrusted) (home : Untrusted)
  /-- See `Refusal.render`. -/
  | noModule
  /-- See `Refusal.render`. -/
  | noFolder
  /-- See `Refusal.render`. -/
  | cannotImport (message : Untrusted)
  /-- See `Refusal.render`. -/
  | missingExtensions (names : Array Untrusted)
  /-- See `Refusal.render`. -/
  | trustBuiltin (root pkg : Untrusted)
  /-- See `Refusal.render`. -/
  | trustNoModule (root pkg : Untrusted)
  /-- See `Refusal.render`. -/
  | trustPackage (root pkg mod recorded : Untrusted)
  /-- See `Refusal.render`. -/
  | trustFolders (root pkg : Untrusted)
  /-- See `Refusal.render`. -/
  | trustFigurePackage (root pkg : Untrusted)
  /-- See `Refusal.render`. -/
  | trustImports (mod imp impRoot pkg : Untrusted)
  /-- See `Refusal.render`. -/
  | baseImport (message : Untrusted)
  /-- See `Refusal.render`. -/
  | classifyTime (decl : Untrusted) (secs : Nat)
  /-- See `Refusal.render`. -/
  | classifyHeartbeats (decl : Untrusted) (beats : Nat) (message : Untrusted)
  /-- See `Refusal.render`. -/
  | kernelTime (decl : Untrusted) (secs : Nat)
  /-- See `Refusal.render`. -/
  | manifestUnreadable (message : Untrusted)
  /-- See `Refusal.render`. -/
  | manifestMissing (path : Untrusted)
  /-- See `Refusal.render`. -/
  | manifestBroad (dir : Untrusted) (why : BroadFolder)
  /-- See `Refusal.render`. -/
  | notConfined (outcomes : Array (Probe × Option Untrusted))
  /-- See `Refusal.render`. -/
  | noSandbox
  /-- See `Refusal.render`. -/
  | controlInPath (path : Untrusted)
  /-- See `Refusal.render`. -/
  | environment (names : Array Untrusted)
  /-- See `Refusal.render`. -/
  | crashed (code : Nat)
  /-- See `Refusal.render`. -/
  | wall (secs : Nat)
  /-- See `Refusal.render`. -/
  | interrupted (signal : Nat)
  /-- See `Refusal.render`. -/
  | figuresAlike (name module1 module2 : Untrusted)
  /-- See `Refusal.render`. -/
  | recordLayout (module ext : Untrusted) (reads : Nat)
  /-- See `Refusal.render`. -/
  | childOutput (problem : ChildProblem)
  /-- See `Refusal.render`. -/
  | usage (problem : ArgProblem)
  /-- See `Refusal.render`. -/
  | systemError (message : Untrusted)
  /-- See `Refusal.render`. -/
  | walk (problem : WalkProblem)
  /-- See `Refusal.render`. -/
  | notLakeLayout (flag : FolderFlag) (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | outsideProject (dir project : Untrusted)
  /-- See `Refusal.render`. -/
  | manifestNotRegular (path : Untrusted)
  /-- See `Refusal.render`. -/
  | childStderr (text : Untrusted) (code : Nat)
  /-- See `Refusal.render`. -/
  | environmentUnreadable (message : Untrusted)
  /-- See `Refusal.render`. -/
  | unreadModule (why : HeaderProblem)
  /-- See `Refusal.render`. -/
  | mixedFolder (dir pileanMod other : Untrusted)
  /-- See `Refusal.render`. -/
  | notFolder (path : Untrusted)
  /-- See `Refusal.render`. -/
  | entry (problem : EntryProblem)
  /-- See `Refusal.render`. -/
  | outputBound
  /-- See `Refusal.render`. -/
  | sourcesDiffer (root computed : Untrusted)
  /-- See `Refusal.render`. -/
  | sourcesUnreadable (root message : Untrusted)
  deriving Inhabited

/-- The reason, as the output says it. -/
def Refusal.render : Refusal → String
  | .toolchainNotLean d l why =>
    s!"the library folder {d.quoted} that this program was built with does not hold the .olean \
      files of {l.quoted} ({why.render}). Build pilean-audit again"
  | .pileanNotThose d =>
    s!"the .olean files of PILean in {d.quoted} are not those of the sources that this program \
      was built from. Build pilean-audit again"
  | .pileanMissing d =>
    s!"the folder {d.quoted} does not hold the .olean files of PILean that this program was \
      built with. Build pilean-audit again"
  | .leantexNotThose d f =>
    s!"the .olean file {f.quoted} of LeAnTeX in {d.quoted} is missing or is not the file that \
      the build's record of LeAnTeX names (PILean.Trust.leantexBuild), against which this \
      program's PILean was compiled. Build pilean-audit again"
  | .noSuchFolder f d => s!"{f.render} {d.quoted}: no such folder"
  | .broadFolder f d why =>
    s!"{f.render} {d.quoted}: {why.render}. The audit reads only the folders of a project. Give \
      the project's folder or its .olean folders"
  | .toolchainRoot d m t =>
    s!"the folder {d.quoted} holds the module {m.quoted}, whose root is a root of Lean's own \
      libraries. The audit reads those only from {t.quoted}"
  | .pileanRoot d m p =>
    s!"the folder {d.quoted} holds the module {m.quoted}, whose root is the root of PILean's \
      library. The audit reads PILean's library only from its own build, {p.quoted}. Do not give \
      the folder of the project's copy of PILean"
  | .leantexRoot d m l =>
    s!"the folder {d.quoted} holds the module {m.quoted}, whose root is a root of LeAnTeX, which \
      PILean's library imports. The audit reads LeAnTeX only from its own build, {l.quoted}"
  | .moduleTwice m a b => s!"the module {m.quoted} is in two of the folders given: {a.quoted} and \
      {b.quoted}, and this run imports it. The audit reads a module from one folder only. If the \
      figures do not need this module, name the modules to audit with --module; otherwise give \
      only one of the two folders"
  | .ownCopy fs h =>
    s!"the folders {Untrusted.list fs} belong to the package or workspace of {h.quoted}. A reader \
      runs pilean-audit from a PILean that they got themselves. The project's own checks pass \
      --self-check"
  | .noModule => "no module to import: the folders given hold no .olean file other than those of \
      Lean's and PILean's libraries"
  | .noFolder => "give the project's folder (--project) or its .olean folders (--lib)"
  | .cannotImport m => s!"the modules cannot be imported: {m.quoted}"
  | .missingExtensions ns => s!"this program does not register the extensions {Untrusted.list ns}"
  | .trustBuiltin r p =>
    s!"--trust {r.quoted}={p.quoted}: the root is a root of Lean's own libraries or of PILean's \
      library, which the audit takes as given already"
  | .trustNoModule r p => s!"--trust {r.quoted}={p.quoted}: no module of the root is loaded"
  | .trustPackage r p m rec =>
    s!"--trust {r.quoted}={p.quoted}: the module {m.quoted} records the Lake package \
      {rec.quoted}, not {p.quoted}"
  | .trustFolders r p =>
    s!"--trust {r.quoted}={p.quoted}: the modules of the root come from more than one folder"
  | .trustFigurePackage r p =>
    s!"--trust {r.quoted}={p.quoted}: the package is the package of a figure. The audit does not \
      take the author's own code as given"
  | .trustImports m i ir pkg =>
    s!"--trust: the trusted module {m.quoted} imports {i.quoted}, which is not of Lean, of PILean \
      or of a trusted root. Leave out the --trust that needs it, or take {ir.quoted} as given too \
      with --trust ROOT=PACKAGE. Its modules record the package {pkg.quoted}, which can be the \
      author's own code: check where its files come from before you take it as given"
  | .baseImport m => s!"the base of the kernel check cannot be imported: {m.quoted}"
  | .classifyTime d s => s!"the classification of {d.quoted} took more than {s} seconds"
  | .classifyHeartbeats d b m =>
    s!"the classification of {d.quoted} went past the bound of {b} heartbeats: {m.quoted}"
  | .kernelTime d s =>
    s!"the kernel check of what {d.quoted} rests on took more than {s} seconds"
  | .manifestUnreadable m => s!"the manifest cannot be read: {m.quoted}"
  | .manifestMissing p => s!"the manifest cannot be read: no such file {p.quoted}"
  | .manifestBroad d why =>
    s!"the manifest's folder {d.quoted}: {why.render}. Keep the manifest in the folder that \
      pilean-build wrote"
  | .notConfined os =>
    let says := fun (p : Probe × Option Untrusted) => match p.2 with
      | none => s!"{p.1.render} succeeded"
      | some e => s!"{p.1.render} failed, but not as the sandbox denies it: {e.quoted}"
    s!"this process is not confined: {"; ".intercalate (os.map says).toList}. The audit reads no \
      file of the project outside the sandbox"
  | .noSandbox =>
    "this system has no sandbox that pilean-audit can use (/usr/bin/sandbox-exec on macOS). A \
      crafted .olean file can take control of an audit that is not confined. To run it without \
      confinement, for example inside a sandbox of your own, give --unconfined"
  | .controlInPath p => s!"the path {p.quoted} has a control character"
  | .environment ns =>
    s!"the environment sets {Untrusted.list ns}. A program or a script that sets these variables \
      can change what this program loads or runs. Run the pilean-audit that you built, directly, \
      from a clean shell (env -i, or a new terminal), not through Lake, elan or a script of the \
      project"
  | .crashed c =>
    s!"the confined process of the audit ended with the exit code {c}: it crashed, which a \
      crafted .olean file can cause. Nothing is established"
  | .wall s =>
    s!"the audit took more than {s} seconds (--wall); its confined process was stopped. Nothing \
      is established"
  | .interrupted n =>
    s!"the audit got the signal {n}, which asks it to end, before its confined process had ended; \
      the confined process was stopped. Nothing is established"
  | .figuresAlike d a b =>
    s!"two figures, of the modules {a.quoted} and {b.quoted}, are different declarations whose \
      names are written alike: {d.quoted}. A line of the audit, a record and a page name a figure \
      by that text, so the audit cannot say which figure a line is about. Nothing is established"
  | .recordUnnumbered m e k =>
    s!"the module {m.quoted} holds records of figures without a layout number (the extension \
      {e.quoted}): the project was built with a PILean older than layout 2, whose audit \
      establishes nothing (the minimum audit, in PILean's docs/TRUST.md). Build the project with a \
      PILean of layout {k}, the layout that this audit reads. Nothing is established"
  | .recordLayout m e k =>
    s!"the module {m.quoted} holds records of figures in another layout (the extension \
      {e.quoted}) than this audit reads (layout {k}): the project was built with another \
      revision of PILean. Use the newest PILean whose audit reads the layout of the project, or \
      build the project with a PILean of layout {k}. Nothing is established"
  | .childOutput p =>
    s!"{p.render}. The first process printed no line of the confined process. Nothing is \
      established"
  | .usage p => s!"{p.render}. The command line is: {auditUsageText}"
  | .systemError m =>
    s!"the audit stopped on an error of the system: {m.quoted}. Nothing is established"
  | .walk w => s!"{w.render}. The audit reads a folder of .olean files only when it can read all \
      of it. Nothing is established"
  | .notLakeLayout .lib d =>
    s!"--lib {d.quoted}: it is not a folder of .olean files as Lake writes them, whose path ends \
      in lib/lean. Give the .olean folder of a build, for example PROJECT/.lake/build/lib/lean"
  | .notLakeLayout .project d =>
    s!"--project {d.quoted}: it holds no lakefile.lean or lakefile.toml. Give the folder of a Lake \
      project"
  | .outsideProject d p =>
    s!"the build folder {d.quoted} of the project {p.quoted} is outside the project: a symbolic \
      link leads there. The audit reads such a folder only when you give it yourself, after the \
      flag --lib"
  | .manifestNotRegular p =>
    s!"the manifest {p.quoted} is not a regular file: it is a symbolic link or another kind of \
      entry. Give the manifest that pilean-build wrote"
  | .childStderr t c =>
    s!"the confined process wrote to its standard error, which the audit's own code never does, \
      and ended with the exit code {c}: {t.quoted}. The first process printed no line of the \
      confined process. Nothing is established"
  | .environmentUnreadable m =>
    s!"the audit cannot read the environment that it was started with: {m.quoted}"
  | .unreadModule why =>
    let remedy := match why with
      | .otherLean .. => " Another version of Lean wrote this file: a build folder keeps the files \
        of modules that an earlier build made, also after the project moves to another Lean. \
        Delete the build folder that holds the file (the folder .lake/build of its package), build \
        the project again, and run the audit again."
      | _ => ""
    s!"{why.render}.{remedy} A folder that you give is read whole: a file in it that the audit \
      cannot read means that it cannot audit the project. Nothing is established"
  | .mixedFolder d p o =>
    s!"the folder {d.quoted} holds the module {p.quoted} of PILean's library or of LeAnTeX and \
      the module {o.quoted} of another library. The audit reads PILean's library and LeAnTeX only \
      from its own build, and leaves out a folder only when it holds the modules of one of them \
      alone (the project's copy). Nothing is established"
  | .notFolder p =>
    s!"the build folder {p.quoted} exists but is not a folder. Nothing is established"
  | .entry p => s!"{p.render}. Nothing is established"
  | .outputBound =>
    s!"a line of the audit would pass the bounds of its output ({maxAuditLineBytes} bytes a line, \
      {maxAuditLines} lines, {maxAuditBytes} bytes). Nothing is established"
  | .sourcesDiffer r c =>
    s!"the source files in {r.quoted} have the identity {c.quoted}, not the identity that this \
      program was built from: the checkout changed after the build. Build pilean-audit again"
  | .sourcesUnreadable r m =>
    s!"the source files of this program in {r.quoted} cannot be read, so its identity cannot be \
      checked against them: {m.quoted}. Build pilean-audit again in a checkout of PILean"

/-! ### Lines -/

/-- One line of the audit's output. -/
inductive AuditLine where
  /-- The audit's identity, the number of its source files, and the layout of the records of
  figures that it reads (`PILean.Trust.recordLayout`). -/
  | header (identity : Untrusted) (sources : Nat) (layout : Nat)
  /-- The Lean of the audit and its library folder. -/
  | lean (version dir : Untrusted)
  /-- The folder of the audit's PILean. -/
  | pilean (dir : Untrusted)
  /-- The LeAnTeX of the audit, which PILean trusts as its typesetter: its revision, the identity
  of the build's record of it (`PILean.Trust.leantexIdentity`) and the folder of its `.olean`
  files. -/
  | leantex (revision identity dir : Untrusted)
  /-- A self-check: the project's own copy of PILean is used. -/
  | selfCheckOwn
  /-- A self-check asked for with `--self-check`. -/
  | selfCheckGiven
  /-- A self-check, said again before the summary. -/
  | selfCheckEnd
  /-- A folder of a project that holds modules of PILean's library and no other, left out. -/
  | notUsed (dir : Untrusted)
  /-- What the confined process may read. -/
  | reads (grant : ReadGrant)
  /-- The run is confined (`confinedText`). -/
  | confined
  /-- The run is not confined (`unconfinedText`). -/
  | unconfined
  /-- No figure was audited (`nothingEstablishedText`). -/
  | nothingEstablished
  /-- The probes that the sandbox denied. -/
  | probes (denied : Array Probe)
  /-- A folder that the modules are read from. -/
  | folder (dir : Untrusted)
  /-- The modules loaded, by where they come from. -/
  | loaded (total toolchain pilean folders : Nat)
  /-- The modules of the folders given that were not imported (`--module`), with some of them. -/
  | notAudited (count : Nat) (shown : Array Untrusted)
  /-- The modules with initializers, none of which runs. -/
  | notRun (count : Nat) (shown : Array Untrusted)
  /-- A root that the auditor takes as given. -/
  | trusted (root pkg dir : Untrusted)
  /-- The kernel's check from the base. -/
  | kernel (standings base : Nat)
  /-- A figure that the audit cannot classify. -/
  | notClassified (message : Untrusted)
  /-- A figure, its standing, its theorems and its trusted libraries. -/
  | figure (decl : Untrusted) (standing : AuditStanding) (theorems trusted : Option (Array Untrusted))
  /-- Why a figure's standing is not established. -/
  | notEstablished (decl : Untrusted) (why : Problem)
  /-- A link that the audit refuses. -/
  | refusedLink (thm message : Untrusted)
  /-- A standing that the audit established. -/
  | established (decl : Untrusted)
  /-- A theorem's statement, raw. -/
  | statement (thm type : Untrusted)
  /-- The axioms of a theorem. -/
  | axioms (thm : Untrusted) (axs : Array Untrusted)
  /-- The trusted libraries of a figure. -/
  | trustedLibraries (libs : Array Untrusted)
  /-- What the audit does not check. -/
  | notChecked
  /-- A difference, for a figure when one is named. -/
  | difference (decl : Option Untrusted) (d : Difference)
  /-- A manifest entry whose figure the build does not register. -/
  | notRegistered (decl path : Untrusted)
  /-- A registered figure that the manifest does not list. -/
  | notListed (decl : Untrusted)
  /-- A figure whose standing the audit gives, established, and found as claimed. -/
  | ok (decl : Untrusted) (standing : AuditStanding)
  /-- The build's checker differs from the audit's. -/
  | checkerNote (build audit : Untrusted)
  /-- A refusal. -/
  | refused (why : Refusal)
  deriving Inhabited

/-- What the first process prints before it starts the confined process. -/
def confinedText : String :=
  "the files of the project are read in a second process under the macOS sandbox \
    (/usr/bin/sandbox-exec). It cannot write files, connect to a network or start processes. It \
    can read only what the lines “reads” above name, its own program, the list of names in the \
    folder /, /dev/urandom, and the metadata of the folders that hold them. A crafted .olean file \
    can still take control of that process. Then it can print any line of the audit's work, a \
    false “ok” included."

/-- What an unconfined run (`--unconfined`) prints first. -/
def unconfinedText : String :=
  "this run reads the .olean files in this process, without a sandbox. A crafted .olean file can \
    take control of the process. Then it can read and write your files, connect to a network, and \
    print any result."

/-- What a run without a refusal and without a line `figure` prints before its summary. -/
def nothingEstablishedText : String :=
  "the audit classified no figure in the modules that it imported, so this run establishes \
    nothing"

/-- What a self-check given with `--self-check` says, after the first line and before the
summary. -/
def selfCheckGivenText : String :=
  "given with --self-check; this run establishes nothing for a reader"

/-- What a self-check says again before the summary. -/
def selfCheckEndText : String :=
  "this run is a self-check: it establishes nothing for a reader"

/-- What a run with the project's own copy of PILean says. -/
def selfCheckOwnText : String :=
  "this run uses the project's own copy of PILean; it establishes nothing for a reader"

/-- What the audit does not check, on the line `not checked`. -/
def notCheckedText : String :=
  "the drawing (of a picture, only that each mark is seen), the page, and the statement that a \
    page shows"

/-- The most module names that the line `not audited` shows. -/
def notAuditedShown : Nat := Untrusted.maxListed

/-- The tag of the line. -/
def AuditLine.tag : AuditLine → AuditTag
  | .header .. => .own .header
  | .lean .. => .own .lean
  | .pilean .. => .own .pilean
  | .leantex .. => .own .leantex
  | .selfCheckOwn | .selfCheckGiven | .selfCheckEnd => .own .selfCheck
  | .notUsed .. => .own .notUsed
  | .reads .. => .own .reads
  | .confined => .own .confined
  | .unconfined => .own .unconfined
  | .nothingEstablished => .own .nothingEstablished
  | .probes .. => .work .probes
  | .folder .. => .work .folder
  | .loaded .. => .work .loaded
  | .notAudited .. => .work .notAudited
  | .notRun .. => .work .notRun
  | .trusted .. => .work .trusted
  | .kernel .. => .work .kernel
  | .notClassified .. => .work .notClassified
  | .figure .. => .work .figure
  | .notEstablished .. => .work .notEstablished
  | .refusedLink .. => .work .refusedLink
  | .established .. => .work .established
  | .statement .. => .work .statement
  | .axioms .. => .work .axioms
  | .trustedLibraries .. => .work .trustedLibraries
  | .notChecked => .work .notChecked
  | .difference .. => .work .difference
  | .notRegistered .. => .work .notRegistered
  | .notListed .. => .work .notListed
  | .ok .. => .work .ok
  | .checkerNote .. => .work .note
  | .refused .. => .work .refused

/-- The words of the line after its tag. -/
def AuditLine.body : AuditLine → String
  | .header id n k =>
    s!"identity {id.quoted}, of {n} source files and the version of Lean; it reads figure \
      records of layout {k}"
  | .lean v d => s!"{v.quoted}, library {d.quoted}"
  | .pilean d => s!"the library built in {d.quoted}"
  | .leantex r i d => s!"{r.quoted}, record {i.quoted}, the library built in {d.quoted}, which \
      PILean trusts as its typesetter"
  | .selfCheckOwn => selfCheckOwnText
  | .selfCheckGiven => selfCheckGivenText
  | .selfCheckEnd => selfCheckEndText
  | .notUsed d => s!"{d.quoted}, which holds modules of PILean's library, or of LeAnTeX, and no \
      other (the project's copy). The audit reads PILean's library and LeAnTeX from its own build"
  | .reads g => g.render
  | .confined => confinedText
  | .unconfined => unconfinedText
  | .nothingEstablished => nothingEstablishedText
  | .probes ps =>
    s!"checked inside the confined process: the sandbox denied \
      {", ".intercalate (ps.map (·.render)).toList}"
  | .folder d => d.quoted
  | .loaded t a b c => s!"{t} modules: {a} of Lean from its library folder, {b} of PILean from its \
      build, {c} from the folders given"
  | .notAudited n ms => s!"{n} modules of the folders given were not imported (--module), so the \
      audit did not look for figures in them: {Untrusted.list ms}\
      {if n > ms.size then s!", and {n - ms.size} more" else ""}"
  | .notRun n ms => s!"the initializers of {n} modules ({Untrusted.list ms}\
      {if n > ms.size then ", and more" else ""})"
  | .trusted r p d => s!"{r.quoted} without a kernel check (package {p.quoted}, from {d.quoted})"
  | .kernel n b => s!"what {n} standings rest on was checked again from the base ({b} modules of \
      Lean, PILean and the trusted roots)"
  | .notClassified m => m.quoted
  | .figure d s ts ls =>
    s!"{d.quoted} {s.word}, theorems {showOptList ts}, trusted libraries {showOptList ls}"
  | .notEstablished d why => s!"{d.quoted}: {why.render}"
  | .refusedLink t m => s!"{t.quoted}: {m.quoted}"
  | .established d => s!"{d.quoted}: the classification and the kernel check of each theorem and \
      its proof"
  | .statement t ty => s!"{t.quoted}, as the audit prints it: {ty.quoted}"
  | .axioms t axs => s!"{t.quoted}: {Untrusted.list axs}"
  | .trustedLibraries ls => Untrusted.list ls
  | .notChecked => notCheckedText
  | .difference d diff => match d with
    | some d => s!"{d.quoted}: {diff.render}"
    | none => diff.render
  | .notRegistered d p => s!"the manifest lists {d.quoted} ({p.quoted}), which the build does not \
      register"
  | .notListed d => s!"{d.quoted} is a figure of the build that the manifest does not list"
  | .ok d s => s!"{d.quoted} {s.word}"
  | .checkerNote b a => s!"the build's PILean checker {b.quoted} is not this audit's {a.quoted}; \
      the audit classified the figure with its own"
  | .refused why => why.render

/-- The line as it is printed, without its line feed. -/
def AuditLine.render (l : AuditLine) : String :=
  l.tag.lead ++ " " ++ l.body

/-! ### Counts and the summary -/

/-- The number of lines of each tag that the summary counts, and whether there is a line
`not audited` and a line `self-check`. -/
structure AuditCounts where
  /-- Lines `figure`. -/
  figures : Nat := 0
  /-- Lines `ok`. -/
  ok : Nat := 0
  /-- Lines `established`. -/
  established : Nat := 0
  /-- Lines `not established`. -/
  notEstablished : Nat := 0
  /-- Lines `difference`. -/
  differences : Nat := 0
  /-- Lines `not registered`. -/
  notRegistered : Nat := 0
  /-- Lines `not listed`. -/
  notListed : Nat := 0
  /-- Lines `refused link`. -/
  refusedLinks : Nat := 0
  /-- Lines `not classified`. -/
  notClassified : Nat := 0
  /-- Lines `refused`. -/
  refusals : Nat := 0
  /-- True if there is a line `not audited`: the run imported only some modules of the folders. -/
  subset : Bool := false
  /-- True if there is a line `self-check`: the run establishes nothing for a reader. -/
  selfCheck : Bool := false
  deriving BEq, Inhabited

/-- The counts with one more line of the tag `t`. -/
def AuditCounts.add (c : AuditCounts) : AuditTag → AuditCounts
  | .work .figure => { c with figures := c.figures + 1 }
  | .work .ok => { c with ok := c.ok + 1 }
  | .work .established => { c with established := c.established + 1 }
  | .work .notEstablished => { c with notEstablished := c.notEstablished + 1 }
  | .work .difference => { c with differences := c.differences + 1 }
  | .work .notRegistered => { c with notRegistered := c.notRegistered + 1 }
  | .work .notListed => { c with notListed := c.notListed + 1 }
  | .work .refusedLink => { c with refusedLinks := c.refusedLinks + 1 }
  | .work .notClassified => { c with notClassified := c.notClassified + 1 }
  | .work .refused => { c with refusals := c.refusals + 1 }
  | .work .notAudited => { c with subset := true }
  | .own .selfCheck => { c with selfCheck := true }
  | _ => c

/-- The exit code that the lines counted give: 2 with a refusal; otherwise 1 when no figure was
audited, a standing is not established, something differs, a manifest's entry or a figure is
missing on the other side, or a figure cannot be classified; otherwise 0. -/
def AuditCounts.exitCode (c : AuditCounts) : UInt32 :=
  if c.refusals > 0 then 2
  else if c.figures == 0 ||
    c.notEstablished + c.differences + c.notRegistered + c.notListed + c.notClassified > 0
  then 1 else 0

/-- `yes` or `no`. -/
def yesNo (b : Bool) : String := if b then "yes" else "no"

/-- The summary line of the counts. -/
def AuditCounts.summary (c : AuditCounts) : String :=
  s!"summary: figures={c.figures} ok={c.ok} established={c.established} \
    not-established={c.notEstablished} differences={c.differences} \
    not-registered={c.notRegistered} not-listed={c.notListed} refused-links={c.refusedLinks} \
    not-classified={c.notClassified} refusals={c.refusals} subset={yesNo c.subset} \
    self-check={yesNo c.selfCheck} exit={c.exitCode}"

/-! ### Reading the output -/

/-- True if `c` may stand outside a quoted field of a line: printable ASCII other than `"` and `\`,
or one of the two quotation marks “ and ” that the fixed words use. -/
def auditTextChar (c : Char) : Bool :=
  (0x20 ≤ c.val && c.val ≤ 0x7E && c != '"' && c != '\\') || c.val == 0x201C || c.val == 0x201D

/-- True if the body of a line follows the grammar: its fields are well formed
(`quotedFieldEnd?`), and every character outside them is one of `auditTextChar`. -/
def auditBodyOk (body : String) : Bool := Id.run do
  let cs := body.toList.toArray
  let mut i := 0
  for _ in [0:cs.size + 1] do
    if i ≥ cs.size then return true
    let some c := cs[i]? | return true
    if c == '"' then
      match quotedFieldEnd? cs i with
      | some j => i := j
      | none => return false
    else if auditTextChar c then i := i + 1
    else return false
  return i ≥ cs.size

/-- The counts and the exit code of a summary line, if `s` has the summary's form exactly. -/
def auditSummary? (s : String) : Option (AuditCounts × Nat) := do
  let parts := (s.splitOn " ").toArray
  guard (parts.size == 14 && parts[0]? == some "summary:")
  let field := fun (k : Nat) (key : String) => do
    (← parts[k]?).dropPrefix? (key ++ "=") |>.map (·.toString)
  let nat := fun (k : Nat) (key : String) => do
    let w ← field k key
    let v ← w.toNat?
    guard (w == toString v)
    pure v
  let flag := fun (k : Nat) (key : String) => do
    match ← field k key with
    | "yes" => some true
    | "no" => some false
    | _ => none
  let c : AuditCounts := {
    figures := ← nat 1 "figures", ok := ← nat 2 "ok", established := ← nat 3 "established"
    notEstablished := ← nat 4 "not-established", differences := ← nat 5 "differences"
    notRegistered := ← nat 6 "not-registered", notListed := ← nat 7 "not-listed"
    refusedLinks := ← nat 8 "refused-links", notClassified := ← nat 9 "not-classified"
    refusals := ← nat 10 "refusals", subset := ← flag 11 "subset"
    selfCheck := ← flag 12 "self-check" }
  return (c, ← nat 13 "exit")

/-- The tag of the line `s` among `tags` if it follows the grammar: it starts with a tag's lead
(`AuditTag.lead`), then has nothing or a space and a body that `auditBodyOk` accepts. A summary
line must also have the summary's form (`auditSummary?`). -/
def lineTagIn? {α : Type} (tags : List α) (tag : α → AuditTag) (s : String) : Option α :=
  tags.find? fun t =>
    s.startsWith (tag t).lead &&
      (let rest := (s.drop (tag t).lead.length).toString
       rest.isEmpty || (rest.startsWith " " && auditBodyOk (rest.drop 1).toString)) &&
      (tag t != .work .summary || (auditSummary? s).isSome)

/-- The tag of the line `s` if it follows the grammar, with any tag. -/
def auditLineTag? (s : String) : Option AuditTag := lineTagIn? AuditTag.all id s

/-- The tag of the line `s` if it follows the grammar with a tag of the work (`WorkTag`): the only
lines of the confined process that the first process prints. -/
def workLineTag? (s : String) : Option WorkTag := lineTagIn? WorkTag.all .work s

end PILean.Trust
