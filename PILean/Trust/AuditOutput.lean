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
tag     := one of the words of `AuditTag.word`
body    := ( text | field )*
text    := characters other than `"`, `\` and the characters of `unsafeChar`
field   := `"` ( printable ASCII other than `"` and `\` | escape )* `"`
escape  := `\"` | `\\` | `\n` | `\r` | `\t` | `\u{` 1 to 6 lowercase hexadecimal digits `}`
```

The last line is the summary (`AuditSummary.render`), in the form

```
summary: figures=F ok=O established=E not-established=N differences=D not-registered=R
  not-listed=L refused-links=K not-classified=C refusals=X exit=Z
```

on one line, each count the number of lines of that tag above it, and `exit` the exit code
(`AuditCounts.exitCode`): 2 if there is a line `refused`, otherwise 1 if there is a line
`not established`, `difference`, `not registered`, `not listed` or `not classified`, otherwise 0.

## Main definitions

* `AuditTag`, `AuditLine`, `AuditLine.render`
* `AuditCounts`, `AuditCounts.exitCode`, `AuditCounts.summary`
* `auditLineTag?`: the tag of a line that follows the grammar, for the first process and the tests
-/

namespace PILean.Trust

/-! ### Tags -/

/-- The tag that starts a line of the audit's output. -/
inductive AuditTag where
  /-- `pilean-audit` -/
  | header
  /-- `lean` -/
  | lean
  /-- `pilean` -/
  | pilean
  /-- `confined` -/
  | confined
  /-- `unconfined` -/
  | unconfined
  /-- `confinement` -/
  | confinement
  /-- `self-check` -/
  | selfCheck
  /-- `not used` -/
  | notUsed
  /-- `folder` -/
  | folder
  /-- `not read` -/
  | notRead
  /-- `loaded` -/
  | loaded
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

/-- The word of the tag, as a line starts with it. -/
def AuditTag.word : AuditTag → String
  | .header => "pilean-audit"
  | .lean => "lean"
  | .pilean => "pilean"
  | .confined => "confined"
  | .unconfined => "unconfined"
  | .confinement => "confinement"
  | .selfCheck => "self-check"
  | .notUsed => "not used"
  | .folder => "folder"
  | .notRead => "not read"
  | .loaded => "loaded"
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

/-- Every tag. -/
def AuditTag.all : List AuditTag :=
  [.header, .lean, .pilean, .confined, .unconfined, .confinement, .selfCheck, .notUsed, .folder,
    .notRead, .loaded, .notRun, .trusted, .kernel, .figure, .notClassified, .notEstablished,
    .refusedLink, .established, .statement, .axioms, .trustedLibraries, .notChecked, .difference,
    .notRegistered, .notListed, .ok, .note, .refused, .summary]

/-- True for the tags of the lines that belong to the figure above them: they are indented by two
spaces. -/
def AuditTag.indented : AuditTag → Bool
  | .established | .statement | .axioms | .trustedLibraries | .notChecked | .refusedLink
  | .note => true
  | _ => false

/-- What a line starts with: its indentation, its tag's word and `:`. -/
def AuditTag.lead (t : AuditTag) : String :=
  (if t.indented then "  " else "") ++ t.word ++ ":"

/-! ### The parts of lines -/

/-- The standing that the audit gives a figure. -/
inductive AuditStanding where
  /-- `linked` -/
  | linked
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

/-- Why the audit does not read an `.olean` file of the folders given. -/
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
  | .recordMissing p => s!"the file {p.quoted} is missing"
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

/-- Why the audit stops without establishing anything. -/
inductive Refusal where
  /-- See `Refusal.render`. -/
  | toolchainNotLean (dir lean : Untrusted) (why : HeaderProblem)
  /-- See `Refusal.render`. -/
  | pileanNotThose (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | pileanMissing (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | noSuchFolder (flag : FolderFlag) (dir : Untrusted)
  /-- See `Refusal.render`. -/
  | broadFolder (flag : FolderFlag) (dir : Untrusted) (why : BroadFolder)
  /-- See `Refusal.render`. -/
  | toolchainRoot (dir mod toolchain : Untrusted)
  /-- See `Refusal.render`. -/
  | pileanRoot (dir mod pilean : Untrusted)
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
  | manifestNotAbsolute (path : Untrusted)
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
  | garbled (line : Untrusted)
  /-- See `Refusal.render`. -/
  | summaryDiffers (child : Untrusted)
  /-- See `Refusal.render`. -/
  | noSummary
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
  | .moduleTwice m a b => s!"the module {m.quoted} is in two of the folders given: {a.quoted} and \
      {b.quoted}"
  | .ownCopy fs h =>
    s!"the folders {Untrusted.list fs} belong to the package or workspace of {h.quoted}. A reader \
      runs pilean-audit from a PILean that they got themselves. The project's own checks pass \
      --self-check"
  | .noModule => "no module to import: the folders given hold no .olean file"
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
  | .manifestNotAbsolute p => s!"the manifest cannot be read: no such file {p.quoted}"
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
  | .garbled l =>
    s!"the confined process printed a line that is not of the audit's grammar: {l.quoted}. \
      Nothing is established"
  | .summaryDiffers c =>
    s!"the confined process's summary {c.quoted} does not count the lines that it printed. \
      Nothing is established"
  | .noSummary => "the confined process ended without a summary. Nothing is established"

/-! ### Lines -/

/-- One line of the audit's output. -/
inductive AuditLine where
  /-- The audit's identity and the number of its source files. -/
  | header (identity : Untrusted) (sources : Nat)
  /-- The Lean of the audit and its library folder. -/
  | lean (version dir : Untrusted)
  /-- The folder of the audit's PILean. -/
  | pilean (dir : Untrusted)
  /-- The run is confined (`confinedText`). -/
  | confined
  /-- The run is not confined (`unconfinedText`). -/
  | unconfined
  /-- The probes that the sandbox denied. -/
  | confinement (denied : Array Probe)
  /-- A self-check: the project's own copy of PILean is used. -/
  | selfCheckOwn
  /-- A self-check asked for with `--self-check`. -/
  | selfCheckGiven
  /-- A folder of a project that holds the project's copy of PILean, left out. -/
  | notUsed (dir : Untrusted)
  /-- A folder that the modules are read from. -/
  | folder (dir : Untrusted)
  /-- A file that is not read. -/
  | notRead (why : HeaderProblem)
  /-- The number of other files that are not read. -/
  | notReadMore (n : Nat)
  /-- The modules loaded, by where they come from. -/
  | loaded (total toolchain pilean folders : Nat)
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
    (/usr/bin/sandbox-exec). It cannot write files, connect to a network or start processes, and \
    it can read only Lean's library folder, this audit's PILean folder, and the folders and files \
    given. A crafted .olean file can still take control of that process. Then it can print any \
    line of the audit's grammar, a false “ok” included."

/-- What an unconfined run (`--unconfined`) prints first. -/
def unconfinedText : String :=
  "this run reads the .olean files in this process, without a sandbox. A crafted .olean file can \
    take control of the process. Then it can read and write your files, connect to a network, and \
    print any result."

/-- What the audit does not check, on the line `not checked`. -/
def notCheckedText : String := "the picture, the page, and the statement that a page shows"

/-- The tag of the line. -/
def AuditLine.tag : AuditLine → AuditTag
  | .header .. => .header
  | .lean .. => .lean
  | .pilean .. => .pilean
  | .confined => .confined
  | .unconfined => .unconfined
  | .confinement .. => .confinement
  | .selfCheckOwn | .selfCheckGiven => .selfCheck
  | .notUsed .. => .notUsed
  | .folder .. => .folder
  | .notRead .. | .notReadMore .. => .notRead
  | .loaded .. => .loaded
  | .notRun .. => .notRun
  | .trusted .. => .trusted
  | .kernel .. => .kernel
  | .notClassified .. => .notClassified
  | .figure .. => .figure
  | .notEstablished .. => .notEstablished
  | .refusedLink .. => .refusedLink
  | .established .. => .established
  | .statement .. => .statement
  | .axioms .. => .axioms
  | .trustedLibraries .. => .trustedLibraries
  | .notChecked => .notChecked
  | .difference .. => .difference
  | .notRegistered .. => .notRegistered
  | .notListed .. => .notListed
  | .ok .. => .ok
  | .checkerNote .. => .note
  | .refused .. => .refused

/-- The words of the line after its tag. -/
def AuditLine.body : AuditLine → String
  | .header id n => s!"identity {id.quoted}, of {n} source files and the version of Lean"
  | .lean v d => s!"{v.quoted}, library {d.quoted}"
  | .pilean d => s!"the library built in {d.quoted}"
  | .confined => confinedText
  | .unconfined => unconfinedText
  | .confinement ps =>
    s!"checked inside the confined process: the sandbox denied \
      {", ".intercalate (ps.map (·.render)).toList}"
  | .selfCheckOwn => "this run uses the project's own copy of PILean; it establishes nothing for a \
      reader"
  | .selfCheckGiven => "given with --self-check; it establishes nothing for a reader"
  | .notUsed d => s!"{d.quoted}, which holds modules of PILean's library (the project's copy of \
      PILean)"
  | .folder d => d.quoted
  | .notRead why => why.render
  | .notReadMore n => s!"{n} more files whose header is not of this Lean"
  | .loaded t a b c => s!"{t} modules: {a} of Lean from its library folder, {b} of PILean from its \
      build, {c} from the folders given"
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

/-- The number of lines of each tag that the summary counts. -/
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
  deriving BEq, Inhabited

/-- The counts with one more line of the tag `t`. -/
def AuditCounts.add (c : AuditCounts) : AuditTag → AuditCounts
  | .figure => { c with figures := c.figures + 1 }
  | .ok => { c with ok := c.ok + 1 }
  | .established => { c with established := c.established + 1 }
  | .notEstablished => { c with notEstablished := c.notEstablished + 1 }
  | .difference => { c with differences := c.differences + 1 }
  | .notRegistered => { c with notRegistered := c.notRegistered + 1 }
  | .notListed => { c with notListed := c.notListed + 1 }
  | .refusedLink => { c with refusedLinks := c.refusedLinks + 1 }
  | .notClassified => { c with notClassified := c.notClassified + 1 }
  | .refused => { c with refusals := c.refusals + 1 }
  | _ => c

/-- The exit code that the lines counted give: 2 with a refusal; otherwise 1 when a standing is not
established, something differs, a manifest's entry or a figure is missing on the other side, or a
figure cannot be classified; otherwise 0. -/
def AuditCounts.exitCode (c : AuditCounts) : UInt32 :=
  if c.refusals > 0 then 2
  else if c.notEstablished + c.differences + c.notRegistered + c.notListed + c.notClassified > 0
  then 1 else 0

/-- The summary line of the counts. -/
def AuditCounts.summary (c : AuditCounts) : String :=
  s!"summary: figures={c.figures} ok={c.ok} established={c.established} \
    not-established={c.notEstablished} differences={c.differences} \
    not-registered={c.notRegistered} not-listed={c.notListed} refused-links={c.refusedLinks} \
    not-classified={c.notClassified} refusals={c.refusals} exit={c.exitCode}"

/-! ### Reading the output -/

/-- True if the body of a line follows the grammar: its fields are well formed
(`quotedFieldEnd?`), and outside them there is no `"`, no `\` and no `unsafeChar`-like control:
no character below U+0020, U+007F to U+009F, U+2028, U+2029 or U+0085. -/
def auditBodyOk (body : String) : Bool := Id.run do
  let cs := body.toList.toArray
  let mut i := 0
  for _ in [0:cs.size + 1] do
    if i ≥ cs.size then return true
    let c := cs[i]!
    if c == '"' then
      match quotedFieldEnd? cs i with
      | some j => i := j
      | none => return false
    else if c == '\\' || c.val < 0x20 || (0x7F ≤ c.val && c.val ≤ 0x9F) || c.val == 0x2028 ||
        c.val == 0x2029 then return false
    else i := i + 1
  return i ≥ cs.size

/-- The counts and the exit code of a summary line, if `s` has the summary's form exactly. -/
def auditSummary? (s : String) : Option (AuditCounts × Nat) := do
  let parts := (s.splitOn " ").toArray
  guard (parts.size == 12 && parts[0]! == "summary:")
  let keys := #["figures", "ok", "established", "not-established", "differences",
    "not-registered", "not-listed", "refused-links", "not-classified", "refusals", "exit"]
  let vals ← (List.range keys.size).mapM fun k => do
    let w := parts[k + 1]!
    let v ← (w.dropPrefix? (keys[k]! ++ "=")).bind (·.toString.toNat?)
    guard (w == s!"{keys[k]!}={v}")
    pure v
  match vals with
  | [f, o, e, ne, d, nr, nl, rl, nc, r, x] =>
    some (AuditCounts.mk f o e ne d nr nl rl nc r, x)
  | _ => none

/-- The tag of the line `s` if it follows the grammar: it starts with a tag's lead
(`AuditTag.lead`), then has nothing or a space and a body that `auditBodyOk` accepts. A summary
line must also have the summary's form (`auditSummary?`). -/
def auditLineTag? (s : String) : Option AuditTag :=
  AuditTag.all.find? fun t =>
    s.startsWith t.lead &&
      (let rest := (s.drop t.lead.length).toString
       rest.isEmpty || (rest.startsWith " " && auditBodyOk (rest.drop 1).toString)) &&
      (t != .summary || (auditSummary? s).isSome)

end PILean.Trust
