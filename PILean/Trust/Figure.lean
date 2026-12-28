/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean.Plot.Figure
import PILean.Plane
import PILean.Explorer
import PILean.Graph.Draw
import PILean.Anim.Animation
import PILean.Diagram.Basic
import PILean.Pdf.Figures
import PILean.Raster.DomainColouring
import PILean.Trust.Provenance
import PILean.Trust.LeantexBuild
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Scene.Web

/-!
# Renderable figures

`ToOutputs α` says how a value of `α` becomes image files: a list of `Output`s. Each output has a
file name suffix, a format, the bytes (computed on demand) and the *specification encoding*. The
specification encoding is the bytes that a fingerprint covers (see `docs/TRUST.md`).

The specification of an output is the SVG document that PILean's deterministic writer makes from the
drawing, before any source information is added:

* for a figure, a graph and an animation: the SVG output
* for the animation's APNG and GIF: the SVG of all frames
* for its poster: the SVG of the poster frame
* for a PNG and a PDF: the SVG with text as shapes. This is the drawing that the PNG is rasterized
  from and the PDF is written from.

It covers the values that a function takes where the figure samples it, not the function's code.

## Main definitions

* `Format`, `Output`, `ToOutputs`
* `Standing`: how the theorems linked to a figure stand, as the check classifies them, or that the
  figure is an illustration
* `linkedLabel`, `linkedFloatingLabel`, `partialLabel`, `conditionalLabel`, `uncheckedLabel`,
  `illustrationLabel`, `refusedIllustrationLabel`, `claimLead`, `auditedLead`, `auditedText`,
  `linkedCheckedText`, `linkedFloatingCheckedText`, `floatingPartsText`, `partialCheckedText`,
  `conditionalCheckedText`, `claimLimitText`, `trustedLibrariesText`, `checkerText`,
  `establishTitle`, `establishSteps`: the words of a standing, each defined once
* `InlineSvg`, `FrameSet`: pictures and families of frames a web page puts inline
*  `MotionStepRow`, `MotionMoveRow`, `MotionData`, `motionLinkedWords`: what a page must have to
  show a motion. Its record, `MotionSummary`, is in `PILean.Trust.Provenance`, and its outputs are
  in `PILean.Trust.Motion`.
* instances for `Plot.Figure`, `Plane.Figure`, `Explorer`, `Graph`, `GraphFigure`,
  `Animation`, `Diagram.Diagram`, `DomainColouring` and `Picture K`
-/

namespace PILean.Trust

/-- The format of an output file. -/
inductive Format where
  /-- A Scalable Vector Graphics document. -/
  | svg
  /-- A PNG image. -/
  | png
  /-- An animated PNG. -/
  | apng
  /-- A GIF animation. -/
  | gif
  /-- A one-page PDF document (`PILean.Pdf`). -/
  | pdf
deriving BEq, Repr, Inhabited

/-- The format's name, as written in a manifest: `svg`, `png`, `apng`, `gif` or `pdf`. -/
def Format.name : Format → String
  | .svg => "svg"
  | .png => "png"
  | .apng => "apng"
  | .gif => "gif"
  | .pdf => "pdf"

/-- The extension of the files of a format (without the dot): an animated PNG is a `png` file. -/
def Format.ext : Format → String
  | .svg => "svg"
  | .png => "png"
  | .apng => "png"
  | .gif => "gif"
  | .pdf => "pdf"

/-- The format with a given name, if there is one. -/
def Format.ofName? : String → Option Format
  | "svg" => some .svg
  | "png" => some .png
  | "apng" => some .apng
  | "gif" => some .gif
  | "pdf" => some .pdf
  | _ => none

/-- How a figure stands with respect to the object it shows. Each theorem is linked by one of the
link commands, and the check classifies it again where the build's table of figures (`figures%`)
is elaborated (`PILean.Trust.linkClass`). The author does not choose the standing.

* `linked`: at least one theorem is an unconditional equation of the figure
  (`PILean.Trust.unconditionalProblem?`). It is proved from the standard axioms, and it has no
  hypothesis in front of its statement. Each variable in front of its statement ranges over a type
  with an element. It states `fig = t`, and `t` is not built from the figure. It also states the
  value of each definition outside the trusted libraries that `t` uses, directly or through other
  definitions. A picture (`PILean.Picture`) has no floating part (`Picture.inexact` is empty, as
  the kernel decides) and no feature that hides a mark or adds one (`Picture.hidden` is empty).
* `linkedFloating`: as `linked`, but the figure is a picture with parts that the renderer places
  in floating point (`Picture.inexact` is not empty, or the kernel does not decide that it is
  empty). The theorem states the whole value, the coordinates of those parts included; no theorem
  states where those parts are drawn.
* `partialStatement`: no theorem is linked, and at least one theorem passes the checks of the
  binders and of its parts. It is proved from the standard axioms and names the figure. It has no
  hypothesis in front of its statement, also after PILean unfolds the definitions at the head of
  the statement. Each variable in front of its statement ranges over a type with an element. One of
  its parts names the figure and has no hypothesis in it (`PILean.Trust.conditionProblem?`). What
  it states about the figure is not checked, and it can be trivially true.
* `conditional`: no theorem has a standing above, and at least one theorem is proved from the
  standard axioms and names the figure. It has a hypothesis in front of its statement or in each
  part that names the figure, or a variable whose type PILean could not show to have an element.
  The hypotheses can be false, and then the theorem says nothing about the figure.
* `illustration`: no theorem has a standing above. The figure is openly marked as one by
  `@[figure illustration]` or not. `refused` says that theorems are linked to it but the check
  accepted none of them where the table of figures was made.

For each class, the picture check passed: the code that draws the figure runs the value that the
kernel checked, and a trusted library draws it (`PILean.Trust.pictureProblem?`). The trusted
libraries are Lean's own, PILean's, and those that a link names (`Output.trusted`).

The order is `linked`, then `linkedFloating`, then `partialStatement`, then `conditional`. A
figure with theorems of the class `linked` is `linkedFloating` when it has floating parts, and
`linked` otherwise. A figure takes the first
standing of this order that one of its theorems has, and it records the theorems of that standing
only. The standing says that such a theorem exists, not all that it states. What a theorem says is
in its statement, and its reader must judge it (`docs/TRUST.md`). -/
inductive Standing where
  /-- The theorems that are unconditional equations of the figure, by full name. Never empty for a
  figure that `figures%` makes. -/
  | linked (theorems : Array String)
  /-- The theorems that are unconditional equations of a picture with floating parts, by full name
  (see the docstring of `Standing`). Never empty for a figure that `figures%` makes. -/
  | linkedFloating (theorems : Array String)
  /-- The theorems that pass the checks of the binders and of the parts, but are not unconditional
  equations of the figure, by full name, when no theorem is `linked`. Each has no hypothesis in
  front of its statement and a part that names the figure without a hypothesis in it. Never empty
  for a figure that `figures%` makes. -/
  | partialStatement (theorems : Array String)
  /-- The theorems with a hypothesis, or a variable over a type not shown to have an element, in
  front of their statements, by full name, when no theorem has a standing above. Never empty for a
  figure that `figures%` makes. -/
  | conditional (theorems : Array String)
  /-- No theorem has a standing above. `marked` says whether its declaration says so with
  `@[figure illustration]`. `refused` says that theorems are linked to it but the check accepted
  none of them. -/
  | illustration (marked : Bool) (refused : Bool := false)
deriving BEq, Repr, Inhabited

/-- The standing's word, as source records and manifests write it: `linked`, `linked-floating`,
`partial`, `conditional` or `illustration`. A reader compares the whole word, never a part of it:
`linked-floating` is not `linked`. -/
def Standing.word : Standing → String
  | .linked _ => "linked"
  | .linkedFloating _ => "linked-floating"
  | .partialStatement _ => "partial"
  | .conditional _ => "conditional"
  | .illustration _ _ => "illustration"

/-- The theorems of a standing, by full name. It is empty for an illustration. -/
def Standing.theorems : Standing → Array String
  | .linked ts => ts
  | .linkedFloating ts => ts
  | .partialStatement ts => ts
  | .conditional ts => ts
  | .illustration _ _ => #[]

/-- True if the standing is an illustration that its declaration does not mark as one: a figure
`pilean-build --require-standing` refuses. -/
def Standing.unmarked : Standing → Bool
  | .illustration false _ => true
  | _ => false

/-! ### The words of a standing

Each label and each text below is defined once. The Verso adapters, the tests and the site checks
(`pilean-info --standing-words`) take them from here.

A page or a window can wrap a label at any space. So the labels that claim no check (`partialLabel`,
`conditionalLabel`, `uncheckedLabel`, `illustrationLabel`, `refusedIllustrationLabel`) are worded so
that the text after any space does not read as a claim of a check: none of them has a negation
whose words can be left on the line before (`claimWords`, `labelTailClaims`). -/

/-- The words at the start of a line that read as a claim that a theorem was checked or is linked,
when a wrapped label leaves the words before them on the line above. -/
def claimWords : List String :=
  ["checked", "linked theorem", "theorem is linked", "accepted", "established", "proved",
    "unconditional", "equation"]

/-- The parts of the label `l` after one of its spaces that begin with words of `claimWords`: what
a wrapped line could begin with and read as a claim. The labels that claim no check have none. -/
def labelTailClaims (l : String) : List String :=
  let ws := l.splitOn " "
  ((List.range ws.length).drop 1).filterMap fun i =>
    let tail := " ".intercalate (ws.drop i)
    if claimWords.any (fun w => tail.toLower.startsWith w) then some tail else none

/-- The label of the standing `linked` on a figure's page. -/
def linkedLabel : String := "Linked theorem, an unconditional equation of the figure"

/-- The label of the standing `linked-floating` on a figure's page. It begins with the words of
`linkedLabel` and says at once what differs. -/
def linkedFloatingLabel : String :=
  "Linked theorem with floating parts: an unconditional equation of the figure, and the renderer \
    places some parts in floating point"

/-- The label of the standing `partial` on a figure's page. -/
def partialLabel : String := "Partial statement about the figure, linked by the author"

/-- The label of the standing `conditional` on a figure's page. -/
def conditionalLabel : String := "Theorem under hypotheses, linked by the author"

/-- The label of a theorem that the author linked and that PILean did not check under the present
rules. A reader gives it to a record of an older format, whose standing word reads as `unchecked`
(`PILean.Trust.readStanding`). A caption gives it to its theorem when no build of the figure is
known. -/
def uncheckedLabel : String :=
  "Theorem linked by the author, unchecked under the present rules"

/-- The label of an illustration on a figure's page. -/
def illustrationLabel : String := "Illustration: it has no theorem"

/-- The label of an illustration to which theorems are linked when the check accepted none of them
where the table of figures was made. -/
def refusedIllustrationLabel : String :=
  "Illustration: PILean refused every theorem that the author linked to it"

/-- The lead that a page and a tool put once in front of a standing's label (`Standing.label`): the
label is what the build that made the files claims. -/
def claimLead : String := "Claimed by the build:"

/-- The title of the section of PILean's manual and of `docs/TRUST.md` that tells a reader how to
establish a label, and of the section of a figure's page that says it in short. -/
def establishTitle : String := "Establish a label yourself"

/-- Scope of the audit's render check. It applies only to the two linked standings and
pictures that the audit can rebuild from the kernel's term. -/
def auditPictureText : String :=
  "For a PILean.Picture with a linked or linked-floating label, the audit checks the floating \
    parts and hiding rules with the kernel. It rebuilds the picture from the kernel term and \
    checks ink placement and visibility in both themes at native and quadruple resolution. \
    These samples are not a proof of readability. The audit does not check other renderings, \
    this page or the statement that \
    this page shows."

/-- What every checked text says last, for each class: the build claims the label, the build's
author can make a false one, and only an audit that the reader runs establishes it; what the audit
checks of a picture (`auditPictureText`). -/
def claimLimitText : String :=
  "The build that made this file claims this label. Someone who controls that build can make a \
    false label. To establish it, get PILean yourself and run its audit on this project. The \
    audit checks the theorem and its proof. " ++ auditPictureText

/-- Where a tool points a reader to the section `establishTitle`. A page links to its own section
of that title instead. -/
def establishPointerText : String := s!"See “{establishTitle}” in PILean's manual."

/-- What a figure's page says in its section `establishTitle`. -/
def establishSteps : Array String := #[
  "Get PILean at a revision that you choose, and build its program pilean-audit.",
  "Get this project at its commit and build it in a sandbox that cannot read your private files. \
    The build runs the author's code as you, so without such a sandbox that code can read your \
    files. Keep the project outside Documents, Desktop, Downloads and your other private folders: \
    the audit refuses to read them. Move or clone the project to another folder.",
  "Run pilean-audit from your PILean on the project's .olean folders. It runs none of the \
    project's code. Start the program that you built directly, from a clean shell, not through \
    Lake, elan or a script or command of the project. Such a wrapper can load code into the audit \
    before it starts, for example with the variable DYLD_INSERT_LIBRARIES, and the audit cannot \
    prevent that. Read its output with line wrapping off, for example in a file through less -S, \
    or with a script that reads it line by line. A wrapped line can look like two lines.",
  "The audit reads the .olean files in a second process. On macOS, the system sandbox prevents \
    that process from writing files, connecting to a network and starting processes. On other \
    systems the audit runs only with --unconfined, without this protection. A crafted .olean file \
    can still take control of that process, and then its lines “ok” can be false. Building the \
    project yourself does not prevent this: the build runs the author's code, and that code can \
    write any .olean file.",
  "Each line “ok” names a label that the audit established, and the last line counts the lines \
    of each kind and gives the exit code (exit=). Read each difference and each library that it \
    takes as given. If the exit code is 2, if the last line says self-check=yes, or if a line \
    “nothing established” is printed, the run establishes nothing.",
  "Find the line “ok” of the figure of this page. The word after the figure's name must be the \
    label on this page, and the theorems that this page names must be the theorems on the \
    audit's line “figure” of the figure. Otherwise, or if no line “ok” names the figure, the audit \
    does not establish the label on this page. The audit writes the figure's name in quotes, with \
    each character other than printable ASCII as an escape; this page shows that form under \
    Provenance. The word illustration means that the audit found no theorem that is linked to the \
    figure.",
  "The Lean kernel checks each proof and the axioms that it uses. PILean's own rules check the \
    rest: that a statement has no hypothesis, that the type of each variable in front of it has \
    an element, that the value is not built from the figure, and that the statement has the form \
    that its label needs. The kernel does not check these rules.",
  s!"{auditPictureText} Compare the statement that the audit prints with this page."]

/-- The libraries that a check trusts without a clause, as the checked texts name them: Lean's own
libraries, PILean's libraries, and LeAnTeX, which sets the text, at the revision of the build's
record (`PILean.Trust.leantexBuild`). -/
def builtinLibrariesWords : String :=
  s!"Lean's own libraries, PILean's libraries and LeAnTeX at revision {leantexBuild.revision}, \
    which sets the text"

/-- Who draws the picture from the figure's value, in the checked texts: PILean's renderer, or also
a trusted library when a link names one (`any`). -/
def rendererWords (any : Bool) : String :=
  if any then "PILean's renderer or a library that the author chose to trust"
  else "PILean's renderer"

/-- What PILean checked of the theorem `t` of a figure whose standing is `linked`, and what it did
not check. `named` is true when the author chose to trust libraries (`trustedLibrariesText`). The
picture is the build's claim. For a `PILean.Picture` the audit rebuilds the picture from the
kernel's term and checks its ink; it does not draw other figures again, and it compares no file and
no page with the statement. -/
def linkedCheckedText (t : String) (named : Bool := false) : String :=
  s!"PILean checked that {t} has a proof from the standard axioms and no hypothesis in front of \
    its statement. Each variable in front of its statement ranges over a type with an element. \
    {t} states this figure as an equation, figure = value. The value is not built from the \
    figure, directly or through other definitions. {t} also states the value of each definition \
    that the value uses, directly or not, except the definitions of trusted libraries. The \
    trusted libraries are {builtinLibrariesWords}\
    {if named then ", and the libraries that the author chose to trust" else ""}. Definitions \
    that Lean makes from a declaration need no statement. The build claims that \
    {rendererWords named} drew the picture from that value. If this figure is not a \
    PILean.Picture, its value can hold numbers that are computed in floating point, such as the \
    samples of a plot, and this label does not tell it. PILean did not check the rest of \
    {t}. {claimLimitText}"

/-- What PILean checked of the theorem `t` of a figure whose standing is `linked-floating`, and what
it did not check: the text of `linked`, with the sentence on the parts in floating point before the
sentences that end every checked text. -/
def linkedFloatingCheckedText (t : String) (named : Bool := false) : String :=
  s!"PILean checked that {t} has a proof from the standard axioms and no hypothesis in front of \
    its statement. Each variable in front of its statement ranges over a type with an element. \
    {t} states this figure as an equation, figure = value. The value is not built from the \
    figure, directly or through other definitions. {t} also states the value of each definition \
    that the value uses, directly or not, except the definitions of trusted libraries. The \
    trusted libraries are {builtinLibrariesWords}\
    {if named then ", and the libraries that the author chose to trust" else ""}. Definitions \
    that Lean makes from a declaration need no statement. The build claims that \
    {rendererWords named} drew the picture from that value. The renderer places some parts of \
    the picture in floating point: {t} states how these parts are constructed; no theorem states \
    their coordinates or where they are drawn. PILean did not check the rest of {t}. \
    {claimLimitText}"

/-- What a figure's page says of the parts of a picture that the renderer places in floating point
(`Output.floating`): each part by its id, with its reasons. It is empty without such parts. -/
def floatingPartsText (parts : Array (String × Array String)) : String :=
  if parts.isEmpty then ""
  else s!"The renderer places these parts in floating point: {"; ".intercalate (parts.toList.map
    fun (p, rs) => s!"{p} ({", ".intercalate rs.toList})")}."

/-- The lead that a figure's page puts in front of its label, in place of `claimLead`, when the
release that published the page ran PILean's audit on the build's compiled files and the audit gave
this label (`auditedText` says it in full). It states its condition: a compiled file that is not
what Lean writes can take control of the audit. -/
def auditedLead : String :=
  "Checked by the publisher's audit, if the build's compiled files are well formed:"

/-- What a page with the lead `auditedLead` says directly under the label, with the same weight:
which audit ran (`identity`, the audit's identity; `revision`, the PILean that the publisher
chose), what it checked, the condition, and what it did not check. -/
def auditedText (identity revision : String) : String :=
  s!"The release ran PILean's audit (identity {identity}, PILean {revision}, which the \
    publisher chose) on the compiled files of this build, and the audit gave this label; Lean's \
    kernel checked the theorem and its proof again. This holds only if every compiled file that \
    the audit read is as Lean writes it: the build runs the author's code, which can write a \
    malformed compiled file that takes control of the audit and makes it print a false label. \
    {auditPictureText} To establish the label independently, run your own audit."

/-- What PILean checked of the theorem `t` of a figure whose standing is `partial`, and what it did
not check. -/
def partialCheckedText (t : String) : String :=
  s!"PILean checked that {t} has a proof from the standard axioms and no hypothesis in front of \
    its statement. Each variable in front of its statement ranges over a type with an element. \
    One part of {t} names this figure and has only forms that PILean reads as free of \
    hypotheses. These forms are equations, order relations, membership and inductive \
    propositions built from them. They can be joined by “and”, “or”, and by “there is” and \
    “for all” over types with an element. “Not” can be in front of equations and relations, and \
    of “or” between them. PILean did not check what {t} states about the figure. The statement \
    can be trivially true. {claimLimitText}"

/-- What PILean checked of the theorem `t` of a figure whose standing is `conditional`, and what
it did not check. -/
def conditionalCheckedText (t : String) : String :=
  s!"PILean checked only that {t} has a proof from the standard axioms and that {t} names this \
    figure. {t} has a hypothesis or a form that PILean does not read, in front of its statement or \
    in each part that names this figure. A variable whose type PILean could not show to have an \
    element counts as a hypothesis. A form that PILean does not read can be free of hypotheses, \
    but PILean then gives this label. The hypotheses can be false, or the type can be empty, and \
    then {t} says nothing about the figure. {claimLimitText}"

/-- How a figure's records and page name a library that a link trusts: its module root, the Lake
package that the build loaded its modules from, and, when the workspace's manifest gives it, the
source that Lake fetched the package from (`URL at REV`). The source is as the build recorded it;
PILean does not check it. -/
def trustedRootText (root package : String) (source : Option String := none) : String :=
  match source with
  | some src => s!"{root} (package {package}, source {src} as the build recorded it, not checked)"
  | none => s!"{root} (package {package})"

/-- What a figure's page says directly under the label when the links of its theorems name
libraries to trust: the author chose them, and the build did not check their code. It is empty
without one. Each library is named as `trustedRootText` writes it. -/
def trustedLibrariesText (roots : Array String) : String :=
  if roots.isEmpty then ""
  else s!"The author chose to trust these libraries: {", ".intercalate roots.toList}."

/-- How a figure's page and `pilean-info` name the checker of the build that gave the standing
(`PILean.Trust.checkerId`). It tells which PILean the build says it used; the build's author can
write any value. -/
def checkerText (id : String) : String :=
  s!"PILean checker of the build: {id}."

/-- The label of the standing, as a figure's page and the figures page show it first. With more
than one theorem, the number of theorems follows the label in parentheses. -/
def Standing.label : Standing → String
  | .linked ts => linkedLabel ++ count ts
  | .linkedFloating ts => linkedFloatingLabel ++ count ts
  | .partialStatement ts => partialLabel ++ count ts
  | .conditional ts => conditionalLabel ++ count ts
  | .illustration _ refused => if refused then refusedIllustrationLabel else illustrationLabel
where
  /-- The number of theorems in parentheses, or nothing for one. -/
  count (ts : Array String) : String := if ts.size ≤ 1 then "" else s!" ({ts.size} theorems)"

/-- What PILean checked of the theorem `t` of the standing `s` (`linkedCheckedText`,
`partialCheckedText`, `conditionalCheckedText`). `named` is true when a link names trusted
libraries. It is empty for an illustration. -/
def Standing.checkedText (s : Standing) (t : String) (named : Bool := false) : String :=
  match s with
  | .linked _ => linkedCheckedText t named
  | .linkedFloating _ => linkedFloatingCheckedText t named
  | .partialStatement _ => partialCheckedText t
  | .conditional _ => conditionalCheckedText t
  | .illustration _ _ => ""

/-- The text `v` inside a JSON string: `"` and `\` escaped, and every character below `U+0020` or of
`unsafeChar` written as `\uXXXX`. -/
def jsonText (v : String) : String :=
  v.foldl (init := "") fun out c =>
    if c == '"' then out ++ "\\\""
    else if c == '\\' then out ++ "\\\\"
    else if unsafeChar c then
      let h := String.ofList (Nat.toDigits 16 c.toNat)
      out ++ "\\u" ++ String.ofList (List.replicate (4 - h.length) '0') ++ h
    else out.push c

/-- The labels and texts as one JSON object, which `pilean-info --standing-words` prints for the
site checks: `linked`, `linkedFloating`, `partial`, `conditional`, `unchecked`, `illustration`
and `refusedIllustration` (the labels), `lead` (`claimLead`), `auditedLead` (`auditedLead`),
`audited` (`auditedText`, with `{I}` for the audit's identity and `{R}` for the revision),
`linkedChecked`, `linkedCheckedNamed`, `linkedFloatingChecked`, `linkedFloatingCheckedNamed`,
`partialChecked` and `conditionalChecked` (the texts with `{T}` for the theorem), `floating`
(`floatingPartsText`, with `{P}` for a part and `{W}` for its reasons), `trusted` (with `{L}` for
the libraries), `claimLimit` (`claimLimitText`), `establish` (`establishTitle`), `establishSteps`
(`establishSteps`, an array) and `checker` (`checkerText`, with `{C}` for the identity). -/
def standingWordsJson : String :=
  let q := fun (v : String) => "\"" ++ jsonText v ++ "\""
  "{" ++ ",".intercalate [s!"\"linked\":{q linkedLabel}",
    s!"\"linkedFloating\":{q linkedFloatingLabel}", s!"\"partial\":{q partialLabel}",
    s!"\"conditional\":{q conditionalLabel}", s!"\"unchecked\":{q uncheckedLabel}",
    s!"\"illustration\":{q illustrationLabel}",
    s!"\"refusedIllustration\":{q refusedIllustrationLabel}",
    s!"\"linkedChecked\":{q (linkedCheckedText "{T}")}",
    s!"\"linkedCheckedNamed\":{q (linkedCheckedText "{T}" true)}",
    s!"\"linkedFloatingChecked\":{q (linkedFloatingCheckedText "{T}")}",
    s!"\"linkedFloatingCheckedNamed\":{q (linkedFloatingCheckedText "{T}" true)}",
    s!"\"floating\":{q (floatingPartsText #[("{P}", #["{W}"])])}",
    s!"\"trusted\":{q (trustedLibrariesText #["{L}"])}",
    s!"\"partialChecked\":{q (partialCheckedText "{T}")}",
    s!"\"conditionalChecked\":{q (conditionalCheckedText "{T}")}",
    s!"\"lead\":{q claimLead}", s!"\"auditedLead\":{q auditedLead}",
    s!"\"audited\":{q (auditedText "{I}" "{R}")}", s!"\"claimLimit\":{q claimLimitText}",
    s!"\"establish\":{q establishTitle}",
    s!"\"establishSteps\":[{",".intercalate (establishSteps.map q).toList}]",
    s!"\"checker\":{q (checkerText "{C}")}"] ++ "}\n"

/-- A picture that a web page can put inline (as an `svg` element) instead of a file. It has its
size in pixels, and the SVG nodes of its body as `Svg.document` writes them. -/
structure InlineSvg where
  /-- The width in pixels. -/
  width : Float
  /-- The height in pixels. -/
  height : Float
  /-- The nodes of the document's body. -/
  nodes : Array Svg.Node
  /-- The light colors (`#rrggbb`) of the picture paired with those of its dark twin, for a page
  that restyles it in its dark theme (`Style.darkColourPairs`). It is empty without a twin. -/
  darkColours : Array (String × String) := #[]
  /-- The fill opacities (as written) of the picture's tints paired with the dark twin's. -/
  darkOpacities : Array (String × String) := #[]
  deriving Inhabited

/-- The fill opacity attribute a tint of opacity `a` gets (`Svg.paint` of an opaque color at
that alpha). -/
def tintOpacityText (a : Float) : String :=
  fmtNum ((max 0 (min 1 a) * 255).round / 255) 3

/-- The restyling of an inline picture in the dark theme of a page, for a picture in the style `st`.
Its light colors are paired with those of its dark twin (`Style.darkColourPairs`). Its tint opacity
is paired with the twin's when they differ. Both are empty without a twin. -/
def InlineSvg.themeOf (st : Style) : Array (String × String) × Array (String × String) :=
  (st.darkColourPairs, match st.darkTwin? with
    | some d =>
      if st.plane.fillOpacity == d.plane.fillOpacity then #[]
      else #[(tintOpacityText st.plane.fillOpacity, tintOpacityText d.plane.fillOpacity)]
    | none => #[])

/-- An inline picture in a style: its nodes, and its dark colors and tint opacities when the
style has a dark twin (`InlineSvg.themeOf`). -/
def InlineSvg.ofStyle (w h : Float) (nodes : Array Svg.Node) (st : Style) : InlineSvg :=
  let (darkColours, darkOpacities) := InlineSvg.themeOf st
  { width := w, height := h, nodes, darkColours, darkOpacities }

/-- The SVG document of an inline picture. -/
def InlineSvg.document (i : InlineSvg) : String := Svg.document i.width i.height i.nodes

/-- The inline frames of an `Explorer` for a web page: the axis, the steps, the frames
(axis-major, as in `Explorer`) and the poster's position. -/
structure FrameSet where
  /-- The name of the parameter axis. It is empty for none. -/
  axisName : String := ""
  /-- The labels of the axis's values. -/
  axisValues : Array String := #[]
  /-- The captions of the steps (or the labels of the values of the parameter `stepName`). -/
  stepCaptions : Array String := #[]
  /-- The name of the parameter whose values the steps are. It is empty for steps with captions. -/
  stepName : String := ""
  /-- The frames. -/
  frames : Array InlineSvg
  /-- The poster's position in `frames`. -/
  poster : Nat := 0
  deriving Inhabited

/-- One move of a step of a motion, as a figure page lists it. It has what the motion declares, and
what the animation draws for it (`drawn`). -/
structure MotionMoveRow where
  /--  The panel of a picture of several panels that the actor belongs to. It is empty for one
  motion. -/
  panel : String := ""
  /-- The actor's id. -/
  actor : String
  /-- The kind of move declared: `turn`, `slide`, `appearance`, `disappearance` or `morph`. -/
  kind : String
  /-- For a turn: its center, in the figure's (world) coordinates. -/
  centre : Option Point := none
  /-- For a turn: the exact fraction of a full turn, counterclockwise. -/
  turns : Option Rat := none
  /-- For a slide: its vector, in the figure's (world) coordinates. -/
  vector : Option Point := none
  /-- What the animation draws for the move. It is `kind` when the move is drawn as declared. It is
  `crossfade` when the declared move does not carry the actor onto the next key, and the two
  drawings crossfade instead. This is possible only under the check levels `warn` and `ignore`. -/
  drawn : String := ""
  /-- For an appearance or a disappearance in part of its step or during a rest. It gives where it
  starts and ends, in seconds from the start of the step or of the rest. -/
  window : Option (Rat × Rat) := none
  deriving Inhabited

/-- A point of the figure's coordinates as a page writes it: `(x, y)`, at most four decimals. -/
def pointWords (p : Point) : String := s!"({fmtNum p.x 4}, {fmtNum p.y 4})"

/-- A fraction of a full turn as degrees, exactly: `90°`, or `360/7°` when not whole. -/
def turnDegreesWords (q : Rat) : String :=
  let d := 360 * q
  if d.den == 1 then s!"{d.num}°" else s!"{d.num}/{d.den}°"

/-- A time in seconds as a page writes it, exactly: `1 s`, `3/10 s`. -/
def secondsWords (t : Rat) : String :=
  if t.den == 1 then s!"{t.num} s" else s!"{t.num}/{t.den} s"

/-- True if the move is drawn as it is declared. -/
def MotionMoveRow.asDeclared (r : MotionMoveRow) : Bool := r.drawn.isEmpty || r.drawn == r.kind

/-- The move in words, for a page: `turn about (0, 0) by 1/4 of a full turn (90°)`,
`slide by (1, 0)`, or the kind alone. When the animation does not draw it as declared, it is
followed by `, drawn as a crossfade (the move does not land on the next key)`. -/
def MotionMoveRow.words (r : MotionMoveRow) : String :=
  let declared := match r.kind, r.centre, r.turns, r.vector with
    | "turn", some c, some q, _ =>
      s!"turn about {pointWords c} by {q} of a full turn ({turnDegreesWords q})"
    | "slide", _, _, some v => s!"slide by {pointWords v}"
    | k, _, _, _ => k
  let declared := match r.window with
    | some (a, b) => s!"{declared} from {secondsWords a} to {secondsWords b}"
    | none => declared
  if r.asDeclared then declared
  else s!"{declared}, drawn as a {r.drawn} (the move does not land on the next key)"

/-- The rest on a key of a motion, as a figure page lists it. It has the key, how long the rest
lasts, and whether the key is a still. It also has the actors that appear or vanish during it, with
their windows. -/
structure MotionRestRow where
  /-- The key. -/
  key : Nat
  /-- How long the rest lasts, in seconds. -/
  duration : Rat
  /-- True if the key is a still. -/
  still : Bool := true
  /-- The fades during the rest, in the order the key declares them. -/
  fades : Array MotionMoveRow := #[]
  deriving Inhabited

/-- One step of a motion, from key `step` to key `step + 1`, as a figure page lists it. -/
structure MotionStepRow where
  /-- The step's number, from `0`: it goes from key `step` to key `step + 1`. -/
  step : Nat
  /-- How long the step takes, in seconds. -/
  duration : Rat
  /-- True if nothing moves in the step (it takes its time). -/
  idle : Bool := false
  /-- The moves of its actors, in the order the motion declares them. -/
  moves : Array MotionMoveRow := #[]
  deriving Inhabited

/-- What a page must have to show a motion inline:

* its record
* the moving picture without what the standalone file adds for itself
* the key stills with their captions
* the table of its steps
* whether items change between keys without a declared move.

`live` is the body of the animated SVG file without some parts. These are its `title`, `desc`, its
`style` element (the reduced-motion rule) and its poster group. So `live` holds the background (and
the panels' titles) and the group of class `pilean-motion-live` that holds every animation. The
file's root holds these, in order:

1. the title and the description (when the motion has them)
2. that `style` element
3. the nodes of `live`
4. the poster group.

Thus a site check can rebuild the file from `live` and compare. `stills` holds the still of every
key that is one, with their captions (`stepCaptions`). A still is the picture of the output
`-key-k`, with `k` the key that `stillKeys` gives for each frame. `stills` also holds the poster's
position among them (`poster`, always among the frames).

A page must say so when `MotionData.unchecked` holds (`MotionData.checkWords`). -/
structure MotionData where
  /-- The record of the motion: keys, cycle, captions, check level, errors left. -/
  summary : MotionSummary
  /-- The moving picture, for a page that puts it inline (with the theme's color pairs). -/
  live : InlineSvg
  /-- The key stills with their captions. -/
  stills : FrameSet
  /-- The steps, in order. -/
  steps : Array MotionStepRow
  /-- True if items change between two keys without a declared move, and crossfade. -/
  crossfades : Bool := false
  /-- The key of each still of `stills`, in order (the `k` of its files `-key-k`). -/
  stillKeys : Array Nat := #[]
  /-- The rest on every key, in order. -/
  rests : Array MotionRestRow := #[]
  deriving Inhabited

/-- True if the motion was not checked strictly: built at the check level `warn` or `ignore`
(`MotionSummary.strict`). A page must say so (`MotionData.checkWords`). -/
def MotionData.unchecked (d : MotionData) : Bool := !d.summary.strict

/-- `a`, `a and b`, `a, b and c`. -/
def listWords : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: rest => a ++ ", " ++ listWords rest

/-- What the browser does between key frames, from the moves that the animation draws:

* turns, slides and fades
* changes of outline
* crossfades of items whose declared move does not land
* crossfades of items that change without a declared move. -/
def MotionData.betweenWords (d : MotionData) : String :=
  let drawn := d.steps.flatMap (·.moves.map fun r => if r.asDeclared then r.kind else r.drawn)
  let parts :=
    (if drawn.contains "turn" then ["turns drawn items about the stated centers"] else []) ++
    (if drawn.contains "slide" then ["slides drawn items along the stated vectors"] else []) ++
    (if drawn.contains "appearance" || drawn.contains "disappearance" then
      ["fades items in or out"] else []) ++
    (if drawn.contains "morph" then ["changes the outlines of drawn items"] else []) ++
    (if drawn.contains "crossfade" then
      ["crossfades items whose declared move does not land on the next key frame"] else []) ++
    (if d.crossfades then ["crossfades items that change without a declared move"] else [])
  if parts.isEmpty then "Nothing moves between the key frames."
  else s!"Between key frames the browser {listWords parts}."

/-- What a page says when the motion is `unchecked`. It is none otherwise. The page says the level
that the motion was built at. It also says how many problems that the strict level (`fail`) treats
as errors were left, or that the strict level finds none. -/
def MotionData.checkWords (d : MotionData) : Option String :=
  let n := d.summary.errorsLeft
  if d.summary.strict then none
  else if n == 0 then
    some s!"It was built at the check level {d.summary.checks}, which does not stop a motion \
      whose moves miss its key frames; the strict level finds no error in it."
  else
    some s!"It was built at the check level {d.summary.checks}: {n} problem\
      {if n == 1 then "" else "s"} that the strict level treats as errors did not stop it, and \
      between some key frames the animation is not what the steps declare."

/-- What a figure page says of a motion besides its standing:

* the number of key frames
* what the stills are (`the key figures as drawn`). A claim that their data is exact belongs to the
  figure's own description.
* what the browser does between them (`betweenWords`)
* `checkWords` when the motion is unchecked. -/
def MotionData.words (d : MotionData) : String :=
  let n := d.summary.keys
  let shown := match d.summary.stills with
    | some ks => if ks.size == 1 then ", 1 of them shown as a still"
      else s!", {ks.size} of them shown as stills"
    | none => ""
  " ".intercalate ([s!"An animation drawn from {n} key frame{if n == 1 then "" else "s"}{shown}; \
    the stills are the key figures as drawn.", d.betweenWords] ++ d.checkWords.toList)

/-- What a figure page says of a theorem linked to a motion: what such a theorem can state. -/
def motionLinkedWords : String :=
  "A theorem about a motion can state its key figures and its declared moves (the actors, the \
    centers and fractions of the turns, the vectors of the slides); the frames the browser draws \
    between the key frames are not part of any statement."

/-- One file a figure is rendered to. -/
structure Output where
  /-- The suffix of the file's stem, for instance `""`, `"-dark"` or `"-poster"`. -/
  name : String
  /-- The file's format. -/
  format : Format
  /-- The file's bytes, without source information. An error message if it cannot be made. -/
  bytes : Unit → Except String ByteArray
  /-- The canonical encoding of what is drawn, which the fingerprint covers. -/
  spec : ByteArray
  /-- The identity of the text engine that the output is drawn with (`TextEngine.id`), which the
  fingerprint covers through `rendererWith`. It is empty for the built-in lettering. -/
  textEngine : String := ""
  /-- For an SVG output: the same picture as nodes, for a page that puts it inline. -/
  inline : Unit → Option InlineSvg := fun _ => none
  /-- For an SVG output that a page can put inline: the restyling of its dark theme. These are the
  `darkColours` and `darkOpacities` of `inline` (`InlineSvg.themeOf` of its style). The manifest
  records them so that a site check can tie the page's theme rules to them. -/
  theme : Unit → Array (String × String) × Array (String × String) := fun _ => (#[], #[])
  /-- For the poster of a family of frames: every frame, for a page that shows them inline. -/
  frames : Unit → Option FrameSet := fun _ => none
  /-- Problems of the figure's layout that a build reports as warnings (on one output of a
  figure, so that they are reported once). -/
  problems : Unit → Array String := fun _ => #[]
  /-- For every output of a motion: what the manifest records about the motion (`MotionSummary`).
  None for other figures. -/
  motion : Unit → Option MotionSummary := fun _ => none
  /-- For the animated SVG of a motion (and of its narrow rendition): what a page must have to show
  the motion inline (`MotionData`). -/
  motionPage : Unit → Option MotionData := fun _ => none
  /-- For the animated SVG of a scene: what a page must have to show it with a player
  (`Scene.web`). -/
  scenePage : Unit → Option Scene.WebData := fun _ => none
  /-- The standing of the figure that the output belongs to. `ToOutputs` instances leave it at an
  unmarked illustration. `figures%` sets it on every output of a figure from the links that the
  link commands recorded, as the check classifies them, and the figure's `@[figure illustration]`
  marking. -/
  standing : Standing := .illustration false
  /-- The libraries that PILean trusted without checking their code for the theorems of the
  standing: those that their links name in a clause `trusting`, each with its Lake package
  (`trustedRootText`, `trustedLibrariesText`). `figures%` sets it with the standing. -/
  trusted : Array String := #[]
  /-- The identity of the checker that gave the standing (`PILean.Trust.checkerId`). `figures%`
  sets it with the standing; it is empty otherwise. -/
  checker : String := ""
  /-- For a picture: its parts that the renderer places in floating point
  (`PILean.Picture.inexact`), each by its id with its reasons, for a page to name them
  (`floatingPartsText`). It is computed by the program that writes the files; the standing
  `linked-floating` is decided by the kernel where the table of figures is made. -/
  floating : Unit → Array (String × Array String) := fun _ => #[]
  /-- For a picture: the places where the ink of a text is not where the picture puts the text, and
  the paths whose rounded corners leave less than half of a side straight
  (`PILean.Picture.Drawing.inkProblems`). The kernel cannot see the boxes that the typesetter
  gives the texts, nor the size of a picture that is fitted to its width, so the build checks them:
  a figure of the standing `linked` or
  `linked-floating` with such a place is not written (`standingRenderProblems`). -/
  inkProblems : Unit → Array String := fun _ => #[]
  /-- For a picture: its marks that are not seen when it is drawn (`PILean.Picture.visibility`:
  each mark left out at native and quadruple resolution, in the light and the
  dark theme). This is compiled code, not a proof: a figure of the standing `linked` or
  `linked-floating` with such a mark is not written (`standingRenderProblems`), and the audit runs
  the check again with its own renderer. -/
  unseen : Unit → Array String := fun _ => #[]

/-- An empty SVG output that cannot be rendered (for indexing arrays of outputs). -/
instance : Inhabited Output :=
  ⟨{ name := "", format := .svg, bytes := fun _ => .error "no output", spec := .empty }⟩

/-- What the drawing of an output shows against its standing `s`, which the kernel could not
check, for the standings `linked` and `linked-floating`:

* each place where the ink of a text is not where the picture puts it, and each path whose rounded
  corners leave less than half of a side straight (`Output.inkProblems`);
* each mark that is not seen when the picture is drawn (`Output.unseen`);
* for `linked`, the parts that the renderer places in floating point (`Output.floating`): the
  kernel computed that there are none, so the compiled code and the kernel differ;
* for `linked-floating`, no such part: the kernel did not decide that there are none (it ran out of
  heartbeats, or the picture is drawn by an instance other than PILean's), and the renderer names
  none, so the page would name no part.

It is empty for the other standings. -/
def standingRenderProblems (s : Standing) (o : Output) : Array String :=
  let ink := o.inkProblems () ++ o.unseen ()
  match s with
  | .linked _ =>
    let fl := o.floating ()
    (if fl.isEmpty then #[] else
      #[s!"the renderer places parts in floating point ({", ".intercalate (fl.toList.map (·.1))}) \
        but the kernel computed that it places none"]) ++ ink
  | .linkedFloating _ =>
    (if (o.floating ()).isEmpty then
      #["the kernel did not decide that the renderer places no part in floating point, and the \
        renderer names none: give the link more heartbeats (set_option maxHeartbeats), or link \
        the theorem with figure_links_weak"] else #[]) ++ ink
  | _ => #[]

/-- The outputs with the standing `s`, the trusted libraries `trusted` and the checker `checker` set
on each, unchecked. The terms that `figures%` and `site_figures%` make apply it to a figure's
outputs with what the check gave. Any other code can call it, or set the fields, with any standing,
and nothing in the outputs tells the two apart (`docs/TRUST.md`, "The audit"). An output whose
drawing does not agree with the standing (`standingRenderProblems`) gives an error for its bytes, so
a build writes no file for it. -/
def withStandingUnchecked (s : Standing) (os : Array Output) (trusted : Array String := #[])
    (checker : String := "") : Array Output :=
  os.map fun o =>
    { o with standing := s, trusted, checker
             bytes := fun u =>
               let ps := standingRenderProblems s o
               if ps.isEmpty then o.bytes u
               else .error s!"the drawing does not agree with the standing {s.word}: \
                 {"; ".intercalate ps.toList}" }

/-- Values that PILean can render to files. -/
class ToOutputs (α : Type) where
  /-- The files a value is rendered to, in a fixed order. -/
  outputs : α → Array Output

/-- The bytes of an output, or the problems as an error when `fail` and there are some. -/
def checkedBytes (fail : Bool) (problems : Unit → Array String)
    (bytes : Unit → Except String ByteArray) : Except String ByteArray :=
  let ps := if fail then problems () else #[]
  if ps.isEmpty then bytes () else .error ("problems: " ++ "; ".intercalate ps.toList)

/-- The bytes of an output, or an error when the text engine `e` cannot set a text of the shapes
`shapes` (`Canvas.textProblems`): a figure with such a text cannot be written, at every checks
level. An estimator (the lettering) never fails, and its shapes are not made for the check. -/
def textChecked (e : TextEngine) (shapes : Unit → Array Canvas.Shape)
    (bytes : Unit → Except String ByteArray) : Except String ByteArray :=
  if e.set?.isNone then bytes ()
  else
    let ps := Canvas.textProblems e (shapes ())
    if ps.isEmpty then bytes () else .error ("text: " ++ "; ".intercalate ps.toList)

/-- The warnings of the text engine `e` for the texts of the shapes `shapes`
(`Canvas.textWarnings`); none for an estimator. -/
def textWarningsOf (e : TextEngine) (shapes : Unit → Array Canvas.Shape) : Array String :=
  if e.set?.isNone then #[] else Canvas.textWarnings e (shapes ())

/-- Why a figure has no PNG file. -/
def noPixels : String :=
  s!"the PNG would have no pixels, or more than {Canvas.maxImagePixels}"

/-- Figures: the SVG, the PNG when the figure has pixels, and the PDF. The SVG has the problems of
its checks (`PILean.Plot.Check`), which the figure's `checks` level reports as warnings. Under the
level `ignore`, these are only its clamped axes (`Plot.Figure.checkMessages`). A figure whose
`checks` level is `fail` and that has such problems cannot be rendered. -/
instance : ToOutputs Plot.Figure where
  outputs fig :=
    let ok := fun (b : Unit → Except String ByteArray) => textChecked fig.style.text
      (fun _ => #[fig.draw]) fun _ => checkedBytes (fig.checks == .fail) (fun _ => fig.checkMessages) b
    #[{ name := "", format := .svg, bytes := fun _ => ok fun _ => .ok fig.toSvg.toUTF8,
        spec := fig.toSvg.toUTF8, textEngine := fig.style.text.id,
        inline := fun _ => some (InlineSvg.ofStyle fig.width fig.height
          (fig.draw.render (.forSvg fig.style.text fig.style.fontFamily)) fig.style),
        theme := fun _ => InlineSvg.themeOf fig.style,
        problems := fun _ => (if fig.checks == .fail then #[] else fig.checkMessages) ++
          textWarningsOf fig.style.text fun _ => #[fig.draw] },
      { name := "", format := .png,
        bytes := fun _ => ok fun _ => match fig.toPng with
          | some b => .ok b
          | none => .error noPixels,
        spec := (fig.toSvg (outlines := true)).toUTF8, textEngine := fig.style.text.id },
      { name := "", format := .pdf, bytes := fun _ => ok fun _ => .ok fig.toPdf,
        spec := (fig.toSvg (outlines := true)).toUTF8, textEngine := fig.style.text.id }]

/-- The bytes of a plane figure's output, or the figure's layout problems as an error when its
`checks` level is `fail` and it has some, or a text that its text engine cannot set
(`textChecked`). -/
def planeBytes (fig : Plane.Figure) (bytes : Unit → Except String ByteArray) :
    Except String ByteArray :=
  textChecked fig.style.text (fun _ => #[fig.autoPlaced.draw]) fun _ =>
    checkedBytes (fig.checks == .fail) (fun _ => fig.checkMessages) bytes

/-- The plane figure as a picture that a page puts inline. It has its SVG nodes (its `auto` labels
placed) at its page size, with the theme of its style. -/
def _root_.PILean.Plane.Figure.inline (fig : Plane.Figure) : InlineSvg :=
  let g := fig.autoPlaced
  InlineSvg.ofStyle g.frame.width.round g.frame.height.round fig.svgNodes fig.style

/-- The SVG and PNG outputs of one plane figure, named with `suffix`, and its PDF when `pdf`. The
SVG carries the figure's layout warnings when `warn`. -/
def planeOutputs (fig : Plane.Figure) (suffix : String) (warn : Bool) (pdf : Bool := true) :
    Array Output :=
  #[{ name := suffix, format := .svg,
      bytes := fun _ => planeBytes fig fun _ => .ok fig.toSvg.toUTF8,
      spec := fig.toSvg.toUTF8, textEngine := fig.style.text.id,
      inline := fun _ => some fig.inline,
      theme := fun _ => InlineSvg.themeOf fig.style,
      problems := fun _ => (if warn && fig.checks == .warn then fig.checkMessages else #[]) ++
        (if warn then textWarningsOf fig.style.text fun _ => #[fig.autoPlaced.draw] else #[]) },
    { name := suffix, format := .png,
      bytes := fun _ => planeBytes fig fun _ => match fig.toPng with
        | some b => .ok b
        | none => .error noPixels,
      spec := (fig.toSvg (outlines := true)).toUTF8, textEngine := fig.style.text.id }] ++
    if pdf then
      #[{ name := suffix, format := .pdf, bytes := fun _ => planeBytes fig fun _ => .ok fig.toPdf,
          spec := (fig.toSvg (outlines := true)).toUTF8, textEngine := fig.style.text.id }]
    else #[]

/-- Plane figures: the SVG, the PNG and the PDF. The SVG has the layout problems that the figure's
`checks` level reports as warnings. When the figure has a narrow width, there are also the SVG and
PNG at that width (suffix `-narrow`). This is a rendition for small screens, which a paper does not
need. A figure whose `checks` level is `fail` and that has layout problems cannot be rendered. -/
instance : ToOutputs Plane.Figure where
  outputs fig :=
    planeOutputs fig "" true ++ match fig.narrow with
      | some n => planeOutputs n "-narrow" true (pdf := false)
      | none => #[]

/-- An explorer frame for a page. -/
def _root_.PILean.ExplorerFrame.inline (f : ExplorerFrame) : InlineSvg :=
  InlineSvg.ofStyle f.width f.height f.svgNodes f.style

/-- Families of frames. The outputs are these:

* the poster's SVG, PNG and PDF. The SVG carries every frame for a page that shows them inline, and
  the frames' problems as warnings (`Explorer.problems`).
* each frame `k` as an SVG of its own named `-frame-k`, with `k` from 0, in the order of
  `Explorer.frames`.

Thus every picture that a page shows inline is a file with its fingerprint and its manifest entry.
These explorers cannot be rendered:

* an explorer that is not well formed (`Explorer.valid`: a frame for every point, at most
  `Explorer.maxFrames`)
* one whose frames' SVG together is over `Explorer.maxBytes` bytes. This is checked on the poster's
  SVG, which carries them all.
* one with a frame whose checks level is `fail` and that has problems (`Explorer.problemsFail`). -/
instance : ToOutputs Explorer where
  outputs x :=
    let p := x.posterFrame
    let ok := fun (b : Unit → Except String ByteArray) =>
      if !x.valid then .error s!"the explorer has {x.frames.size} frames for \
        {x.values} values and {x.steps} steps (at most {Explorer.maxFrames}), or its poster \
        {x.poster} is not among them"
      else textChecked p.style.text (fun _ => x.frames.map (·.drawing)) fun _ =>
        checkedBytes x.problemsFail (fun _ => x.problems) b
    let okAll := fun (b : Unit → Except String ByteArray) => ok fun _ =>
      let n := x.svgBytes
      if n > Explorer.maxBytes then
        .error s!"the frames' SVG takes {n} bytes, more than {Explorer.maxBytes}"
      else b ()
    let frameOutputs := x.frames.zipIdx.map fun (f, k) =>
      ({ name := s!"-frame-{k}", format := .svg, bytes := fun _ => ok fun _ => .ok f.toSvg.toUTF8,
         spec := f.toSvg.toUTF8, textEngine := f.style.text.id,
         inline := fun _ => some f.inline, theme := fun _ => InlineSvg.themeOf f.style } :
        Output)
    #[{ name := "", format := .svg, bytes := fun _ => okAll fun _ => .ok p.toSvg.toUTF8,
        spec := p.toSvg.toUTF8, textEngine := p.style.text.id,
        inline := fun _ => some p.inline, theme := fun _ => InlineSvg.themeOf p.style,
        frames := fun _ => some
          { axisName := x.axisName, axisValues := x.axisValues,
            stepCaptions := x.stepCaptions, stepName := x.stepName,
            frames := x.frames.map (·.inline), poster := x.poster },
        problems := fun _ => (if x.problemsFail then #[] else x.problems) ++
          textWarningsOf p.style.text fun _ => x.frames.map (·.drawing) },
      { name := "", format := .png,
        bytes := fun _ => ok fun _ => match p.toPng with
          | some b => .ok b
          | none => .error noPixels,
        spec := (p.toSvg (outlines := true)).toUTF8, textEngine := p.style.text.id },
      { name := "", format := .pdf, bytes := fun _ => ok fun _ => .ok p.toPdf,
        spec := (p.toSvg (outlines := true)).toUTF8, textEngine := p.style.text.id }] ++
      frameOutputs

/-- Diagrams: the outputs of their plane figure (`Diagram.toPlane`). These are the SVG, PNG and PDF,
and at a narrow width the SVG and PNG with the suffix `-narrow`. -/
instance : ToOutputs Diagram.Diagram where
  outputs d := ToOutputs.outputs d.toPlane

/-- Domain colorings (`PILean.DomainColouring`, a raster picture computed in floating point, an
illustration). The outputs are the PNG and a PDF that embeds it (`Pdf.ofImage`), and no SVG. The
specification is the picture's size and its samples, so the fingerprint covers every pixel. -/
instance : ToOutputs DomainColouring where
  outputs d :=
    let im := d.toImage
    let spec := match im with
      | some i => s!"domain colouring {i.width} {i.height}\n".toUTF8 ++ i.data
      | none => .empty
    let none' : Except String ByteArray := .error "the picture has no pixels, or too many"
    #[{ name := "", format := .png, spec,
        bytes := fun _ => match im with
          | some i => (i.writePng).mapError toString
          | none => none' },
      { name := "", format := .pdf, spec,
        bytes := fun _ => match im.bind Pdf.ofImage with
          | some b => .ok b
          | none => none' }]

/-- The words of the reasons of a floating part (`PILean.Picture.Reason`), as a page names them. -/
def reasonWords (rs : List Picture.Reason) : Array String :=
  rs.toArray.map fun r => (reprStr r).replace "PILean.Picture.Reason." ""

/-- Pictures (`PILean.Picture`, over a field with an instance of `Scalar` and of `Approx` of
PILean's library): the SVG, the PNG and the PDF, drawn with the default options (the light theme,
the text set by LeAnTeX). The drawing (`Picture.drawing`) is made once for the three. A picture
whose drawing has an error (a problem of the picture, a style that is not defined, a place that is
not a finite number, a text that LeAnTeX cannot set) gives no file: each output returns the errors
(`Drawing.check`), and `pilean-build` exits with status 1 having written nothing. The warnings of
the drawing (`Drawing.warnings`, the warnings of the text engine) are the problems of the SVG, which
a build prints and records. The parts that the renderer places in floating point
(`Picture.inexact`) are on every output (`Output.floating`), for the page. The specification is the
SVG document, which has its text as outlines. -/
instance instToOutputsPicture {K : Type} [Picture.Scalar K] [Picture.Approx K] :
    ToOutputs (Picture K) where
  outputs pic :=
    let d := pic.drawing
    let svg := d.toSvg
    let spec := match svg with
      | .ok t => t.toUTF8
      | .error e => e.toUTF8
    let floating := fun (_ : Unit) =>
      (pic.inexact.map fun (p, rs) => (p, reasonWords rs)).toArray
    let warnings := fun (_ : Unit) => d.warnings.toArray
    let inkProblems := fun (_ : Unit) => d.inkProblems.toArray
    let seen := Thunk.mk fun _ => pic.visibility.toArray
    let unseen := fun (_ : Unit) => seen.get
    let id := TextEngine.tex.id
    #[{ name := "", format := .svg, bytes := fun _ => svg.map String.toUTF8, spec,
        textEngine := id, problems := warnings, floating, inkProblems, unseen,
        inline := fun _ => if d.errors.isEmpty then
          some { width := d.width, height := d.height,
                 nodes := d.shape.render (.shapes TextEngine.lettering) }
          else none },
      { name := "", format := .png, bytes := fun _ => d.toPng, spec, textEngine := id,
        floating, inkProblems, unseen },
      { name := "", format := .pdf, bytes := fun _ => d.toPdf, spec, textEngine := id,
        floating, inkProblems, unseen }]

/-- A graph with how it is laid out and drawn. -/
structure GraphFigure where
  /-- The graph. -/
  graph : Graph
  /-- The options of the layered layout. -/
  options : Graph.LayeredOptions := {}
  /-- The style. -/
  style : Style := {}
  /-- The scale of the PNG relative to the SVG. -/
  scale : Float := Graph.pngScale
  /-- The most bytes of its SVG file (`Graph.maxSvgBytes` by default). -/
  maxSvgBytes : Nat := Graph.maxSvgBytes
  /-- The most pixels of its PNG image (`Graph.maxPixels` by default). -/
  maxPixels : Nat := Graph.maxPixels

/-- A graph with the layout and style of the default `GraphFigure`: the SVG, the PNG and the
PDF. A graph whose labels are more than its typesetter sets (`Graph.textBudgetProblem?`), an SVG
of more than `maxSvgBytes` bytes and a PNG of more than `maxPixels` pixels are errors.
-/
instance : ToOutputs GraphFigure where
  outputs f :=
    let g := f.graph
    match g.textBudgetProblem? f.options f.style with
    | some m =>
      -- a graph whose labels are more than the typesetter sets: an error before any is set
      #[Format.svg, .png, .pdf].map fun format =>
        { name := "", format, bytes := fun _ => .error m, spec := m.toUTF8,
          textEngine := f.style.text.id }
    | none =>
    -- the texts set once for all outputs, at the size of the SVG and at that of the PNG
    let st := g.prepared f.style #[1, f.scale]
    let drawn := fun (_ : Unit) =>
      let sh := g.draw f.options st
      #[sh, Canvas.Shape.group #[sh] (Affine.scale f.scale f.scale)]
    let ok := textChecked st.text drawn
    let svgCapped := fun (_ : Unit) =>
      let b := (g.toSvg f.options st).toUTF8
      if b.size > f.maxSvgBytes then
        (.error s!"the SVG of the graph has {b.size} bytes, more than {f.maxSvgBytes}" :
          Except String ByteArray)
      else .ok b
    let png := fun (_ : Unit) =>
      let l := g.layout f.options st
      let px := (l.width * f.scale).ceil * (l.height * f.scale).ceil
      if !px.isFinite || px > f.maxPixels.toFloat then
        (.error s!"the PNG of the graph would have {px} pixels, more than {f.maxPixels}: give a \
            smaller `scale`, which is {f.scale}, or a larger `maxPixels`" :
          Except String ByteArray)
      else match g.toPng f.options st f.scale f.maxPixels with
        | .ok b => .ok b
        | .error e => .error (toString e)
    #[{ name := "", format := .svg, bytes := fun _ => ok svgCapped,
        spec := (g.toSvg f.options st).toUTF8, textEngine := f.style.text.id,
        problems := fun _ => textWarningsOf st.text drawn },
      { name := "", format := .png, bytes := fun _ => ok png,
        spec := (g.toSvg f.options st (outlines := true)).toUTF8,
        textEngine := f.style.text.id },
      { name := "", format := .pdf, bytes := fun _ => ok fun _ => .ok (g.toPdf f.options st),
        spec := (g.toSvg f.options st (outlines := true)).toUTF8,
        textEngine := f.style.text.id }]

/-- A graph is rendered with the default layered layout and light style, and the scale of
the PNG files (`Graph.pngScale`). -/
instance : ToOutputs Graph where
  outputs g := ToOutputs.outputs ({ graph := g } : GraphFigure)

/-- Animations: the animated SVG (with the animation's problems as warnings), the APNG, the GIF and
the poster frame. The poster frame is a PNG and a PDF with the suffix `-poster`. An animation whose
problems stop it (`Animation.problemsFail`) cannot be rendered. -/
instance : ToOutputs Animation where
  outputs a :=
    let svg := a.toSvg.toUTF8
    let frames := fun (_ : Unit) =>
      (Array.range a.frameCount).map (fun i => a.frame (a.time i)) ++
        #[a.frame (a.posterTime.getD 0)]
    let ok := fun (b : Unit → Except String ByteArray) => textChecked a.text frames fun _ =>
      checkedBytes a.problemsFail a.problems b
    let toErr := fun {ε : Type} [ToString ε] (r : Except ε ByteArray) =>
      r.mapError toString
    let t := a.text.id
    #[{ name := "", format := .svg, bytes := fun _ => ok fun _ => .ok svg, spec := svg,
        textEngine := t,
        problems := fun _ => (if a.problemsFail then #[] else a.problems ()) ++
          textWarningsOf a.text frames },
      { name := "", format := .apng, bytes := fun _ => ok fun _ => toErr a.toApng, spec := svg,
        textEngine := t },
      { name := "", format := .gif, bytes := fun _ => ok fun _ => toErr a.toGif, spec := svg,
        textEngine := t },
      { name := "-poster", format := .png, bytes := fun _ => ok fun _ => toErr a.posterPng,
        spec := a.posterSvg.toUTF8, textEngine := t },
      { name := "-poster", format := .pdf, bytes := fun _ => ok fun _ => .ok a.posterPdf,
        spec := a.posterSvg.toUTF8, textEngine := t }]

end PILean.Trust
