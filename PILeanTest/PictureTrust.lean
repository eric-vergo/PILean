/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Picture
import PILean.Picture.Hiding
import PILean.Trust.Attr
import PILean.Trust.Audit
import PILean.Trust.Build
import PILeanTest.HidingChecks

/-!
# Pictures as figures, the standing `linked-floating`, and what a picture can hide

* **Outputs.** A picture renders to an SVG, a PNG and a PDF from one drawing; a picture whose
  drawing has an error gives an error for every output, and a build of it writes nothing; the
  warnings of the drawing are the problems of the SVG; the floating parts are on every output.
* **The fifth standing.** An exact picture with a linked theorem is `linked`; a picture with a part
  that the renderer places in floating point is `linked-floating`; the kernel decides it.
* **What a picture can hide.** A theorem of a picture that uses a route of
  `PILean.Picture.Hiding` is not of the class `linked` (`figure_links_weak` gives `partial`;
  `figure_links` refuses it); the routes themselves are checked in `PILeanTest.HidingChecks`.
* **Builds.** Two outputs whose paths differ only in the case of letters are refused; the warnings
  of a figure are in its manifest entry.
* **What the kernel does not see.** A label whose text puts its ink far from its place (spaces
  that no command makes) has no route, and its drawing has an ink problem; so has a text whose ink
  leaves the view. An output of the standing `linked` or `linked-floating` with an ink problem
  gives an error and a build of it writes nothing; an illustration with it is written. An output
  of the standing `linked` whose renderer places parts in floating point, and one of the standing
  `linked-floating` whose renderer names none, give an error.
* **Words.** `linked-floating` is read whole: never as `linked`, by the records, the manifests,
  `pilean-verify` and the audit.
* **The typesetter.** A figure whose own code calls the opaque typesetter (`set` or `pieces`) is
  refused; a link may not name LeAnTeX's roots in `trusting`, which PILean trusts without a clause.
  The exemption of the typesetter's two constants from the check of their code needs each of its
  conditions (`opaqueExempt`): the module of the constant and of its implementation, the
  implementation itself, and PILean's library.
* **Trusted decisions.** The decisions about a picture find their instance of `Scalar` and build
  their term only from trusted modules (`pictureScalar?`, `pictureListIsEmpty`).
* **Synonyms.** A figure whose type is an abbreviation of a picture is a picture for the checks: a
  floating one is `linked-floating`.
* **Older manifests.** A manifest of the format before the present one reads `partial` as
  `unchecked`, as the records do.

## Main definitions

* `checks`, `ioChecks`.
-/

namespace PILeanTest.PictureTrust

open Lean Meta PILean PILean.Picture PILean.Trust

/-! ### Fixtures: one picture without a route, one floating, one for each route -/

/-- A segment and a node: exact, nothing hidden. -/
def cleanValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0), dot at(4, 0)]

/-- A curve with a label at a third of its length, which the field does not hold: floating. -/
def floatingValue : Picture Rat where
  elems := [draw (Path.start at(0, 0) |>.cubicTo at(1, 2) at(3, 2) at(4, 0)) |>.label "$c$" .auto
    (1 / 3)]

/-- A segment with a label whose text puts its ink far from its place: spaces of no command. -/
def inkFarValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0) |>.label (String.ofList (List.replicate 40 '~') ++ "x")]

/-- A segment with a label at its end whose text reaches outside the view. -/
def inkOutValue : Picture Rat where
  elems := [segment at(0, 0) at(4, 0) |>.label ("x" ++ String.ofList (List.replicate 40 '~') ++ "x")
    .right 1]
  view := some ((-1, -1), (5, 1))

/-- An abbreviation of a picture. -/
abbrev SynPicture := Picture Rat

/-- A segment that is seen and a segment too short to see, in a view. -/
def unseenValue : Picture Rat where
  elems := [segment at(0, 1) at(4, 1), segment at(2, 0) at(2 + 1 / 10000, 0)]
  view := some ((-1, -1), (5, 2))

/-! ### Registered figures and their links -/

/-- The clean picture as a figure. -/
@[figure] def clean : Picture Rat := cleanValue

/-- The clean figure, written out. -/
theorem clean_spec : clean = cleanValue ∧ figure_pins% clean := ⟨rfl, by figure_pins⟩

figure_links clean clean_spec

/-- The floating picture as a figure. -/
@[figure] def floating : Picture Rat := floatingValue

/-- The floating figure, written out. -/
theorem floating_spec : floating = floatingValue ∧ figure_pins% floating :=
  ⟨rfl, by figure_pins⟩

figure_links floating floating_spec

/-- Two thirds of a circle: the end of the line is a point that the field does not hold. -/
def partValue : Picture Rat where
  elems := [circle at(0, 0) at(1, 0) |>.trim 0 (2 / 3)]

/-- The part of a circle as a figure. -/
@[figure] def part : Picture Rat := partValue

/-- The part of a circle, written out. -/
theorem part_spec : part = partValue ∧ figure_pins% part := ⟨rfl, by figure_pins⟩

figure_links part part_spec

/-- Two thirds of a segment, as a figure: the field holds the end of the line. -/
@[figure] def heldPart : Picture Rat where
  elems := [segment at(0, 0) at(3, 0) |>.trim 0 (2 / 3)]

/-- The part of a segment, written out. -/
theorem heldPart_spec : heldPart = { elems := [segment at(0, 0) at(3, 0) |>.trim 0 (2 / 3)] } ∧
    figure_pins% heldPart :=
  ⟨rfl, by figure_pins⟩

figure_links heldPart heldPart_spec

/-- The floating picture as a figure whose type is an abbreviation of a picture. -/
@[figure] def synonym : SynPicture := floatingValue

/-- The figure of the abbreviation, written out. -/
theorem synonym_spec : synonym = floatingValue ∧ figure_pins% synonym := ⟨rfl, by figure_pins⟩

figure_links synonym synonym_spec

/-- A figure that covers its segment with a filled rectangle drawn after it (route 7). -/
@[figure] def covered : Picture Rat := HidingChecks.covered

/-- The covered figure, written out. -/
theorem covered_spec : covered = HidingChecks.covered ∧ figure_pins% covered :=
  ⟨rfl, by figure_pins⟩

/--
error: the picture PILeanTest.PictureTrust.covered has a feature that can hide a mark or show a thing that no mark has: the kernel does not compute that (PILeanTest.PictureTrust.covered.hidden).isEmpty is true (`#eval PILeanTest.PictureTrust.covered.hidden` lists the places and the routes; docs/TRUST.md, "What a picture can hide"). figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links covered covered_spec

figure_links_weak covered covered_spec

/-- A figure in a clip (route 1). -/
@[figure] def clipped : Picture Rat :=
  { elems := [HidingChecks.seg.clip (.rect at(0, -1) at(2, 1))] }

/-- The clipped figure, written out. -/
theorem clipped_spec :
    clipped = { elems := [HidingChecks.seg.clip (.rect at(0, -1) at(2, 1))] } ∧
      figure_pins% clipped :=
  ⟨rfl, by figure_pins⟩

figure_links_weak clipped clipped_spec

/-- A figure with an opacity of zero (route 3). -/
@[figure] def invisible : Picture Rat := HidingChecks.styled { opacity := some 0 }

/-- The invisible figure, written out. -/
theorem invisible_spec :
    invisible = HidingChecks.styled { opacity := some 0 } ∧ figure_pins% invisible :=
  ⟨rfl, by figure_pins⟩

figure_links_weak invisible invisible_spec

/-- A picture with an unknown name: its drawing has an error. -/
@[figure illustration] def broken : Picture Rat :=
  { elems := [segment (.anchor "nosuch") at(1, 0)] }

/-- The figures of this module, as `figures%` gives them. -/
def entries : Array FigureEntry :=
  (figures% : Array FigureEntry).filter (·.module == "PILeanTest.PictureTrust")

/-- The standing of a declaration of this module, as its word and its theorems. -/
def standingOf (d : String) : Option (String × Array String) :=
  (entries.find? (·.decl == s!"PILeanTest.PictureTrust.{d}")).map fun e =>
    (e.standing.word, e.standing.theorems)

/-- The name of a theorem of this module. -/
def thm (t : String) : String := s!"PILeanTest.PictureTrust.{t}"

/-! ### The opaque typesetter, and LeAnTeX's roots -/

/-- A width that the figure's own code asks of the typesetter. -/
def measuredWidth : Rat :=
  match Text.TeX.set LeAnTeX.Fonts.builtinFigure .roman "x" { size := 10 } with
  | .ok t => t.width
  | .error _ => 0

/-- The refusal of a figure whose own code calls the typesetter, as `@[figure]` gives it. -/
def typesetterRefusal : MetaM String := do
  try
    let decl := Declaration.defnDecl
      { name := `PILeanTest.PictureTrust.usesTypesetter, levelParams := [],
        type := mkConst ``Rat, value := mkConst ``measuredWidth, hints := .opaque,
        safety := .safe }
    addDecl decl
    match ← figureCodeProblem? `PILeanTest.PictureTrust.usesTypesetter with
    | some m => return s!"refused: {← m.toString}"
    | none => return "accepted"
  catch e => return s!"error: {← e.toMessageData.toString}"

/--
info: "refused: PILeanTest.PictureTrust.measuredWidth uses PILean.Text.TeX.set, through which PILean's library sets texts with LeAnTeX: its result is what LeAnTeX's compiled code gives, not a value that the kernel checked. Only PILean's library may use it"
-/
#guard_msgs in #eval typesetterRefusal

/-- A number that the figure's own code asks of the typesetter's pieces. -/
def measuredPieces : Nat :=
  match Text.TeX.pieces LeAnTeX.Fonts.builtinFigure .roman "x" { size := 10 } with
  | .ok ps => ps.size
  | .error _ => 0

/-- The refusal of a figure whose own code calls the typesetter's pieces. -/
def piecesRefusal : MetaM String := do
  match ← typesetterUseProblem? ``measuredPieces with
  | some m => return s!"refused: {← m.toString}"
  | none => return "accepted"

/--
info: "refused: PILeanTest.PictureTrust.measuredPieces uses PILean.Text.TeX.pieces, through which PILean's library sets texts with LeAnTeX: its result is what LeAnTeX's compiled code gives, not a value that the kernel checked. Only PILean's library may use it"
-/
#guard_msgs in #eval piecesRefusal

/-- True if the typesetter's two constants are exempt from the check of their code in this
environment, and the exemption needs each of its conditions (`opaqueExempt`). -/
def exemptionHolds : MetaM Bool := do
  let set := ``PILean.Text.TeX.set
  let impl := ``PILean.Text.TeX.setImpl
  let tex := `PILean.Text.TeX
  return (← runProblem? set).isNone && (← runProblem? ``PILean.Text.TeX.pieces).isNone &&
    opaqueExempt tex (some impl) impl tex true &&
    !opaqueExempt tex (some ``PILean.Text.TeX.piecesImpl) impl tex true &&
    !opaqueExempt tex none impl tex true &&
    !opaqueExempt tex (some impl) impl tex false &&
    !opaqueExempt `Other (some impl) impl tex true &&
    !opaqueExempt tex (some impl) impl `Other true

/-- info: true -/
#guard_msgs in #eval exemptionHolds

/-- True if the decisions about a picture use only trusted instances and constants: with the
modules that a link trusts, `pictureScalar?` finds the instance of `Scalar` and
`pictureListIsEmpty` builds its term; with no module trusted, the first finds none and the second
refuses. -/
def decisionTrustHolds : MetaM Bool := do
  let t ← trustedModules {} ``clean
  let some (k, sInst) ← pictureScalar? ``clean t | return false
  if (← pictureScalar? ``clean {}).isSome then return false
  let built ← try pure (some (← pictureListIsEmpty ``PILean.Picture.hidden ``clean k sInst t))
    catch _ => pure none
  let refused ← try pure (some (← pictureListIsEmpty ``PILean.Picture.hidden ``clean k sInst {}))
    catch _ => pure none
  return built.isSome && refused.isNone

/-- info: true -/
#guard_msgs in #eval decisionTrustHolds

/-- The refusal of a clause `trusting LeAnTeX`, as the check of the named roots gives it. -/
def leantexClause : MetaM String := do
  match ← namedTrustProblem? (← getEnv) { named := #[`LeAnTeX] } ``clean with
  | some m => return s!"refused: {← m.toString}"
  | none => return "accepted"

/--
info: "refused: LeAnTeX is a root of Lean's own libraries, of PILean's library or of LeAnTeX, which PILean trusts without a clause"
-/
#guard_msgs in #eval leantexClause

/-- True if the trust boundary of a check holds LeAnTeX's modules and PILean's. -/
def leantexTrusted : MetaM Bool := do
  let t ← trustedModules {} ``clean
  return t.contains `LeAnTeX && t.contains `LeAnTeXFonts.Figure && t.contains `PILean.Text.TeX &&
    !t.contains `PILeanTest.PictureTrust

/-- info: true -/
#guard_msgs in #eval leantexTrusted

/-! ### The checks -/

/-- The outputs of a picture. -/
def outputsOf (p : Picture Rat) : Array Output := ToOutputs.outputs p

/-- The checks of the outputs, the standings, the routes and the words. -/
def checks : Array (String × Bool) :=
  let ok := outputsOf cleanValue
  let bad := outputsOf broken
  let fl := outputsOf floatingValue
  #[("picture: a picture renders to an SVG, a PNG and a PDF with one specification",
      ok.map (·.format.name) == #["svg", "png", "pdf"] &&
        ok.all (fun o => (o.bytes ()).toOption.isSome) &&
        ok.all (·.spec == ok[0]!.spec) && (ok[0]!.inline ()).isSome &&
        ok.all (·.textEngine == TextEngine.tex.id)),
    ("picture: the inline picture is the SVG file",
      match ok[0]!.inline (), ok[0]!.bytes () with
      | some i, .ok b => (Svg.document i.width i.height i.nodes).toUTF8 == b
      | _, _ => false),
    ("picture: a drawing with an error gives an error for every output, and no inline picture",
      bad.size == 3 && bad.all (fun o => match o.bytes () with
        | .error e => (e.splitOn "the picture is not drawn").length > 1
        | .ok _ => false) && (bad[0]!.inline ()).isNone),
    ("picture: the floating parts are on every output, with their reasons; an exact picture has \
        none",
      fl.all (fun o => (o.floating ()).map (·.1) == #["#0.#l0"] &&
        (o.floating ()).all (·.2 == #["length"])) && ok.all (fun o => (o.floating ()).isEmpty)),
    ("picture: the warnings of the drawing are the problems of the SVG",
      (outputsOf { elems := [node "n" "a\\hsize=1em b c d e f g"] })[0]!.problems () ==
        ((({ elems := [node "n" "a\\hsize=1em b c d e f g"] } : Picture Rat).drawing).warnings
          ).toArray),
    ("standing: an exact picture is linked, a floating one linked-floating, by the kernel",
      standingOf "clean" == some ("linked", #[thm "clean_spec"]) &&
        standingOf "floating" == some ("linked-floating", #[thm "floating_spec"])),
    ("standing: a circle that is drawn in part is linked-floating, and a segment is linked",
      standingOf "part" == some ("linked-floating", #[thm "part_spec"]) &&
        partValue.inexact.map (·.2) == [[.length]] &&
        standingOf "heldPart" == some ("linked", #[thm "heldPart_spec"])),
    ("standing: a figure whose type is an abbreviation of a picture is a picture: floating, it is \
        linked-floating",
      standingOf "synonym" == some ("linked-floating", #[thm "synonym_spec"])),
    ("standing: a picture that hides a mark is not linked: figure_links_weak gives partial",
      standingOf "covered" == some ("partial", #[thm "covered_spec"]) &&
        standingOf "clipped" == some ("partial", #[thm "clipped_spec"]) &&
        standingOf "invisible" == some ("partial", #[thm "invisible_spec"])),
    ("hiding: the clean and the floating pictures use no route",
      cleanValue.hidden == [] && floatingValue.hidden == []),
    ("ink: a label whose spaces put its ink far from its place has an ink problem; so has a text \
        that leaves the view; a clean picture has none",
      !inkFarValue.drawing.inkProblems.isEmpty &&
        inkOutValue.drawing.inkProblems.any
          (fun p => (p.splitOn "not inside the view").length > 1) &&
        cleanValue.drawing.inkProblems.isEmpty && floatingValue.drawing.inkProblems.isEmpty),
    ("ink: an output of a trusted standing with an ink problem gives an error; an illustration \
        with it does not",
      (withStandingUnchecked (.linked #["A.t"]) (outputsOf inkFarValue)).all (fun o =>
        (o.bytes ()) matches .error _) &&
      (withStandingUnchecked (.linkedFloating #["A.t"]) (outputsOf inkFarValue)).all (fun o =>
        (o.bytes ()) matches .error _) &&
      (withStandingUnchecked (.illustration false) (outputsOf inkFarValue)).all (fun o =>
        (o.bytes ()) matches .ok _)),
    ("visibility: an output of a trusted standing with a mark that is not seen gives an error; an \
        illustration with it does not",
      (withStandingUnchecked (.linked #["A.t"]) (outputsOf unseenValue)).all (fun o =>
        (o.bytes ()) matches .error _) &&
      (withStandingUnchecked (.illustration false) (outputsOf unseenValue)).all (fun o =>
        (o.bytes ()) matches .ok _)),
    ("standing: a linked output with floating parts, and a linked-floating output with none, give \
        an error; the matching pairs do not",
      !(standingRenderProblems (.linked #["A.t"]) (outputsOf floatingValue)[0]!).isEmpty &&
        !(standingRenderProblems (.linkedFloating #["A.t"]) (outputsOf cleanValue)[0]!).isEmpty &&
        (standingRenderProblems (.linked #["A.t"]) (outputsOf cleanValue)[0]!).isEmpty &&
        (standingRenderProblems (.linkedFloating #["A.t"]) (outputsOf floatingValue)[0]!).isEmpty),
    ("build: two outputs whose paths differ only in the case of letters are refused",
      (pathClashes #["a/Fig.svg", "a/fig.svg"]).size == 1 &&
        (pathClashes #["a.svg", "b.svg"]).isEmpty &&
        (pathClashes #["a.svg", "a.svg"]).size == 1)]

/-- A record of the present format with the standing `w` and one theorem. -/
def recordWith (w : String) (format : String := sourceRecordFormat) :
    Except String Source :=
  Source.ofFields #[("module", "A"), ("decl", "A.f"), ("file", "A.lean"), ("line", "1"),
    ("column", "0"), ("version", "0"), ("record", format), ("standing", w), ("theorems", "[A.t]")]

/-- An audited figure with the standing `s`. -/
def audited (s : Standing) : AuditedFigure :=
  { module := "A", decl := "A.f", declName := `A.f, moduleName := `A, standing := s.word
    kind := auditStandingOf s, theorems := some #["A.t"], theoremDecls := #[`A.t]
    trusted := none, refused := false, checker := "" }

/-- The checks of the words: `linked-floating` is read whole, never as `linked`. -/
def wordChecks : Array (String × Bool) :=
  let verifyLine := fun (w : String) =>
    recordedStanding
      { path := "a.svg", format := "svg", bytes := 0, sha256 := "", fingerprint := "",
        module := "A", decl := "A.f", file := "A.lean", line := 1, column := 0, version := "0",
        standing := some w, theorems := some #["A.t"] }
  #[("words: a record of the present format reads linked-floating as linked-floating",
      (recordWith "linked-floating").toOption.bind (·.standing) == some "linked-floating"),
    ("words: a word that begins with linked is refused unless it is linked or linked-floating",
      ["linked-", "linkedfloating", "linked-floating-x", "linked floating", "linked-bogus"].all
        fun w => (recordWith w).toOption.isNone),
    ("words: a record of the format before it refuses linked-floating, and reads linked as \
        unchecked",
      (recordWith "linked-floating" "pilean-record-5").toOption.isNone &&
        (recordWith "linked" "pilean-record-5").toOption.bind (·.standing) == some "unchecked" &&
        (recordWith "partial" "pilean-record-5").toOption.bind (·.standing) == some "unchecked"),
    ("words: pilean-verify names linked-floating with its floating parts, and not as linked",
      (verifyLine "linked-floating").startsWith " [Claimed by the build: linked with floating \
        parts" && (verifyLine "linked").startsWith " [Claimed by the build: linked to"),
    ("words: the audit reports linked and linked-floating as a difference",
      !(auditDifferences (audited (.linked #["A.t"])) (.manifest (.of "m")) (some "linked-floating")
        (some #["A.t"]) none false).isEmpty &&
      !(auditDifferences (audited (.linkedFloating #["A.t"])) (.manifest (.of "m")) (some "linked")
        (some #["A.t"]) none false).isEmpty &&
      (auditDifferences (audited (.linkedFloating #["A.t"])) (.manifest (.of "m"))
        (some "linked-floating") (some #["A.t"]) none false).isEmpty),
    ("words: the label of linked-floating says floating parts in its first line",
      linkedFloatingLabel.startsWith "Linked theorem with floating parts:" &&
        (Standing.linkedFloating #["A.t"]).label != linkedLabel),
    ("words: a manifest of the format before the present one reads partial as unchecked",
      let e : ManifestEntry :=
        { path := "a.svg", format := "svg", bytes := 0,
          sha256 := String.ofList (List.replicate 64 '0'),
          fingerprint := String.ofList (List.replicate 64 '0'), module := "A", decl := "A.f",
          file := "A.lean", line := 1, column := 0, version := "0", standing := some "partial",
          theorems := some #["A.t"] }
      let older := (Manifest.render #[e]).replace manifestFormat richManifestFormat
      ((Manifest.parse older.toUTF8).toOption.map (·.map (·.standing))) == some #[some "unchecked"]
        && ((Manifest.parse (Manifest.render #[e]).toUTF8).toOption.map (·.map (·.standing))) ==
          some #[some "partial"]),
    ("words: the audited lead states its condition",
      auditedLead == "Checked by the publisher's audit, if the build's compiled files are well \
        formed:" && ((auditedText "I" "R").splitOn "malformed compiled file").length == 2)]

/-- The checks of the I/O: a build of a picture with an error writes nothing. -/
def ioChecks : IO (Array (String × Bool)) := do
  let brokenEntries := entries.filter (·.decl == "PILeanTest.PictureTrust.broken")
  let cleanEntries := entries.filter (·.decl == "PILeanTest.PictureTrust.clean")
  let r1 ← renderAll brokenEntries
  let r2 ← renderAll cleanEntries
  let warned : FigureEntry :=
    { module := "PILeanTest.PictureTrust", decl := "PILeanTest.PictureTrust.warned",
      file := "PILeanTest/PictureTrust.lean", line := 1, column := 0,
      sourceHash := String.ofList (List.replicate 64 '0'),
      outputs := fun _ => outputsOf { elems := [node "n" "a\\hsize=1em b c d e f g"] } }
  let r3 ← renderAll #[warned]
  let inkFar : FigureEntry :=
    { warned with decl := "PILeanTest.PictureTrust.inkFar",
                  outputs := fun _ =>
                    withStandingUnchecked (.linked #["A.t"]) (outputsOf inkFarValue) }
  let r4 ← renderAll #[inkFar]
  let warnings := match r3 with
    | .ok fs => fs.foldl (fun acc (f : BuiltFile) => acc ++ f.entry.warnings) #[]
    | .error _ => #[]
  let roundTrip := match r3 with
    | .ok fs => (Manifest.parse (Manifest.render (fs.map (·.entry))).toUTF8).toOption.map
        (·.map (·.warnings)) == some (fs.map (·.entry.warnings))
    | .error _ => false
  return #[("picture: a build of a picture whose drawing has an error fails and makes no file",
      brokenEntries.size == 1 && r1 matches .error _),
    ("picture: a build of an exact picture makes its three files",
      match r2 with
      | .ok fs => fs.size == 3
      | .error _ => false),
    ("build: the warnings of a figure are in its manifest entry, and read back",
      !warnings.isEmpty && roundTrip),
    ("build: a build of a linked figure with an ink problem fails and makes no file",
      r4 matches .error _)]

end PILeanTest.PictureTrust
