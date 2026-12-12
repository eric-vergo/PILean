/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILean.Trust.Build
import PILean.Trust.Verify

/-!
# Tests of a figure's standing

Small figures: one with a linked theorem (`linked`), one linked with the command's other name
`figure_proves`, one marked `@[figure illustration]`, one neither, and three whose theorems say
nothing of substance about them. `figure_links` refuses those three, and `figure_links_weak`
links them. Two have no condition in front of their statements, so their standing is `partial`;
one has a hypothesis, so its standing is `conditional`. `figure_links` also refuses a theorem
under a hypothesis (also one behind a definition), one whose leading variable ranges over `Empty`
or over a type with no instance, and an equation of the figure with itself. `figure_links_weak`
links the first ones as `conditional` and the equation with itself as `partial`, and it links a
statement about the figure's marks, an inequality under a variable over `Nat` and a negation as
`partial`. It links an unconditional equation as `linked`. `figure_links` accepts a leading
variable over `Nat` or over a type with a derived `Inhabited` instance. The full-figure check
refuses the conditional statements. A figure with theorems of several classes takes the strongest
and lists its theorems only. `figures%` gives each figure its standing; a build records it in
every file's source record and in the manifest, `pilean-verify` repeats it;
`pilean-build --require-standing` refuses the unmarked illustration and accepts the others;
`figure_links` refuses a marked figure; the attribute refuses any other argument; a source record
or a manifest with a malformed standing is refused, and one of an older format reads its
standings `linked`, `conditional` and `proved` as `unchecked`.
-/

namespace PILeanTest.Standing

open PILean PILean.Trust PILean.Diagram

/-- A figure with a theorem: the Dyck path `UD`. -/
@[figure] def linkedPath : Diagram := (LatticePath.ofDyck [true, false]).figure

/-- The figure is the Dyck path of `UD`, and it draws two steps, ending at `(2, 0)`. -/
theorem linkedPath_spec : linkedPath = (LatticePath.ofDyck [true, false]).figure ∧
    linkedPath.steps.map (fun (_, _, q) => q) = [(1, 1), (2, 0)] :=
  ⟨rfl, by decide +kernel⟩

figure_links linkedPath linkedPath_spec

/-- The figure draws two steps, ending at `(2, 0)`: a statement about its steps only. -/
theorem linkedPath_steps : linkedPath.steps.map (fun (_, _, q) => q) = [(1, 1), (2, 0)] := by
  decide +kernel

/-- A figure marked as an illustration: a dot. -/
@[figure illustration] def markedSketch : Diagram :=
  { marks := [{ part := .guide, shape := .dot (0, 0) }] }

/-- A figure linked with `figure_proves`, the command's other name: the Dyck path `UUDD`. -/
@[figure] def aliasPath : Diagram := (LatticePath.ofDyck [true, true, false, false]).figure

/-- The figure is the Dyck path of `UUDD`. -/
theorem aliasPath_spec : aliasPath = (LatticePath.ofDyck [true, true, false, false]).figure :=
  rfl

figure_proves aliasPath aliasPath_spec

/-- A figure whose title claims something false and whose linked theorem is a disjunction with
`True`. -/
@[figure]
def vacuousOr : Diagram :=
  { marks := [{ part := .note 0, shape := .text "K(5,2) has 16 edges" (0, 0) .center }],
    title := "The Petersen graph" }

/-- True, and says nothing of the figure. -/
theorem vacuousOr_spec : True ∨ vacuousOr = vacuousOr := Or.inl trivial

/--
error: the statement of PILeanTest.Standing.vacuousOr_spec does not state PILeanTest.Standing.vacuousOr as an equation. figure_links needs an unconditional equation `PILeanTest.Standing.vacuousOr = …` among the conjuncts of the statement. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links vacuousOr vacuousOr_spec

figure_links_weak vacuousOr vacuousOr_spec

/-- A figure named only in an unused hypothesis of its linked theorem. -/
@[figure]
def vacuousHypothesis : Diagram := { marks := [], title := "All primes are odd" }

/-- `1 = 1`, under a hypothesis about the figure that is not used. -/
theorem vacuousHypothesis_spec (_h : vacuousHypothesis = vacuousHypothesis) : 1 = 1 := rfl

/--
error: the statement of PILeanTest.Standing.vacuousHypothesis_spec is not unconditional: it has the hypothesis _h : vacuousHypothesis = vacuousHypothesis in front of its statement. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links vacuousHypothesis vacuousHypothesis_spec

figure_links_weak vacuousHypothesis vacuousHypothesis_spec

/-- A figure whose linked theorem is a property every diagram has. -/
@[figure]
def vacuousBound : Diagram := { marks := [], title := "π = 3" }

/-- The number of marks is at least zero. -/
theorem vacuousBound_spec : vacuousBound.marks.length ≥ 0 := Nat.zero_le _

/--
error: the statement of PILeanTest.Standing.vacuousBound_spec does not state PILeanTest.Standing.vacuousBound as an equation. figure_links needs an unconditional equation `PILeanTest.Standing.vacuousBound = …` among the conjuncts of the statement. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links vacuousBound vacuousBound_spec

figure_links_weak vacuousBound vacuousBound_spec

/-- A type with an element but with no instance that says so. -/
structure Secret where
  /-- The number it holds. -/
  n : Nat

/-- A type with a derived `Inhabited` instance. -/
structure Seed where
  /-- The number it holds. -/
  n : Nat
deriving Inhabited

/-- A figure whose theorem holds only under a false hypothesis. -/
@[figure] def falsePremise : Diagram := { marks := [], title := "actual" }

/-- Under the false hypothesis `2 + 2 = 5`, the figure has another title. -/
theorem falsePremise_spec (h : 2 + 2 = 5) :
    falsePremise = { marks := [], title := "different" } :=
  absurd h (by decide)

/--
error: the statement of PILeanTest.Standing.falsePremise_spec is not unconditional: it has the hypothesis h : 2 + 2 = 5 in front of its statement. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links falsePremise falsePremise_spec

figure_links_weak falsePremise falsePremise_spec

/-- A figure whose theorem has a hypothesis after a variable. -/
@[figure] def impliedPremise : Diagram := { marks := [], title := "actual" }

/-- For every `n < 0`, the figure has another title. -/
theorem impliedPremise_spec :
    ∀ n : Nat, n < 0 → impliedPremise = { marks := [], title := "zwei" } :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/--
error: the statement of PILeanTest.Standing.impliedPremise_spec is not unconditional: it has the hypothesis n < 0 in front of its statement. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links impliedPremise impliedPremise_spec

figure_links_under_hypotheses impliedPremise impliedPremise_spec

/-- A figure whose theorem ranges over the empty type. -/
@[figure] def emptyBinder : Diagram := { marks := [], title := "actual" }

/-- For every element of `Empty`, the figure has another title. -/
theorem emptyBinder_spec : ∀ _x : Empty, emptyBinder = { marks := [], title := "bogus" } :=
  fun x => nomatch x

/--
error: the statement of PILeanTest.Standing.emptyBinder_spec is not unconditional: its variable _x, which ranges over Empty, is not known to have an element: Lean finds no instance of Nonempty or Inhabited for it. An empty type makes the statement true for no value. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links emptyBinder emptyBinder_spec

figure_links_weak emptyBinder emptyBinder_spec

/-- A figure whose theorem ranges over a type with no instance. -/
@[figure] def unknownBinder : Diagram := { marks := [], title := "actual" }

/-- For every `Secret`, the figure is what it is. -/
theorem unknownBinder_spec : ∀ _s : Secret, unknownBinder = { marks := [], title := "actual" } :=
  fun _ => rfl

/--
error: the statement of PILeanTest.Standing.unknownBinder_spec is not unconditional: its variable _s, which ranges over Secret, is not known to have an element: Lean finds no instance of Nonempty or Inhabited for it. An empty type makes the statement true for no value. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links unknownBinder unknownBinder_spec

figure_links_weak unknownBinder unknownBinder_spec

/-- A figure whose theorem is the equation of the figure with itself. -/
@[figure] def selfEquation : Diagram := { marks := [], title := "anything" }

/-- The figure is equal to itself. -/
theorem selfEquation_spec : selfEquation = selfEquation := rfl

/--
error: the equation of PILeanTest.Standing.selfEquation in PILeanTest.Standing.selfEquation_spec has a value that mentions PILeanTest.Standing.selfEquation, so it holds whatever PILeanTest.Standing.selfEquation is. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links selfEquation selfEquation_spec

figure_links_weak selfEquation selfEquation_spec

/-- A figure whose theorem has leading variables over `Nat` and over `Seed`, which have
instances. -/
@[figure] def inhabitedBinders : Diagram := { marks := [], title := "inhabited" }

/-- For every `n` and `s`, the figure is written out, and `n + 0 = n`. -/
theorem inhabitedBinders_spec :
    ∀ (n : Nat) (_s : Seed), inhabitedBinders = { marks := [], title := "inhabited" } ∧
      n + 0 = n :=
  fun _ _ => ⟨rfl, rfl⟩

figure_links inhabitedBinders inhabitedBinders_spec

/-- A figure with one theorem of each command: the unconditional one decides its standing. -/
@[figure] def bothLinks : Diagram := { marks := [], title := "both" }

/-- The figure written out. -/
theorem bothLinks_spec : bothLinks = { marks := [], title := "both" } := rfl

/-- Under a hypothesis, the figure has the title `both`. -/
theorem bothLinks_given (_h : 1 = 1) : bothLinks.title = "both" := rfl

figure_links_weak bothLinks bothLinks_given
figure_links bothLinks bothLinks_spec

/-- A statement that holds under the false hypothesis inside its definition. -/
def HiddenPremise (d : Diagram) : Prop := ∀ _h : 2 + 2 = 5, d = { marks := [], title := "other" }

/-- A figure whose theorem has a hypothesis behind a definition. -/
@[figure] def hiddenPremise : Diagram := { marks := [], title := "actual" }

/-- Under the false hypothesis of `HiddenPremise`, the figure has another title. -/
theorem hiddenPremise_spec : HiddenPremise hiddenPremise := fun h => absurd h (by decide)

/--
error: the statement of PILeanTest.Standing.hiddenPremise_spec is not unconditional once the definitions at its head are unfolded: it has the hypothesis _h : 2 + 2 = 5 in front of its statement. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links hiddenPremise hiddenPremise_spec

figure_links_weak hiddenPremise hiddenPremise_spec

/-- A figure whose theorem states its marks only. -/
@[figure] def marksOnly : Diagram := { marks := [], title := "marks" }

/-- The figure has no marks. -/
theorem marksOnly_spec : marksOnly.marks = [] := rfl

/--
error: the statement of PILeanTest.Standing.marksOnly_spec does not state PILeanTest.Standing.marksOnly as an equation. figure_links needs an unconditional equation `PILeanTest.Standing.marksOnly = …` among the conjuncts of the statement. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links marksOnly marksOnly_spec

figure_links_weak marksOnly marksOnly_spec

/-- A figure whose theorem is an inequality under a variable over `Nat`. -/
@[figure] def boundUnder : Diagram := { marks := [], title := "bound" }

/-- For every `n`, the number of marks plus `n` is at least `n`. -/
theorem boundUnder_spec : ∀ n : Nat, boundUnder.marks.length + n ≥ n :=
  fun _ => Nat.le_add_left _ _

figure_links_weak boundUnder boundUnder_spec

/-- A figure whose theorem is a negation. -/
@[figure] def negated : Diagram := { marks := [], title := "negated" }

/-- The title is not `other`. -/
theorem negated_spec : negated.title ≠ "other" := by decide

figure_links_weak negated negated_spec

/-- A figure linked to its unconditional equation by the weaker command. -/
@[figure] def weakEquation : Diagram := { marks := [], title := "weak" }

/-- The figure written out. -/
theorem weakEquation_spec : weakEquation = { marks := [], title := "weak" } := rfl

figure_links_weak weakEquation weakEquation_spec

/-- A figure with a theorem under a hypothesis and a partial statement. -/
@[figure] def mixedLinks : Diagram := { marks := [], title := "mixed" }

/-- Under a hypothesis, the figure has the title `mixed`. -/
theorem mixedLinks_given (_h : 1 = 1) : mixedLinks.title = "mixed" := rfl

/-- The figure has no marks. -/
theorem mixedLinks_marks : mixedLinks.marks = [] := rfl

figure_links_weak mixedLinks mixedLinks_given
figure_links_weak mixedLinks mixedLinks_marks

/-- A figure with a partial statement and an unconditional equation. -/
@[figure] def strongAndPartial : Diagram := { marks := [], title := "strong" }

/-- The figure has no marks. -/
theorem strongAndPartial_marks : strongAndPartial.marks = [] := rfl

/-- The figure written out. -/
theorem strongAndPartial_spec : strongAndPartial = { marks := [], title := "strong" } := rfl

figure_links_weak strongAndPartial strongAndPartial_marks
figure_links strongAndPartial strongAndPartial_spec

-- An instance counts only when it rests on the standard axioms: an instance of `Nonempty Secret`
-- from an axiom, added for this check alone, does not give `Secret` an element.
#guard_msgs in
run_meta do
  let secret := Lean.mkConst ``Secret
  if ← hasElement #[] secret then throwError "Secret has an element without an instance"
  unless ← hasElement #[] (Lean.mkConst ``Seed) do throwError "Seed has no element"
  let cls := Lean.mkApp (Lean.mkConst ``Nonempty [Lean.Level.one]) secret
  let ax : Lean.AxiomVal :=
    { name := `PILeanTest.Standing.secretNonempty, levelParams := [], type := cls,
      isUnsafe := false }
  Lean.withoutModifyingEnv do
    Lean.addDecl (.axiomDecl ax)
    Lean.Meta.addInstance ax.name .global 1000
    unless (← Lean.Meta.synthInstance? cls).isSome do
      throwError "the instance from the axiom is not found"
    if ← hasElement #[] secret then throwError "an instance from an axiom gives Secret an element"

-- The full-figure check refuses each statement whose leading binders are a condition.
#guard_msgs in
run_cmd do
  for (f, t) in [(``falsePremise, ``falsePremise_spec), (``impliedPremise, ``impliedPremise_spec),
      (``emptyBinder, ``emptyBinder_spec), (``unknownBinder, ``unknownBinder_spec)] do
    let p ← Lean.Elab.Command.liftTermElabM (figurePinProblem? (`PILeanTest.Standing).isPrefixOf f t)
    if p.isNone then throwError "the full-figure check accepts {t}"
  if let some m ← Lean.Elab.Command.liftTermElabM
      (figurePinProblem? (`PILeanTest.Standing).isPrefixOf ``inhabitedBinders
        ``inhabitedBinders_spec) then
    throwError "the full-figure check refuses variables over inhabited types: {m}"

/-- The word of `pinnedPath`: `UD`. -/
def pinnedWord : List Bool := [true, false]

/-- A figure whose linked theorem writes it out: the Dyck path of `pinnedWord`. -/
@[figure] def pinnedPath : Diagram := (LatticePath.ofDyck pinnedWord).figure

/-- The figure is the Dyck path of the word `UD`, both written out, so the statement determines
the figure. -/
theorem pinnedPath_spec :
    pinnedPath = (LatticePath.ofDyck pinnedWord).figure ∧ pinnedWord = [true, false] :=
  ⟨rfl, rfl⟩

figure_links pinnedPath pinnedPath_spec

/-- The figure written out in terms of the word, which is not. -/
theorem pinnedPath_open : pinnedPath = (LatticePath.ofDyck pinnedWord).figure := rfl

/-- The word's pin mentions the word. -/
theorem pinnedPath_circular :
    pinnedPath = (LatticePath.ofDyck pinnedWord).figure ∧ pinnedWord = pinnedWord.take 2 :=
  ⟨rfl, rfl⟩

/-- The pins depend on a variable of the statement. -/
theorem pinnedPath_bound (w : List Bool) (h : pinnedWord = w) :
    pinnedPath = (LatticePath.ofDyck w).figure ∧ pinnedWord = w :=
  ⟨h ▸ rfl, h⟩

-- A statement determines its figure when it writes out the figure and every definition of the
-- local modules the value uses; one that leaves a definition open, pins a definition by itself,
-- or pins through a variable does not, and neither does a statement that names the figure only.
#guard_msgs in
run_cmd do
  let problem := fun (fig thm : Lean.Name) => Lean.Elab.Command.liftTermElabM
    (figurePinProblem? (`PILeanTest.Standing).isPrefixOf fig thm)
  if let some m ← problem `PILeanTest.Standing.pinnedPath `PILeanTest.Standing.pinnedPath_spec then
    throwError "the written-out statement is refused: {m}"
  for t in [`PILeanTest.Standing.pinnedPath_open, `PILeanTest.Standing.pinnedPath_circular,
      `PILeanTest.Standing.pinnedPath_bound] do
    if (← problem `PILeanTest.Standing.pinnedPath t).isNone then throwError "{t} is accepted"
  if (← problem `PILeanTest.Standing.linkedPath `PILeanTest.Standing.linkedPath_steps).isNone then
    throwError "a statement about the figure's steps is accepted"

/-- A figure with no linked theorem and no marking: a dot. -/
@[figure] def unmarkedSketch : Diagram :=
  { marks := [{ part := .guide, shape := .dot (1, 0) }] }

/-- A statement about the marked figure. -/
theorem markedSketch_marks : markedSketch.marks.length = 1 := rfl

/--
error: PILeanTest.Standing.markedSketch is marked @[figure illustration]; a figure with a linked theorem is not an illustration: remove the marking
-/
#guard_msgs in
figure_links markedSketch markedSketch_marks

/-- error: @[figure] takes no argument other than `illustration` -/
#guard_msgs in
/-- Not registered: the argument is not `illustration`. -/
@[figure linked] def badArgument : Diagram := { marks := [] }

/-- The figures of this module, as `figures%` gives them. -/
def entries : Array FigureEntry :=
  (figures% : Array FigureEntry).filter (·.module == "PILeanTest.Standing")

/-- The entry of a declaration of this module. -/
def entryOf (d : String) : Option FigureEntry :=
  entries.find? (·.decl == s!"PILeanTest.Standing.{d}")

/-- The source record of the first output of an entry. -/
def sourceOf (d : String) : Option Source :=
  (entryOf d).bind fun e => (e.outputs ())[0]?.map (e.source ·)

/-- Checks that need no files. -/
def checks : Array (String × Bool) :=
  let valid : Source :=
    { module := "M", decl := "M.d", file := "M.lean", line := 1, column := 0, version := "1" }
  #[("standing: a figure with a linked theorem is linked, to its theorem",
      (entryOf "linkedPath").map (·.standing) ==
        some (.linked #["PILeanTest.Standing.linkedPath_spec"])),
    ("standing: figure_proves links as figure_links does",
      (entryOf "aliasPath").map (·.standing) ==
        some (.linked #["PILeanTest.Standing.aliasPath_spec"])),
    ("standing: a theorem with a hypothesis or a variable over a type not shown to have an \
        element in front of its statement gives the standing conditional, also behind a \
        definition and under the command's other name",
      ["vacuousHypothesis", "falsePremise", "impliedPremise", "emptyBinder", "unknownBinder",
        "hiddenPremise"].all fun d =>
        (entryOf d).map (·.standing) ==
          some (.conditional #[s!"PILeanTest.Standing.{d}_spec"])),
    ("standing: a theorem with no condition in front of it that is not an unconditional \
        equation gives the standing partial: a disjunction, a bound, an equation of the figure \
        with itself, its marks, an inequality under a variable over Nat, a negation",
      ["vacuousOr", "vacuousBound", "selfEquation", "marksOnly", "boundUnder", "negated"].all
        fun d => (entryOf d).map (·.standing) ==
          some (.partialStatement #[s!"PILeanTest.Standing.{d}_spec"])),
    ("standing: the weaker command gives an unconditional equation the standing linked",
      (entryOf "weakEquation").map (·.standing) ==
        some (.linked #["PILeanTest.Standing.weakEquation_spec"])),
    ("standing: a figure with a partial statement and a theorem under a hypothesis is partial, to \
        the partial statement only",
      (entryOf "mixedLinks").map (·.standing) ==
        some (.partialStatement #["PILeanTest.Standing.mixedLinks_marks"])),
    ("standing: a figure with an unconditional equation and a partial statement is linked, to the \
        equation only",
      (entryOf "strongAndPartial").map (·.standing) ==
        some (.linked #["PILeanTest.Standing.strongAndPartial_spec"])),
    ("standing: variables over types with instances keep the standing linked",
      (entryOf "inhabitedBinders").map (·.standing) ==
        some (.linked #["PILeanTest.Standing.inhabitedBinders_spec"])),
    ("standing: a figure with theorems of both commands is linked, to the unconditional one",
      (entryOf "bothLinks").map (·.standing) ==
        some (.linked #["PILeanTest.Standing.bothLinks_spec"])),
    ("standing: every standing is worded linked, partial, conditional or illustration",
      entries.all fun e =>
        ["linked", "partial", "conditional", "illustration"].contains e.standing.word),
    ("standing: the four labels and the three texts differ, and only the linked label says \
        Linked theorem or unconditional",
      let labels := [linkedLabel, partialLabel, conditionalLabel, uncheckedLabel,
        illustrationLabel]
      let texts := [linkedCheckedText "T", partialCheckedText "T", conditionalCheckedText "T"]
      labels.eraseDups.length == 5 && texts.eraseDups.length == 3 &&
        (labels.filter fun l => (l.splitOn "Linked theorem").length > 1) == [linkedLabel] &&
        (labels.filter fun l => (l.splitOn "unconditional").length > 1) == [linkedLabel] &&
        !texts.any (fun t => texts.any fun u => t != u && (u.splitOn t).length > 1) &&
        (standingWordsJson.splitOn "\"partial\":").length == 2 &&
        (standingWordsJson.splitOn "\"unchecked\":").length == 2 &&
        (standingWordsJson.splitOn "\"partialChecked\":").length == 2),
    ("standing: a label that claims no check, wrapped at any of its spaces, leaves no line that \
        begins with words that read as a claim (checked, linked theorem, theorem is linked, \
        accepted); the check finds such a line in a label that has one",
      [partialLabel, conditionalLabel, uncheckedLabel, illustrationLabel,
          refusedIllustrationLabel].all (fun l => labelTailClaims l == []) &&
        labelTailClaims "Theorem linked by the author, not checked under the present rules" ==
          ["checked under the present rules"] &&
        labelTailClaims "Illustration: no theorem is linked to it" ==
          ["theorem is linked to it"] &&
        labelTailClaims "Illustration: PILean accepted no linked theorem for it" ==
          ["accepted no linked theorem for it", "linked theorem for it"]),
    ("standing: a marked figure is a marked illustration",
      (entryOf "markedSketch").map (·.standing) == some (.illustration true)),
    ("standing: a figure neither linked nor marked is an unmarked illustration",
      (entryOf "unmarkedSketch").map (·.standing) == some (.illustration false)),
    ("standing: every output of a figure carries its standing",
      entries.all fun e => (e.outputs ()).all (·.standing == e.standing)),
    ("standing: --require-standing names the unmarked illustration only",
      unmarkedIllustrations entries == #["PILeanTest.Standing.unmarkedSketch"]),
    ("standing: the source record of a linked figure names its theorem",
      (sourceOf "linkedPath").map (fun s => (s.standing, s.theorems)) ==
        some (some "linked", some #["PILeanTest.Standing.linkedPath_spec"]) &&
        (sourceOf "linkedPath").any (·.fields.any (·.1 == "theorems")) &&
        !(sourceOf "linkedPath").any (·.fields.any (·.1 == "proves"))),
    ("standing: the source record of a conditional figure says so, with its theorem",
      (sourceOf "falsePremise").map (fun s => (s.standing, s.theorems)) ==
        some (some "conditional", some #["PILeanTest.Standing.falsePremise_spec"])),
    ("standing: the source record of a partial figure says so, with its theorem",
      (sourceOf "vacuousOr").map (fun s => (s.standing, s.theorems)) ==
        some (some "partial", some #["PILeanTest.Standing.vacuousOr_spec"])),
    ("standing: the source record of an illustration says so, with no theorem",
      (sourceOf "markedSketch").map (fun s => (s.standing, s.theorems)) ==
        some (some "illustration", none)),
    ("standing: a record that claims a link without a theorem cannot be written or read",
      (Source.validate { valid with standing := some "linked" } matches .error _) &&
        (Source.validate { valid with standing := some "proved", theorems := some #["A"] }
          matches .error _) &&
        (Source.ofFields (valid.fields.push ("standing", "linked")) matches .error _) &&
        (Source.validate { valid with standing := some "conditional" } matches .error _) &&
        (Source.ofFields (valid.fields.push ("standing", "conditional")) matches .error _) &&
        (Source.ofFields (valid.fields.push ("standing", "proved")) matches .error _) &&
        (Source.ofFields (valid.fields ++ #[("standing", "illustration"), ("theorems", "T")])
          matches .error _) &&
        (Source.ofFields (valid.fields.push ("standing", "certain")) matches .error _) &&
        (Source.validate { valid with standing := some "partial" } matches .error _) &&
        (Source.validate { valid with standing := some "unchecked", theorems := some #["A"] }
          matches .error _) &&
        (Source.ofFields (valid.fields ++ #[("standing", "unchecked"), ("theorems", "[A]")])
          matches .error _) &&
        (Source.ofFields (valid.fields ++ #[("standing", "linked"), ("theorems", "A  B")])
          matches .error _) &&
        (Source.ofFields (valid.fields ++
          #[("standing", "linked"), ("theorems", "A"), ("proves", "A")]) matches .error _) &&
        (Source.ofFields (valid.fields ++
          #[("standing", "linked"), ("proves", "A"), ("proves", "A")]) matches .error _)),
    ("standing: a well-formed record is read back",
      (Source.ofFields (valid.fields ++
        #[("standing", "linked"), ("theorems", "[A,B]")])).toOption ==
        some { valid with standing := some "linked", theorems := some #["A", "B"] }),
    ("standing: a record in the earlier form, names separated by spaces, is read",
      (Source.ofFields (valid.fields ++ #[("standing", "linked"), ("theorems", "A B")])).toOption ==
        some { valid with standing := some "linked", theorems := some #["A", "B"] }),
    ("standing: a conditional record and a partial record are read back",
      (Source.ofFields (valid.fields ++
        #[("standing", "conditional"), ("theorems", "[A]")])).toOption ==
        some { valid with standing := some "conditional", theorems := some #["A"] } &&
      (Source.ofFields (valid.fields ++
        #[("standing", "partial"), ("theorems", "[A]")])).toOption ==
        some { valid with standing := some "partial", theorems := some #["A"] } &&
      (Source.validate { valid with standing := some "partial", theorems := some #["A"] }
        matches .ok _)),
    ("standing: a record of the present format that writes proved is refused",
      Source.ofFields (valid.fields ++ #[("standing", "proved"), ("proves", "A B")])
        matches .error _),
    ("standing: names with a space, quotes, a comma, brackets, a percent sign and a backslash \
        are written without a backslash and read back as they are",
      let ts := #["A.«b c»", "D.«e \"f\" g»", "H.«i, [j] 5% \\k»", "L.m"]
      let r : Source := { valid with standing := some "linked", theorems := some ts }
      r.fields.contains ("theorems",
        "[A.«b c»,D.«e \"f\" g»,H.«i%2C %5Bj%5D 5%25 %5Ck»,L.m]") &&
        (Source.ofFields r.fields).toOption == some r && r.validate matches .ok _ &&
        !(theoremsText ts).any (· == '\\')),
    ("standing: a list of theorems that is empty, has an empty or a repeated name, is not closed, \
        or holds an escape that is malformed or not needed, or a character that needs one, is \
        refused",
      ["[]", "[,]", "[A,]", "[A,A]", "[A", "[[A]]", "[A%2]", "[A%41]", "[A%2c]", "[A\\B]",
        "[A%ZZ]"].all fun v =>
        Source.ofFields (valid.fields ++ #[("standing", "linked"), ("theorems", v)])
          matches .error _),
    ("standing: under the earlier key, only the earlier form is read",
      Source.ofFields (valid.fields ++ #[("standing", "linked"), ("proves", "[A]")])
        matches .error _),
    ("standing: every record this writer makes names its format",
      valid.fields.contains ("record", sourceRecordFormat) &&
        sourceRecordFormat == "pilean-record-5"),
    ("standing: a record of an older format, without the key record or of pilean-record-2, reads \
        linked, conditional and proved as unchecked and says that it is of an older format; it \
        cannot carry partial",
      let older := { valid with olderFormat := true }
      let record2 := (valid.fields.filter (·.1 != "record")).push ("record", "pilean-record-2")
      !older.fields.any (·.1 == "record") &&
        ["linked", "conditional"].all (fun w =>
          (Source.ofFields (older.fields ++ #[("standing", w), ("theorems", "[A]")])).toOption
            == some { older with standing := some "unchecked", theorems := some #["A"] } &&
          (Source.ofFields (record2 ++ #[("standing", w), ("theorems", "[A]")])).toOption
            == some { older with standing := some "unchecked", theorems := some #["A"] }) &&
        (Source.ofFields (older.fields ++ #[("standing", "proved"), ("proves", "A B")])).toOption
          == some { older with standing := some "unchecked", theorems := some #["A", "B"] } &&
        (Source.ofFields (older.fields ++ #[("standing", "illustration")])).toOption ==
          some { older with standing := some "illustration" } &&
        (Source.ofFields (older.fields ++
          #[("standing", "conditional"), ("theorems", "A")])).toOption ==
          some { older with standing := some "unchecked", theorems := some #["A"] } &&
        (Source.ofFields (record2 ++ #[("standing", "partial"), ("theorems", "[A]")])
          matches .error _) &&
        (Source.ofFields (older.fields ++ #[("standing", "unchecked"), ("theorems", "[A]")])
          matches .error _)),
    ("standing: a record of an unknown format is refused, and one of an older format is not \
        written",
      (Source.ofFields ((valid.fields.filter (·.1 != "record")) ++
        #[("record", "pilean-record-6"), ("standing", "linked"), ("theorems", "[A]")])
        matches .error _) &&
        (Source.validate { valid with olderFormat := true } matches .error _))]

/-- A manifest entry of a linked figure whose theorems' names hold a space and quotes. -/
def quotedEntry : ManifestEntry :=
  { path := "M/fig.svg", format := "svg", bytes := 1,
    sha256 := String.ofList (List.replicate 64 'a'),
    fingerprint := String.ofList (List.replicate 64 'b'), module := "M", decl := "M.fig",
    file := "M.lean", line := 1, column := 0, version := "1", standing := some "linked",
    theorems := some #["M.«fig spec»", "M.«the \"fig\"»", "M.fig_spec"] }

/-- The manifest text of one entry in the format `pilean-manifest-2`, from its rendering in the
current format with the theorems `ts` written `spaced`. -/
def spacedManifest (m : ManifestEntry) (spaced : String) : String :=
  let t := Manifest.render #[{ m with theorems := none }]
  ((t.replace manifestFormat spacedManifestFormat).replace "\"standing\":\"linked\""
    s!"\"standing\":\"linked\",\"theorems\":\"{spaced}\"")

/-- Checks of the manifest's list of theorems: names with a space and quotes go through it as
they are, the earlier format's string of names is read, and a list in the wrong form for its
format is refused. -/
def manifestChecks : Array (String × Bool) :=
  let text := Manifest.render #[quotedEntry]
  let current := (Manifest.parse text.toUTF8).toOption == some #[quotedEntry]
  let plain := { quotedEntry with theorems := some #["M.a", "M.b"] }
  let trustedSvg := { quotedEntry with
    path := "M/fig.svg", trusted := some #["Lib (package lib)"],
    checker := some (String.ofList (List.replicate 64 'c')) }
  let trustedPng := { trustedSvg with path := "M/fig.png", format := "png" }
  #[("standing: a manifest whose files of one declaration record different trusted libraries or \
        checkers is refused; the same libraries and checker are read with the package names",
      (Manifest.parse (Manifest.render #[trustedPng, trustedSvg]).toUTF8).toOption ==
        some #[trustedPng, trustedSvg] &&
      (Manifest.parse (Manifest.render #[{ trustedPng with trusted := none }, trustedSvg]).toUTF8)
        matches .error _ &&
      (Manifest.parse (Manifest.render #[{ trustedPng with checker := none }, trustedSvg]).toUTF8)
        matches .error _ &&
      (recordedStanding trustedSvg).endsWith
        s!" (the author chose to trust: \"Lib (package lib)\") (PILean checker of the build: \
          \"{trustedSvg.checker.get!}\")"),
    ("standing: a manifest lists the theorems as a JSON array, names with a space and quotes \
        as they are",
      current &&
        (text.splitOn "\"theorems\":[\"M.«fig spec»\",\"M.«the \\\"fig\\\"»\",").length == 2),
    ("standing: a manifest of the earlier format, names separated by spaces, is read, its \
        standing linked as unchecked",
      (Manifest.parse (spacedManifest plain "M.a M.b").toUTF8).toOption ==
        some #[{ plain with standing := some "unchecked", olderFormat := true }]),
    ("standing: a manifest of each format before the present one reads linked and conditional as \
        unchecked, and pilean-verify says that it is of an older format",
      let conditionalText := Manifest.render #[{ quotedEntry with standing := some "conditional" }]
      [twoStandingManifestFormat, motionManifestFormat].all fun f =>
        let read := (Manifest.parse (text.replace manifestFormat f).toUTF8).toOption
        read == some #[{ quotedEntry with standing := some "unchecked", olderFormat := true }] &&
          (Manifest.parse (conditionalText.replace manifestFormat f).toUTF8).toOption ==
            some #[{ quotedEntry with standing := some "unchecked", olderFormat := true }] &&
          (read.map (·.map recordedStanding)) == some #[" [Claimed by the build: \
            unchecked under the present rules, linked by the author: \
            \"M.\\u{ab}fig spec\\u{bb}\", \"M.\\u{ab}the \\\"fig\\\"\\u{bb}\", \"M.fig_spec\"] (an older format)"]),
    ("standing: a manifest of the present format reads partial and conditional, and \
        pilean-verify words each; one of an older format cannot carry partial, and none carries \
        unchecked",
      let entry := fun (w : String) => { quotedEntry with standing := some w }
      let round := fun (w : String) =>
        (Manifest.parse (Manifest.render #[entry w]).toUTF8).toOption == some #[entry w]
      round "partial" && round "conditional" && round "linked" &&
        recordedStanding (entry "partial") == " [Claimed by the build: partial, a partial \
          statement linked by the author: \"M.\\u{ab}fig spec\\u{bb}\", \"M.\\u{ab}the \\\"fig\\\"\\u{bb}\", \"M.fig_spec\"]" &&
        recordedStanding (entry "conditional") == " [Claimed by the build: conditional, a \
          theorem under hypotheses linked by the author: \
          \"M.\\u{ab}fig spec\\u{bb}\", \"M.\\u{ab}the \\\"fig\\\"\\u{bb}\", \"M.fig_spec\"]" &&
        (Manifest.parse ((Manifest.render #[entry "partial"]).replace manifestFormat
          twoStandingManifestFormat).toUTF8 matches .error _) &&
        (Manifest.parse (Manifest.render #[entry "unchecked"]).toUTF8 matches .error _)),
    ("standing: the earlier format's string of names is not read in the current format",
      Manifest.parse ((spacedManifest plain "M.a M.b").replace spacedManifestFormat
        manifestFormat).toUTF8 matches .error _),
    ("standing: a list of names is not read in the earlier format",
      Manifest.parse (text.replace manifestFormat spacedManifestFormat).toUTF8 matches .error _),
    ("standing: a manifest whose list of theorems repeats a name is refused",
      Manifest.parse (Manifest.render #[{ quotedEntry with
        theorems := some #["M.a", "M.a"] }]).toUTF8 matches .error _)]

/-- The standing in each format of file, a build with and without `--require-standing`, and the
lines of `pilean-verify`. -/
def ioChecks : IO (Array (String × Bool)) := do
  let root : System.FilePath := ".lake" / "pilean-test-standing"
  if ← root.pathExists then IO.FS.removeDirAll root
  let strict ← renderAll entries { requireStanding := true }
  let strictMsg := match strict with | .error e => e | .ok _ => ""
  let fine := entries.filter (!·.standing.unmarked)
  let ok ← build fine (root / "a") { requireStanding := true }
  let all ← build entries (root / "b") {}
  let manifest :=
    (Manifest.parse (← IO.FS.readBinFile (root / "a" / manifestName))).toOption.getD #[]
  let mut filesAgree := !manifest.isEmpty
  for m in manifest do
    match Source.read? (← IO.FS.readBinFile (root / "a" / m.path)) with
    | .ok s => if s.standing != m.standing || s.theorems != m.theorems || m.standing.isNone then
        filesAgree := false
    | .error _ => filesAgree := false
  let lines ← verifyDirEntries (root / "a")
  let recorded := match lines with
    | .ok vs => vs.toList.map fun ((p, v, m) : String × Verdict × Option ManifestEntry) =>
        s!"{v.text}: {p}{(m.map recordedStanding).getD ""}"
    | .error _ => []
  -- a manifest whose standing is malformed is refused as a whole
  let bad := (Manifest.render (manifest.map fun m => { m with theorems := none })).toUTF8
  let refused := (Manifest.parse bad) matches .error _
  -- a manifest in the earlier format, with `proved` and `proves`, reads its standings as unchecked
  -- (no writer of that format wrote the standing `partial`)
  let oldOnes := manifest.filter (·.standing != some "partial")
  let text := (String.fromUTF8? (Manifest.render oldOnes).toUTF8).getD ""
  let old := (((text.replace manifestFormat oldManifestFormat).replace "\"standing\":\"linked\""
    "\"standing\":\"proved\"").replace "\"theorems\":[\"" "\"proves\":\"").replace "\"]}" "\"}"
  let asUnchecked := oldOnes.map fun m =>
    let m := { m with olderFormat := true, checker := none }
    if m.standing == some "illustration" then m else { m with standing := some "unchecked" }
  let oldRead := (Manifest.parse old.toUTF8).toOption == some asUnchecked &&
    (old.splitOn "\"proved\"").length > 1
  -- the file of a linked figure without the key record: a record of an older format
  let svg ← IO.FS.readFile (root / "a" / "PILeanTest" / "Standing" / "linkedPath.svg")
  -- an older record names no checker either
  let olderSvg := (svg.replace s!" record=\"{sourceRecordFormat}\"" "").replace
    s!" checker=\"{checkerId}\"" ""
  let info := infoLines olderSvg.toUTF8
  let olderInfo := svg != olderSvg && match info with
    | .ok ls => ls.contains "standing: unchecked (recorded by the build, not checked here)" &&
        ls.back? == some olderRecordLine &&
        !ls.contains "standing: linked (recorded by the build, not checked here)"
    | .error _ => false
  let currentInfo := match infoLines svg.toUTF8 with
    | .ok ls => ls.contains "standing: linked (recorded by the build, not checked here)" &&
        ls.contains s!"record: {sourceRecordFormat}"
    | .error _ => false
  IO.FS.removeDirAll root
  return #[
    ("standing: pilean-info prints the record's format, and for a record of an older format \
        its linked standing as unchecked, then says that the format is older",
      olderInfo && currentInfo),
    ("standing: --require-standing refuses the unmarked illustration, naming it",
      (strictMsg.splitOn "unmarkedSketch is an illustration").length == 2 &&
        (strictMsg.splitOn "markedSketch is").length == 2),
    ("standing: --require-standing builds the linked and the marked figures", ok == 0),
    ("standing: without the option every figure builds", all == 0),
    ("standing: each file records the standing its manifest entry lists", filesAgree),
    ("standing: pilean-verify repeats the recorded standing on its ok lines",
      recorded.any (fun l => l.startsWith "ok: PILeanTest/Standing/linkedPath.svg [Claimed \
        by the build: linked to \"PILeanTest.Standing.linkedPath_spec\"]") &&
        recorded.any (fun l => l.startsWith "ok: PILeanTest/Standing/markedSketch.svg \
          [Claimed by the build: illustration]") &&
        recorded.any (fun l => l.startsWith "ok: PILeanTest/Standing/falsePremise.svg \
          [Claimed by the build: conditional, a theorem under hypotheses linked by the author: \
          \"PILeanTest.Standing.falsePremise_spec\"]") &&
        recorded.any (fun l => l.startsWith "ok: PILeanTest/Standing/vacuousOr.svg \
          [Claimed by the build: partial, a partial statement linked by the author: \
          \"PILeanTest.Standing.vacuousOr_spec\"]")),
    ("standing: a manifest that lists a linked figure without its theorem is refused", refused),
    ("standing: a manifest of the earlier format, with proved and proves, reads as unchecked",
      oldRead)]

end PILeanTest.Standing
