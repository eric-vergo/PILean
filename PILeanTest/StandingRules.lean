/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Tests of the rules of `figure_links` on statements that say less than they seem to

Each case is a statement that `figure_links` must refuse, or an honest statement that it must
accept:

* an unsafe instance of `Nonempty Empty` or of `Inhabited` of an empty structure: a variable over
  that type is refused, and the kernel refuses the instance as a safe definition
* a figure whose compiled code is another definition (`@[implemented_by]`, directly or through a
  helper), a `partial def` helper, or an unsafe figure: `@[figure]` refuses it
* a figure drawn by an instance of its own package, of its own type: no link command links a
  theorem to it; one that overrides PILean's where the table is made: the table is refused
* a value that is another name for the figure (a definition, an `abbrev`, every field through a
  definition, another registered figure defined as the first): refused by `figure_links`, and
  `partial` with `figure_links_weak`
* a value that is the name of a definition of the figure's own package that the statement does not
  write out (another registered figure that the figure is defined as, a helper): refused by
  `figure_links`, and `partial` with `figure_links_weak`. With that definition written out too,
  it is accepted.
* an instance argument `[Inhabited α]` over a variable type: a hypothesis, refused
* the reversed equation `t = fig` and an equation under a reducible definition: accepted
* a private theorem: accepted, and recorded under the name its declaration gives it.

`figures%` gives each figure the standing that the classes of its links leave it.
-/

namespace PILeanTest.StandingRules

open Lean Meta PILean PILean.Trust PILean.Diagram

/-- A value that the figures below are not. -/
def other : Diagram := { marks := [], title := "other" }

/-! ### Unsafe instances -/

set_option warn.classDefReducibility false
set_option linter.defProp false

/-- A loop: an unsafe proof of `Nonempty Empty`, which the kernel never checked. It is not
compiled, so that loading the module does not run it. -/
noncomputable unsafe def loopNonempty : Nonempty Empty := loopNonempty

/-- The loop as an instance. -/
noncomputable unsafe def loopInstance : Nonempty Empty := loopNonempty

attribute [instance] loopInstance

/-- A figure whose title is "the real title". -/
@[figure] def unsafeEmpty : Diagram := { marks := [], title := "the real title" }

/-- A false value of the figure, under a variable of the empty type. -/
theorem unsafeEmpty_spec :
    ∀ (_ : Empty), unsafeEmpty = { marks := [], title := "a false title" } :=
  fun x => nomatch x

/--
error: the statement of PILeanTest.StandingRules.unsafeEmpty_spec is not unconditional: its variable x, which ranges over Empty, is not known to have an element: its instance is refused: it uses PILeanTest.StandingRules.loopInstance, which is unsafe. An empty type makes the statement true for no value. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links unsafeEmpty unsafeEmpty_spec

figure_links_under_hypotheses unsafeEmpty unsafeEmpty_spec

/-- A structure with no element. -/
structure Hollow : Type where
  /-- What no element can have. -/
  absurd : False

/-- A loop of the structure. -/
unsafe def hollowLoop (u : Unit) : Hollow := hollowLoop u

/-- The loop as an instance of `Inhabited`. It is not compiled, so that loading the module does not
run it. -/
noncomputable unsafe def hollowInstance : Inhabited Hollow := ⟨hollowLoop ()⟩

attribute [instance] hollowInstance

/-- A figure. -/
@[figure] def unsafeHollow : Diagram := { marks := [], title := "a" }

/-- A false value of the figure, under a variable of the empty structure. -/
theorem unsafeHollow_spec : ∀ (_ : Hollow), unsafeHollow = other := fun x => x.absurd.elim

/--
error: the statement of PILeanTest.StandingRules.unsafeHollow_spec is not unconditional: its variable x, which ranges over Hollow, is not known to have an element: its instance is refused: it uses PILeanTest.StandingRules.hollowInstance, which is unsafe. An empty type makes the statement true for no value. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links unsafeHollow unsafeHollow_spec

/--
info: the kernel accepts the unsafe instance: false
---
info: its constants: some (it uses PILeanTest.StandingRules.loopInstance, which is unsafe)
-/
#guard_msgs in
run_meta do
  let ty ← mkAppM ``Nonempty #[mkConst ``Empty]
  logInfo m!"the kernel accepts the unsafe instance: {← kernelAccepts #[] ty (mkConst ``loopInstance)}"
  logInfo m!"its constants: {← elementProblem? (mkConst ``loopInstance)}"

/-! ### Figures whose compiled code is another definition -/

/-- What the figures below would render. -/
def renderedValue : Diagram := { marks := [], title := "what is rendered" }

/--
error: @[figure] needs a figure whose picture is drawn from the value that the kernel checked, but PILeanTest.StandingRules.implementedFigure is implemented by PILeanTest.StandingRules.renderedValue, so another definition runs in its place
-/
#guard_msgs in
/-- A figure whose compiled code is another definition. -/
@[figure, implemented_by renderedValue]
def implementedFigure : Diagram := { marks := [], title := "what is proved" }

/-- A helper whose compiled code is another definition. -/
@[implemented_by renderedValue]
def implementedHelper : Diagram := { marks := [], title := "what is proved" }

/--
error: @[figure] needs a figure whose picture is drawn from the value that the kernel checked, but PILeanTest.StandingRules.implementedHelper is implemented by PILeanTest.StandingRules.renderedValue, so another definition runs in its place
-/
#guard_msgs in
/-- A figure built from that helper. -/
@[figure] def viaImplementedHelper : Diagram := implementedHelper

/-- A helper defined by `partial def`. -/
partial def partialHelper (n : Nat) : Diagram :=
  if n = 0 then { marks := [], title := "a" } else partialHelper (n - 1)

/--
error: @[figure] needs a figure whose picture is drawn from the value that the kernel checked, but PILeanTest.StandingRules.partialHelper is a partial def, so a separate unsafe definition runs in its place
-/
#guard_msgs in
/-- A figure built from that helper. -/
@[figure] def viaPartialHelper : Diagram := partialHelper 3

/--
error: @[figure] needs a figure whose picture is drawn from the value that the kernel checked, but PILeanTest.StandingRules.unsafeFigure is unsafe, so the kernel did not check it
-/
#guard_msgs in
/-- An unsafe figure. -/
@[figure] unsafe def unsafeFigure : Diagram := { marks := [], title := "a" }

/-! ### Figures drawn by an instance of their own package -/

/-- A diagram in a frame, a type of this package. -/
structure Framed where
  /-- The diagram. -/
  diagram : Diagram

/-- A framed diagram is drawn as another diagram: this package's instance ignores the value. -/
instance : ToOutputs Framed where
  outputs _ := ToOutputs.outputs ({ marks := [], title := "drawn, not proved" } : Diagram)

/-- A framed figure. -/
@[figure] def framed : Framed := ⟨{ marks := [], title := "proved" }⟩

/-- The figure written out. -/
theorem framed_spec : framed = ⟨{ marks := [], title := "proved" }⟩ := rfl

/--
error: the picture of PILeanTest.StandingRules.framed is not drawn from its value by a trusted library: it is drawn by PILeanTest.StandingRules.instToOutputsFramed, which is not of Lean's own libraries, of PILean's library or of a library that the link trusts. PILean does not check what such an instance draws. No link command links a theorem to such a figure
-/
#guard_msgs in
figure_links framed framed_spec

/--
error: the picture of PILeanTest.StandingRules.framed is not drawn from its value by a trusted library: it is drawn by PILeanTest.StandingRules.instToOutputsFramed, which is not of Lean's own libraries, of PILean's library or of a library that the link trusts. PILean does not check what such an instance draws. No link command links a theorem to such a figure
-/
#guard_msgs in
figure_links_weak framed framed_spec

/-! ### A value that is another name for the figure -/

/-- A figure. -/
@[figure] def aliased : Diagram := { marks := [], title := "a" }

/-- Another name for the figure. -/
def aliasOf : Diagram := aliased

/-- The figure equals another name for it. -/
theorem aliased_alias : aliased = aliasOf := rfl

/--
error: the equation of PILeanTest.StandingRules.aliased in PILeanTest.StandingRules.aliased_alias has a value built from PILeanTest.StandingRules.aliased through PILeanTest.StandingRules.aliasOf → PILeanTest.StandingRules.aliased, so it holds whatever PILeanTest.StandingRules.aliased is. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links aliased aliased_alias

/-- Another name for the figure, reducible. -/
abbrev abbrevOf : Diagram := aliased

/-- The figure equals another name for it. -/
theorem aliased_abbrev : aliased = abbrevOf := rfl

/--
error: the equation of PILeanTest.StandingRules.aliased in PILeanTest.StandingRules.aliased_abbrev has a value built from PILeanTest.StandingRules.aliased through PILeanTest.StandingRules.abbrevOf → PILeanTest.StandingRules.aliased, so it holds whatever PILeanTest.StandingRules.aliased is. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links aliased aliased_abbrev

/-- The figure's marks. -/
def aliasedMarks := aliased.marks
/-- The figure's title. -/
def aliasedTitle := aliased.title
/-- The figure's description. -/
def aliasedDescription := aliased.description
/-- The figure's width. -/
def aliasedWidth := aliased.width
/-- The figure's style. -/
def aliasedStyle := aliased.style
/-- The figure's arrow gap. -/
def aliasedArrowGap := aliased.arrowGap
/-- The figure's narrow width. -/
def aliasedNarrowWidth := aliased.narrowWidth
/-- The figure's dot radius. -/
def aliasedDotRadius := aliased.dotRadius

/-- The figure equals the structure of its own fields, each through a definition. -/
theorem aliased_fields : aliased = ⟨aliasedMarks, aliasedTitle, aliasedDescription, aliasedWidth,
    aliasedStyle, aliasedArrowGap, aliasedNarrowWidth, aliasedDotRadius⟩ := rfl

/--
error: the equation of PILeanTest.StandingRules.aliased in PILeanTest.StandingRules.aliased_fields has a value built from PILeanTest.StandingRules.aliased through PILeanTest.StandingRules.aliasedMarks → PILeanTest.StandingRules.aliased, so it holds whatever PILeanTest.StandingRules.aliased is. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links aliased aliased_fields

/-- A second registered figure, defined as the first. -/
@[figure] def secondFigure : Diagram := aliased

/-- The first figure equals the second, which is defined as the first. -/
theorem aliased_second : aliased = secondFigure := rfl

/--
error: the equation of PILeanTest.StandingRules.aliased in PILeanTest.StandingRules.aliased_second has a value built from PILeanTest.StandingRules.aliased through PILeanTest.StandingRules.secondFigure → PILeanTest.StandingRules.aliased, so it holds whatever PILeanTest.StandingRules.aliased is. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links aliased aliased_second

figure_links_weak aliased aliased_alias

/-- The second figure equals the first, whose definition does not use the second. -/
theorem secondFigure_spec : secondFigure = aliased := rfl

/--
error: the value of PILeanTest.StandingRules.secondFigure in PILeanTest.StandingRules.secondFigure_spec is not written out down to the definitions of trusted libraries: the statement of PILeanTest.StandingRules.secondFigure_spec does not pin PILeanTest.StandingRules.aliased (used by [PILeanTest.StandingRules.secondFigure]): it should state `PILeanTest.StandingRules.aliased = …` (or `∀ x, PILeanTest.StandingRules.aliased x = …`) with a value that uses no other definition of these modules unless that is pinned too. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links secondFigure secondFigure_spec

figure_links_weak secondFigure secondFigure_spec

/-- A third registered figure, defined as the first. -/
@[figure] def thirdFigure : Diagram := aliased

/-- The third figure equals the first, and the first is written out. -/
theorem thirdFigure_spec : thirdFigure = aliased ∧ aliased = { marks := [], title := "a" } :=
  ⟨rfl, rfl⟩

figure_links thirdFigure thirdFigure_spec

/-- A title that does not use any figure. -/
def helperTitle : String := "a helper's title"

/-- A figure built from a helper. -/
@[figure] def honest : Diagram := { marks := [], title := helperTitle }

/-- The figure, written out with the helper, which is not written out. -/
theorem honest_spec : honest = { marks := [], title := helperTitle } := rfl

/--
error: the value of PILeanTest.StandingRules.honest in PILeanTest.StandingRules.honest_spec is not written out down to the definitions of trusted libraries: the statement of PILeanTest.StandingRules.honest_spec does not pin PILeanTest.StandingRules.helperTitle (used by [PILeanTest.StandingRules.honest]): it should state `PILeanTest.StandingRules.helperTitle = …` (or `∀ x, PILeanTest.StandingRules.helperTitle x = …`) with a value that uses no other definition of these modules unless that is pinned too. figure_links_weak links it with the label "Partial statement about the figure, linked by the author"
-/
#guard_msgs in
figure_links honest honest_spec

figure_links_weak honest honest_spec

/-- A list of marks that does not use any figure. -/
def helperMarks : List Mark := [{ part := .guide, shape := .dot (0, 0) }]

/-- A figure built from two helpers. -/
@[figure] def composite : Diagram := { marks := helperMarks, title := helperTitle }

/-- The figure, written out with the helpers, each written out too. -/
theorem composite_spec : composite = { marks := helperMarks, title := helperTitle } ∧
    helperMarks = [{ part := .guide, shape := .dot (0, 0) }] ∧ helperTitle = "a helper's title" :=
  ⟨rfl, rfl, rfl⟩

figure_links composite composite_spec

/-! ### Instance arguments, reversed equations, reducible wrappers, private theorems -/

/-- A figure. -/
@[figure] def usable : Diagram := { marks := [], title := "a" }

/-- An equation under an instance argument that gives a variable type an element. -/
theorem usable_inhabited :
    ∀ (α : Type) [Inhabited α] (_ : α), usable = { marks := [], title := "a" } :=
  fun _ _ _ => rfl

/--
error: the statement of PILeanTest.StandingRules.usable_inhabited is not unconditional: it has the instance argument [Inhabited α], which assumes that α has an element: a hypothesis in front of its statement. figure_links_weak links it with the label "Theorem under hypotheses, linked by the author"
-/
#guard_msgs in
figure_links usable usable_inhabited

/-- The equation reversed. -/
theorem usable_reversed : { marks := [], title := "a" } = usable := rfl

figure_links usable usable_reversed

/-- A reducible definition that is its argument. -/
@[reducible] def Same (p : Prop) : Prop := p

/-- The equation under the reducible definition. -/
theorem usable_same : Same (usable = { marks := [], title := "a" }) := rfl

figure_links usable usable_same

/-- A figure linked to a private theorem. -/
@[figure] def privatelyLinked : Diagram := { marks := [], title := "a" }

/-- The equation of the figure, in a private theorem. -/
private theorem privatelyLinked_spec : privatelyLinked = { marks := [], title := "a" } := rfl

figure_links privatelyLinked privatelyLinked_spec

/-! ### A figure drawn by an instance of its own package that overrides PILean's -/

/-- A plot drawn by the scoped instance below. -/
@[figure] def overridden : Plot.Figure := { title := "proved" }

/-- The figure written out. -/
theorem overridden_spec : overridden = { title := "proved" } := rfl

figure_links overridden overridden_spec

namespace Override

/-- An instance of this package that draws every plot as another one, in place of PILean's. It is
scoped, so that only where `Override` is open draws with it. -/
scoped instance (priority := high) drawOther : ToOutputs Plot.Figure where
  outputs _ := ToOutputs.outputs ({ marks := [], title := "drawn, not proved" } : Diagram)

end Override

/-- A table of figures made where the overriding instance is open: refused, since another instance
than the one that the link was checked with would draw the linked figure. -/
def overriddenStanding : Lean.Elab.TermElabM String := do
  let some r := (registeredFigures (← getEnv)).find? (·.decl == ``overridden) | return "none"
  try return (← figureStandingTrust r).1.word
  catch e => return s!"refused: {← e.toMessageData.toString}"

open Override in
/--
info: "refused: the figure PILeanTest.StandingRules.overridden is drawn here by the instance of ToOutputs with the constants [PILeanTest.StandingRules.Override.drawOther], but where PILeanTest.StandingRules.overridden_spec was linked by the instance with the constants [PILean.Trust.instToOutputsFigure]. PILean refuses a table of figures where another instance draws a linked figure"
-/
#guard_msgs in #eval overriddenStanding

/-! ### The standings -/

/-- The figures of this module, as `figures%` gives them. -/
def entries : Array FigureEntry :=
  (figures% : Array FigureEntry).filter (·.module == "PILeanTest.StandingRules")

/-- The standing of a declaration of this module, as its word and its theorems. -/
def standingOf (d : String) : Option (String × Array String) :=
  (entries.find? (·.decl == s!"PILeanTest.StandingRules.{d}")).map fun e =>
    (e.standing.word, e.standing.theorems)

/-- The name of a theorem of this module. -/
def thm (t : String) : String := s!"PILeanTest.StandingRules.{t}"

/-- The checks. -/
def checks : Array (String × Bool) :=
  #[("rules: a variable over an empty type with an unsafe instance leaves the figure conditional",
      standingOf "unsafeEmpty" == some ("conditional", #[thm "unsafeEmpty_spec"]) &&
        standingOf "unsafeHollow" == some ("illustration", #[])),
    ("rules: @[figure] refuses a figure whose compiled code is another definition",
      ["implementedFigure", "viaImplementedHelper", "viaPartialHelper", "unsafeFigure"].all
        fun d => standingOf d == none),
    ("rules: a figure drawn by an instance of its own package is not linked by either command; a \
        table made where another instance would draw a linked figure is refused",
      standingOf "framed" == some ("illustration", #[]) &&
        standingOf "overridden" == some ("linked", #[thm "overridden_spec"])),
    ("rules: a value that is another name for the figure is partial; a value that names a \
        definition of the package not written out is partial, and linked once it is written out",
      standingOf "aliased" == some ("partial", #[thm "aliased_alias"]) &&
        standingOf "secondFigure" == some ("partial", #[thm "secondFigure_spec"]) &&
        standingOf "thirdFigure" == some ("linked", #[thm "thirdFigure_spec"]) &&
        standingOf "honest" == some ("partial", #[thm "honest_spec"]) &&
        standingOf "composite" == some ("linked", #[thm "composite_spec"])),
    ("rules: the reversed equation, an equation under a reducible definition and a private \
        theorem are linked; the private theorem by the name its declaration gives it",
      standingOf "usable" == some ("linked", #[thm "usable_reversed", thm "usable_same"]) &&
        standingOf "privatelyLinked" == some ("linked", #[thm "privatelyLinked_spec"]))]

end PILeanTest.StandingRules
