/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Table

/-!
# Derivations

A `Derivation J` is a tree of judgements of the type `J`: open hypotheses at the top, and below each
bar the conclusion of a rule from the judgements above it. The judgements are strings (LaTeX) or a
type of your own with an instance of `Judgement`:

```
def modusPonens : Derivation String :=
  .infer "{\\to}E" [.assume "A \\to B", .assume "A"] "B"

def identity : Derivation String :=
  .infer "{\\to}I" [.assume "A" "1"] "A \\to A" (closes := ["1"])
```

A hypothesis with a mark is written `[A]^1`, and the rule that closes it shows the mark. A
hypothesis without a mark stays open. `Derivation.openHyps` lists the open ones.

## Checked derivations

A picture of a derivation says nothing about whether the rules are right. A `Checker J` is a
function of yours that decides whether a rule is applied correctly; `D.Valid check` says that this
is so at each bar, and the kernel decides it. `Derivation.sound` turns this into a statement about
the conclusion: a relation between hypotheses and judgements that is kept by the rules holds of the
open hypotheses and the conclusion. `PILean.Logic.Natural` has a checker for propositional logic
with the proof that it is sound.

## The picture

The bar is as wide as the conclusions above it and the conclusion below it. Subtrees are packed by
their contours. A place in the tree is a list of numbers: `v` is the conclusion of the whole
derivation, `v-0` that of its first premise, `v-0-1` that of the second premise of the first
premise.

| Part | Name |
|---|---|
| a judgement | `v`, `v-0`, … |
| the bar above it | `bar`, `bar-0`, … |
| the name of the rule | `rule`, `rule-0`, … |

The judgements, the premises of each and the names of the rules are the data; the places are a
convention.

## Main definitions

* `Judgement`, `Derivation`, `Derivation.concl`, `Derivation.openHyps`.
* `Premise`, `Checker`, `Derivation.Valid`.
* `Derivation.elems`, `Derivation.draw`, `Derivation.picture`.

## Main results

* `Derivation.sound`: what the rules keep holds of the conclusion.
-/

namespace PILean.Logic

open PILean.Picture PILean.Topology
open PILean.Algebra (refusal)

/-- A type of judgements, with the formula that is written for one. -/
class Judgement (J : Type) where
  /-- The LaTeX of a judgement, without dollar signs unless it has words. -/
  tex : J → String

/-- A string is its own formula. -/
instance : Judgement String := ⟨id⟩

/-- A derivation of a judgement. -/
inductive Derivation (J : Type) where
  /-- A hypothesis. One with a mark is closed by the rule below that has the mark in its list. -/
  | assume (j : J) (mark : String := "")
  /-- A derivation of `j` that is left out: its name, a formula, stands above dots. It is never
  valid. -/
  | omitted (name : String) (j : J)
  /-- The rule `rule` from the premises to the conclusion `concl`. The name of the rule is a
  formula, or words with the formulas between dollar signs. The rule closes the hypotheses of the
  premises whose marks are in `closes`. -/
  | infer (rule : String) (premises : List (Derivation J)) (concl : J) (closes : List String := [])
  deriving Repr, Inhabited

/-- One premise of a rule as a checker sees it: its conclusion, and the hypotheses of its derivation
that the rule closes. -/
structure Premise (J : Type) where
  /-- The conclusion of the premise. -/
  concl : J
  /-- The hypotheses that the rule closes. -/
  closed : List J
  deriving DecidableEq, Repr

/-- A function that decides whether the rule with a name can go from premises to a conclusion. -/
abbrev Checker (J : Type) := String → List (Premise J) → J → Bool

namespace Derivation

variable {J : Type}

/-- The judgement at the bottom. -/
def concl : Derivation J → J
  | .assume j _ | .omitted _ j | .infer _ _ j _ => j

mutual

/-- The hypotheses that no rule closes, with their marks, from left to right. -/
def marked : Derivation J → List (String × J)
  | .assume j m => [(m, j)]
  | .omitted _ _ => []
  | .infer _ ps _ cs => (markedList ps).filter fun h => !cs.contains h.1

/-- The open hypotheses of derivations beside each other. -/
def markedList : List (Derivation J) → List (String × J)
  | [] => []
  | p :: ps => marked p ++ markedList ps

end

/-- The open hypotheses: those that no rule closes. -/
def openHyps (D : Derivation J) : List J := D.marked.map (·.2)

/-- The premise of a rule that closes the marks `cs`. -/
def premise (cs : List String) (D : Derivation J) : Premise J :=
  { concl := D.concl, closed := (D.marked.filter fun h => cs.contains h.1).map (·.2) }

mutual

/-- True if `check` accepts each rule of the derivation, and no part of it is left out. -/
def accepted (check : Checker J) : Derivation J → Bool
  | .assume _ _ => true
  | .omitted _ _ => false
  | .infer r ps c cs => check r (ps.map (premise cs)) c && acceptedList check ps

/-- True if `check` accepts each rule of the derivations. -/
def acceptedList (check : Checker J) : List (Derivation J) → Bool
  | [] => true
  | p :: ps => accepted check p && acceptedList check ps

end

/-- The property that each rule of the derivation is applied as `check` allows it. -/
def Valid (check : Checker J) (D : Derivation J) : Prop := D.accepted check = true

instance (check : Checker J) (D : Derivation J) : Decidable (D.Valid check) :=
  inferInstanceAs (Decidable (_ = true))

/-- The property that the relation `R` between hypotheses and a judgement is kept by the rules that
`check` accepts: when `R` holds for each premise, with the hypotheses that the rule closes added,
then it holds for the conclusion. -/
def Keeps (check : Checker J) (R : List J → J → Prop) : Prop :=
  ∀ (r : String) (ps : List (Premise J)) (c : J) (Γ : List J), check r ps c = true →
    (∀ p ∈ ps, R (p.closed ++ Γ) p.concl) → R Γ c

mutual

private theorem sound_aux {check : Checker J} {R : List J → J → Prop}
    (hyp : ∀ Γ j, j ∈ Γ → R Γ j) (rule : Keeps check R) :
    (D : Derivation J) → D.accepted check = true → (Γ : List J) →
      (∀ h ∈ D.marked, h.2 ∈ Γ) → R Γ D.concl
  | .assume j m, _, Γ, h => hyp Γ j (h (m, j) (by simp [marked]))
  | .omitted _ _, h, _, _ => by simp [accepted] at h
  | .infer r ps c cs, h, Γ, hΓ => by
    simp only [accepted, Bool.and_eq_true] at h
    refine rule r _ c Γ h.1 fun p hp => ?_
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hp
    exact sound_list hyp rule ps h.2 cs Γ (fun x hx hc => hΓ x (by simp [marked, hx, hc])) D hD

private theorem sound_list {check : Checker J} {R : List J → J → Prop}
    (hyp : ∀ Γ j, j ∈ Γ → R Γ j) (rule : Keeps check R) :
    (ps : List (Derivation J)) → acceptedList check ps = true → (cs : List String) → (Γ : List J) →
      (∀ h ∈ markedList ps, ¬ h.1 ∈ cs → h.2 ∈ Γ) →
      ∀ D ∈ ps, R ((premise cs D).closed ++ Γ) D.concl
  | [], _, _, _, _, _, hD => by simp at hD
  | p :: ps, h, cs, Γ, hΓ, D, hD => by
    simp only [acceptedList, Bool.and_eq_true] at h
    simp only [markedList, List.mem_append] at hΓ
    rcases List.mem_cons.1 hD with e | hD
    · rw [e]
      refine sound_aux hyp rule p h.1 _ fun x hx => ?_
      by_cases hc : x.1 ∈ cs
      · exact List.mem_append_left _ (List.mem_map.2 ⟨x, by simp [hx, hc], rfl⟩)
      · exact List.mem_append_right _ (hΓ x (Or.inl hx) hc)
    · exact sound_list hyp rule ps h.2 cs Γ (fun x hx hc => hΓ x (Or.inr hx) hc) D hD

end

/-- A valid derivation proves its conclusion from its open hypotheses, for each relation `R` that
holds of a judgement among the hypotheses and that the rules keep. -/
theorem sound {check : Checker J} {R : List J → J → Prop} (hyp : ∀ Γ j, j ∈ Γ → R Γ j)
    (rule : Keeps check R) {D : Derivation J} (h : D.Valid check) : R D.openHyps D.concl :=
  sound_aux hyp rule D h _ fun x hx => List.mem_map.2 ⟨x, hx, rfl⟩

/-! ### The drawing -/

/-- A text of the drawing: its place in the tree, its level, its middle and its formula. Judgements
are on the even levels, and bars on the odd ones. -/
structure TextAt where
  /-- The name. -/
  name : String
  /-- The level, from the conclusion up. -/
  level : Rat
  /-- The abscissa of the middle. -/
  x : Rat
  /-- The text. -/
  text : String
  deriving DecidableEq, Repr

/-- A bar of the drawing, with the name of its rule on its right. -/
structure BarAt where
  /-- The place in the tree. -/
  place : String
  /-- The level: an odd number. -/
  level : Nat
  /-- The left end. -/
  x0 : Rat
  /-- The right end. -/
  x1 : Rat
  /-- The name of the rule, as LaTeX without dollar signs unless it has words. -/
  rule : String
  deriving DecidableEq, Repr

/-- A derivation that is laid out, with the middle of its conclusion at the abscissa 0. -/
structure Layout where
  /-- The texts. -/
  texts : List TextAt
  /-- The bars. -/
  bars : List BarAt
  /-- The ends of the ink on each level. -/
  contour : Contour
  /-- Half of the width of the conclusion. -/
  half : Rat

/-- The layout moved to the right by `x` and up by `up` levels. -/
def Layout.shift (L : Layout) (x : Rat) (up : Nat) : Layout :=
  { L with
    texts := L.texts.map fun t => { t with x := t.x + x, level := t.level + up }
    bars := L.bars.map fun b => { b with x0 := b.x0 + x, x1 := b.x1 + x, level := b.level + up }
    contour := L.contour.shift x }

/-- The room between two subtrees. -/
def gap : Rat := points 16

/-- The name of a rule with the marks that it closes. -/
def ruleText (rule : String) (closes : List String) : String :=
  if closes.isEmpty then rule
  else
    let marks := s!"^\{{",".intercalate closes}}"
    if rule.toList.contains '$' then joined rule s!"${marks}$" else rule ++ marks

/-- The text of a hypothesis: in brackets with its mark, when it has one. A judgement in words stays
in words between the brackets. -/
def hypText [Judgement J] (j : J) (mark : String) : String :=
  let s := Judgement.tex j
  if mark.isEmpty then Diagram.cdText s
  else if s.toList.contains '$' then joined (joined "$[$" s) s!"$]^\{{mark}}$"
  else s!"$[{s}]^\{{mark}}$"

/-- The layout of one text at level 0. -/
def textLayout (name s : String) : Layout :=
  let half := roomOf s / 2
  withReduced half fun half => ⟨[⟨name, 0, 0, s⟩], [], [(-half, half)], half⟩

/-- The rule under the layouts `Ls` of its premises. -/
def under (place rule s : String) (Ls : List Layout) : Layout :=
  let half := roomOf s / 2
  let (xs, all) := packed gap [] (Ls.map (·.contour))
  -- the ends of the conclusions of the premises
  let (a, b) := match xs, Ls with
    | x :: _, L :: _ =>
      (x - L.half, (xs.getLastD 0) + (Ls.getLast?.map Layout.half).getD 0)
    | _, _ => (-half, half)
  let mid := (a + b) / 2
  let w := max half ((b - a) / 2) + points 2
  let ruleRoom := if rule.isEmpty then 0 else points 3 + roomOf rule * (4 / 5)
  let moved : List Layout := (Ls.zip xs).map fun ((L, x) : Layout × Rat) => L.shift (x - mid) 2
  withReduced ((w, half), (-half, half) :: (-w, w + ruleRoom) :: all.shift (-mid))
    fun ((w, half), contour) =>
    { texts := ⟨s!"v{place}", 0, 0, s⟩ :: moved.flatMap (·.texts)
      bars := ⟨place, 1, -w, w, rule⟩ :: moved.flatMap (·.bars)
      contour, half }

mutual

/-- The layout of a derivation at the place `place` of a tree. -/
def layout [Judgement J] (place : String) : Derivation J → Layout
  | .assume j m => textLayout s!"v{place}" (hypText j m)
  | .omitted name j =>
    let s := Diagram.cdText (Judgement.tex j)
    let L := textLayout s!"v{place}" s
    let top := roomOf name / 2
    withReduced top fun top =>
    { L with
      texts := L.texts ++ [⟨s!"dots{place}", 3 / 2, 0, "$\\vdots$"⟩, ⟨s!"name{place}", 3, 0,
        Diagram.cdText name⟩]
      contour := L.contour ++ List.replicate 3 (-top, top) }
  | .infer r ps c cs =>
    under place (ruleText r cs) (Diagram.cdText (Judgement.tex c)) (layoutList place 0 ps)

/-- The layouts of the premises from the number `i` on. -/
def layoutList [Judgement J] (place : String) (i : Nat) : List (Derivation J) → List Layout
  | [] => []
  | p :: ps => layout s!"{place}-{i}" p :: layoutList place (i + 1) ps

end

/-- The distance of a judgement from the one below its bar. -/
def rise (L : Layout) : Rat := greatest (points 7) (L.texts.map fun t => tallOf t.text) + points 10

section Draw

variable {K : Type} [Scalar K]

/-- The elements of the derivation, with the middle of its conclusion at the origin. -/
def elems [Judgement J] (D : Derivation J) : List (Elem K) :=
  let L := D.layout ""
  withReduced (rise L) fun up =>
  let y := fun (level : Rat) => up * level / 2
  (L.bars.flatMap fun b =>
    let bar : Elem K := line (b.x0, y b.level) (b.x1, y b.level) |>.width (3 / 5)
      |>.named s!"bar{b.place}"
    if b.rule.isEmpty then [bar]
    else [bar, withReduced (b.x1 + points 3, y b.level - axis * (4 / 5)) fun p =>
      node s!"rule{b.place}" (Diagram.cdText b.rule) |>.textSize 8 |>.innerSep 0
        |>.pos (pt p) .baseWest]) ++
  L.texts.map fun t => withReduced (t.x, y t.level - axis) fun p =>
    node t.name t.text |>.innerSep 2 |>.pos (pt p) .base

/-- The corners of the box of the drawing. -/
def box [Judgement J] (D : Derivation J) : QPoint × QPoint :=
  let L := D.layout ""
  let (a, b) := L.contour.ends
  let up := rise L
  ((a, -up / 4), (b, up * (L.contour.length - 1 : Nat) / 2 + up / 4))

/-- The derivation as an element of a picture, with 28 points to the unit. -/
def draw [Judgement J] (D : Derivation J) (name : String := "") : Elem K := .scope { name } D.elems

end Draw

instance [Judgement J] : ToPanel (Derivation J) Rat where
  toPanel name D := { name, body := D.elems, lo := D.box.1, hi := D.box.2 }

/-- The picture of the derivation alone. -/
def picture [Judgement J] (D : Derivation J) (title : String := "") (description : String := "") :
    Picture Rat :=
  sheet D.elems title description

end Derivation

end PILean.Logic
