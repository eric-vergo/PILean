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
hypothesis without a mark stays open: no rule closes it, also not one with the empty string in its
list. The brackets show the mark only. A hypothesis whose mark no rule below closes has brackets and
is open. `Derivation.openHyps` lists the open ones.

## Checked derivations

A picture of a derivation says nothing about whether the rules are right. A `Checker J` is a
function of yours that decides whether a rule is applied correctly; `D.Valid check` says that this
is so at each bar, and it is decidable. `PILean.Logic.Natural` has a checker for propositional
logic.

## The picture

The bar is as wide as the conclusions above it and the conclusion below it. Subtrees are packed by
their contours, and they are farther apart when a bar would otherwise reach over a judgement of a
neighboring premise. A place in the tree is a list of numbers: `v` is the conclusion of the whole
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

/-- True if a rule that closes the marks `cs` closes the hypotheses with the mark `mark`. The empty
string is no mark, and no rule closes it. -/
def closes (cs : List String) (mark : String) : Bool := !mark.isEmpty && cs.contains mark

mutual

/-- The hypotheses that no rule closes, with their marks, from left to right. -/
def marked : Derivation J → List (String × J)
  | .assume j m => [(m, j)]
  | .omitted _ _ => []
  | .infer _ ps _ cs => (markedList ps).filter fun h => !closes cs h.1

/-- The open hypotheses of derivations beside each other. -/
def markedList : List (Derivation J) → List (String × J)
  | [] => []
  | p :: ps => marked p ++ markedList ps

end

/-- The open hypotheses: those that no rule closes. -/
def openHyps (D : Derivation J) : List J := D.marked.map (·.2)

/-- The premise of a rule that closes the marks `cs`. -/
def premise (cs : List String) (D : Derivation J) : Premise J :=
  { concl := D.concl, closed := (D.marked.filter fun h => closes cs h.1).map (·.2) }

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

/-- The contour with each judgement at least as wide as the bar over it and the name of its rule.
The judgements are on the levels 0, 2, 4, …, and the bars between them. -/
def barred : Contour → Contour
  | p :: q :: c => (min p.1 q.1, max p.2 q.2) :: q :: barred c
  | c => c

/-- True if no bar reaches over a judgement on the level below it, other than its conclusion. The
names of the rules beside the bars are not tested, and a judgement can be near the end of a bar. -/
def Layout.clear (L : Layout) : Bool :=
  L.bars.all fun b => L.texts.all fun t =>
    decide (t.level + 1 ≠ b.level) || t.name == "v" ++ b.place ||
      decide (t.x + roomOf t.text / 2 < b.x0) || decide (b.x1 < t.x - roomOf t.text / 2)

/-- The rule under the layouts `Ls` of its premises, which are packed by the contours `cs`. -/
def underBy (place rule s : String) (Ls : List Layout) (cs : List Contour) : Layout :=
  let half := roomOf s / 2
  let (xs, all) := packed gap [] cs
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

/-- The rule under the layouts `Ls` of its premises, which are packed as close as their contours
allow. With `apart`, when a bar reaches over a judgement of another premise there, the premises are
packed with room for each bar and the name of its rule beside the judgements on the level below it.
A single premise has no neighbor. -/
def under (apart : Bool) (place rule s : String) (Ls : List Layout) : Layout :=
  let L := underBy place rule s Ls (Ls.map (·.contour))
  if apart && (1 < Ls.length && !L.clear) then
    underBy place rule s Ls (Ls.map fun L => barred L.contour)
  else L

mutual

/-- The layout of a derivation at the place `place` of a tree. With `apart` no bar reaches over a
judgement of a neighboring premise; without it the premises are as close as their contours allow. -/
def layoutBy [Judgement J] (apart : Bool) (place : String) : Derivation J → Layout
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
    under apart place (ruleText r cs) (Diagram.cdText (Judgement.tex c))
      (layoutList apart place 0 ps)

/-- The layouts of the premises from the number `i` on. -/
def layoutList [Judgement J] (apart : Bool) (place : String) (i : Nat) :
    List (Derivation J) → List Layout
  | [] => []
  | p :: ps => layoutBy apart s!"{place}-{i}" p :: layoutList apart place (i + 1) ps

end

/-- The layout of a derivation at the place `place` of a tree. -/
def layout [Judgement J] (place : String) (D : Derivation J) : Layout := D.layoutBy true place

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
