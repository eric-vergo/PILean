/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Logic.Basic

/-!
# Syntax trees

A `SyntaxTree` is a tree of labels, drawn from the top down. A string is a leaf, so a tree is short
to write:

```
open SyntaxTree (tree roof)

def sentence : SyntaxTree :=
  tree "S" [tree "NP" ["Ada"], tree "VP" [tree "V" ["wrote"], roof "NP" "the first program"]]
```

Labels are words, as LaTeX with the formulas between dollar signs. A `roof` is a part whose
structure is left out: a triangle over its words. `empty` is the empty word, drawn as `ε`: the tree
`tree "S" [empty]` uses the rule from `S` to nothing.

`SyntaxTree.words` is what stands at the leaves from left to right. A `Grammar` is a list of rules,
and `t.Follows G` says that each branching of the tree is one of them; it is decidable.

The nodes have the names `v`, `v-0`, `v-0-1`, …, the place in the tree, and the lines to them
`e-0`, `e-0-1`, ….

## Main definitions

* `SyntaxTree`, `SyntaxTree.words`, `SyntaxTree.elems`, `SyntaxTree.draw`, `SyntaxTree.picture`.
* `Grammar`, `SyntaxTree.Follows`.
-/

namespace PILean.Logic

open PILean.Picture PILean.Topology

/-- A tree of labels. -/
inductive SyntaxTree where
  /-- A label with the trees below it; a leaf when there is none. -/
  | tree (label : String) (children : List SyntaxTree)
  /-- A label over words whose structure is left out. -/
  | roof (label words : String)
  /-- The empty word, below a label whose rule has an empty right side. It is drawn as `ε` and adds
  no word. -/
  | empty
  deriving Repr, Inhabited

instance : Coe String SyntaxTree := ⟨fun s => .tree s []⟩

/-- A context-free grammar: its start symbol, and its rules, each a symbol with the symbols and
words that can take its place. A string that is on the left of no rule is a word. -/
structure Grammar where
  /-- The start symbol. -/
  start : String
  /-- The rules. -/
  rules : List (String × List String)
  deriving DecidableEq, Repr

namespace Grammar

/-- The property that a string is a word: it is on the left of no rule. -/
def IsWord (G : Grammar) (a : String) : Prop := ∀ r ∈ G.rules, r.1 ≠ a

instance (G : Grammar) (a : String) : Decidable (G.IsWord a) :=
  inferInstanceAs (Decidable (∀ r ∈ G.rules, _))

end Grammar

namespace SyntaxTree

/-- The label of the root. -/
def label : SyntaxTree → String
  | .tree s _ | .roof s _ => s
  | .empty => "$\\varepsilon$"

mutual

/-- The labels of the leaves from left to right. A roof has its words as one string, and the empty
word is not in the list. -/
def words : SyntaxTree → List String
  | .tree s [] => [s]
  | .tree _ (c :: cs) => words c ++ wordsList cs
  | .roof _ w => [w]
  | .empty => []

/-- The labels of the leaves of trees beside each other. -/
def wordsList : List SyntaxTree → List String
  | [] => []
  | c :: cs => words c ++ wordsList cs

end

mutual

/-- True if each branching of the tree is a rule of the grammar, each leaf is a word, and no part is
left out. The empty word stands alone below a label, for a rule with an empty right side. -/
def follows (G : Grammar) : SyntaxTree → Bool
  | .tree s [] => G.IsWord s
  | .tree s [.empty] => G.rules.contains (s, [])
  | .tree s (c :: cs) => G.rules.contains (s, (c :: cs).map label) &&
    follows G c && followsList G cs
  | .roof _ _ | .empty => false

/-- True if each branching of the trees is a rule of the grammar. -/
def followsList (G : Grammar) : List SyntaxTree → Bool
  | [] => true
  | c :: cs => follows G c && followsList G cs

end

/-- The property that each branching of the tree is a rule of the grammar, and each leaf a word. A
tree with a roof does not have it. -/
def Follows (G : Grammar) (t : SyntaxTree) : Prop := t.follows G = true

instance (G : Grammar) (t : SyntaxTree) : Decidable (t.Follows G) :=
  inferInstanceAs (Decidable (_ = true))

/-! ### The drawing -/

/-- A label of the drawing. -/
structure LabelAt where
  /-- The place in the tree, as the end of a name. -/
  place : String
  /-- The place of the parent, for a label that is not the root. -/
  parent : Option String
  /-- The level, from the root down. -/
  level : Nat
  /-- The abscissa of the middle. -/
  x : Rat
  /-- The text. -/
  text : String
  /-- Half of the width of a roof over the text, for words with a roof. -/
  roof : Option Rat := none
  deriving DecidableEq, Repr

/-- A tree that is laid out, with the middle of its root at the abscissa 0. -/
structure Layout where
  /-- The labels. -/
  labels : List LabelAt
  /-- The ends of the ink on each level. -/
  contour : Contour

/-- The layout moved to the right by `x` and down by one level. -/
def Layout.lower (L : Layout) (x : Rat) : Layout :=
  { labels := L.labels.map fun l => { l with x := l.x + x, level := l.level + 1 }
    contour := L.contour.shift x }

/-- The room between two labels of a level. -/
def gap : Rat := points 12

/-- The root `s` above the layouts `Ls` of its children. -/
def under (place : String) (parent : Option String) (s : String) (Ls : List Layout) : Layout :=
  let half := roomOf s / 2
  let (xs, all) := packed gap [] (Ls.map (·.contour))
  let mid := (xs.headD 0 + xs.getLastD 0) / 2
  let moved : List Layout := (Ls.zip xs).map fun ((L, x) : Layout × Rat) => L.lower (x - mid)
  withReduced ((-half, half) :: all.shift (-mid)) fun contour =>
    { labels := ⟨place, parent, 0, 0, s, none⟩ :: moved.flatMap (·.labels), contour }

mutual

/-- The number of the levels of a tree. -/
def depth : SyntaxTree → Nat
  | .tree _ cs => depthList cs + 1
  | .roof _ _ => 2
  | .empty => 1

/-- The greatest number of the levels of trees. -/
def depthList : List SyntaxTree → Nat
  | [] => 0
  | c :: cs => max (depth c) (depthList cs)

end

/-- The layout of one label at the place `place`, on the lowest of `bottom` levels when `bottom` is
given. -/
def leaf (place : String) (parent : Option String) (bottom : Option Nat) (s : String) : Layout :=
  let half := roomOf s / 2
  let down := (bottom.getD 1) - 1
  withReduced half fun half =>
    { labels := [⟨place, parent, down, 0, s, none⟩]
      contour := List.replicate (down + 1) (-half, half) }

mutual

/-- The layout of a tree at the place `place`. When `bottom` is the number of the levels from this
one to the lowest one, the leaves stand on the lowest level. -/
def layout (place : String) (parent : Option String) (bottom : Option Nat) : SyntaxTree → Layout
  | .tree s [] => leaf place parent bottom s
  | .empty => leaf place parent bottom (label .empty)
  | .tree s (c :: cs) => under place parent s (layoutList place (bottom.map (· - 1)) 0 (c :: cs))
  | .roof s w =>
    let half := roomOf w / 2
    let down := (bottom.getD 2) - 2
    withReduced half fun half =>
      under place parent s [{ labels := [⟨s!"{place}-0", some place, down, 0, w, some half⟩]
                              contour := List.replicate (down + 1) (-half, half) }]

/-- The layouts of the children from the number `i` on. -/
def layoutList (place : String) (bottom : Option Nat) (i : Nat) : List SyntaxTree → List Layout
  | [] => []
  | c :: cs => layout s!"{place}-{i}" (some place) bottom c :: layoutList place bottom (i + 1) cs

end

/-- The distance of two levels, in units of the picture. -/
def drop : Rat := points 30

section Draw

variable {K : Type} [Scalar K]

/-- The elements of the tree, with the middle of its root at the origin. With `level := true` all
leaves stand on one line at the bottom. -/
def elems (t : SyntaxTree) (level : Bool := false) : List (Elem K) :=
  let L := t.layout "" none (if level then some t.depth else none)
  (L.labels.map fun l => withReduced (l.x, -drop * l.level - axis) fun p =>
    node s!"v{l.place}" l.text |>.innerSep 3 |>.pos (pt p) .base) ++
  L.labels.filterMap fun l => l.parent.map fun p =>
    let up : Coord K := anchor s!"v{p}" .south
    match l.roof with
    | none => segment up (anchor s!"v{l.place}" .north) |>.width (3 / 5) |>.named s!"e{l.place}"
    | some half =>
      withReduced (l.x - half, l.x + half, -drop * l.level + points 7) fun (a, b, y) =>
        polyline [up, pt (a, y), pt (b, y), up] |>.width (3 / 5) |>.named s!"e{l.place}"

/-- The corners of the box of the drawing. -/
def box (t : SyntaxTree) : QPoint × QPoint :=
  let (a, b) := (t.layout "" none none).contour.ends
  ((a, -drop * (t.depth - 1 : Nat) - points 7), (b, points 7))

/-- The tree as an element of a picture, with 28 points to the unit. With `level := true` all leaves
stand on one line at the bottom. The line to a leaf that is high in the tree is then long, and it
can go through a label or a line of another part of the tree, so look at such a picture. -/
def draw (t : SyntaxTree) (level : Bool := false) (name : String := "") : Elem K :=
  .scope { name } (t.elems level)

end Draw

instance : ToPanel SyntaxTree Rat where
  toPanel name t := { name, body := t.elems, lo := t.box.1, hi := t.box.2 }

/-- The picture of the tree alone. With `level := true` all leaves stand on one line at the bottom,
and the line to a leaf that is high in the tree can go through a label or a line of another part of
the tree, so look at such a picture. -/
def picture (t : SyntaxTree) (level : Bool := false) (title : String := "")
    (description : String := "") : Picture Rat :=
  sheet (t.elems level) title description

end SyntaxTree

end PILean.Logic
