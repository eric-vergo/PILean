/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.Computability.ContextFreeGrammar
import PILean.Logic.SyntaxTree
import PILeanMathlib.Enumeration

/-!
# Parse trees of Mathlib's context-free grammars

A `ParseTree T N` is a tree with terminals of the type `T` at its leaves and nonterminals of the
type `N` at its other nodes. For a `ContextFreeGrammar` of Mathlib, `t.Parses g w` says that `t` is
a parse tree of the word `w`: its root is the initial nonterminal, each branching is a rule of `g`,
and the leaves spell `w`. It can be decided.

```
open PILean PILean.Logic

inductive Paren | l | r
deriving DecidableEq, FinEnum

instance : PILean.Diagram.PicName Paren := ⟨fun | .l => "(" | .r => ")"⟩

/-- The words of matching brackets: the rules `S → ( S ) S` and `S → ε`. -/
abbrev brackets : ContextFreeGrammar Paren where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal .l, .nonterminal (), .terminal .r, .nonterminal ()]⟩, ⟨(), []⟩}

/-- A parse tree of `()`. -/
def pair : ParseTree Paren Unit := .node () [.leaf .l, .node () [], .leaf .r, .node () []]

#check (pair.toSyntaxTree (nonterminal := fun _ => "$S$")).picture
#guard decide (pair.Parses brackets [.l, .r])
```

The grammar is an `abbrev`, so Lean sees its type of nonterminals.

## Main definitions

* `ParseTree`, `ParseTree.root`, `ParseTree.yield`: a tree, the symbol at its root and its leaves.
* `ParseTree.Follows`, `ParseTree.Parses`: each branching is a rule; the tree is a parse tree of a
  word.
* `ParseTree.toSyntaxTree`: the tree to draw.
-/

namespace PILean.Logic

open PILean.Diagram (picName PicName)

/-- A tree with terminals at its leaves and nonterminals at the other nodes. -/
inductive ParseTree (T N : Type*) where
  /-- A terminal. -/
  | leaf (a : T)
  /-- A nonterminal with the trees below it. Without a tree below it, it gives the empty word. -/
  | node (A : N) (children : List (ParseTree T N))

namespace ParseTree

variable {T N : Type*}

/-- The symbol at the root. -/
def root : ParseTree T N → Symbol T N
  | .leaf a => .terminal a
  | .node A _ => .nonterminal A

mutual

/-- The terminals at the leaves, from left to right. -/
def yield : ParseTree T N → List T
  | .leaf a => [a]
  | .node _ cs => yieldList cs

/-- The terminals at the leaves of trees beside each other. -/
def yieldList : List (ParseTree T N) → List T
  | [] => []
  | c :: cs => yield c ++ yieldList cs

end

/-! ### Trees of a grammar -/

mutual

/-- The property that each branching of the tree is a rule of the grammar. -/
def Follows (g : ContextFreeGrammar T) : ParseTree T g.NT → Prop
  | .leaf _ => True
  | .node A cs => ⟨A, cs.map root⟩ ∈ g.rules ∧ FollowsList g cs

/-- The property that each branching of the trees is a rule of the grammar. -/
def FollowsList (g : ContextFreeGrammar T) : List (ParseTree T g.NT) → Prop
  | [] => True
  | c :: cs => Follows g c ∧ FollowsList g cs

end

section Decidable

variable [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]

mutual

/-- `ParseTree.Follows` is decided by looking at each branching. -/
def decFollows : (t : ParseTree T g.NT) → Decidable (t.Follows g)
  | .leaf _ => .isTrue trivial
  | .node A cs =>
    have := decFollowsList cs
    inferInstanceAs (Decidable (⟨A, cs.map root⟩ ∈ g.rules ∧ FollowsList g cs))

/-- `ParseTree.FollowsList` is decided by looking at each branching. -/
def decFollowsList : (ts : List (ParseTree T g.NT)) → Decidable (FollowsList g ts)
  | [] => .isTrue trivial
  | c :: cs =>
    have := decFollows c
    have := decFollowsList cs
    inferInstanceAs (Decidable (Follows g c ∧ FollowsList g cs))

end

instance (t : ParseTree T g.NT) : Decidable (t.Follows g) := decFollows g t

end Decidable

/-- The property that the tree is a parse tree of the word `w`: its root is the initial nonterminal,
each branching is a rule, and `w` stands at its leaves. -/
def Parses (g : ContextFreeGrammar T) (t : ParseTree T g.NT) (w : List T) : Prop :=
  t.root = .nonterminal g.initial ∧ t.Follows g ∧ t.yield = w

instance [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] (t : ParseTree T g.NT)
    (w : List T) : Decidable (t.Parses g w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {g : ContextFreeGrammar T}

/-! ### The tree to draw -/

mutual

/-- The tree to draw: a terminal is a leaf with its name, and a nonterminal has its name over the
trees below it. The empty word `ε` is below a nonterminal without a tree. -/
def toSyntaxTree (terminal : T → String := by exact PILean.Diagram.picName)
    (nonterminal : N → String := by exact PILean.Diagram.picName) : ParseTree T N → SyntaxTree
  | .leaf a => .tree (terminal a) []
  | .node A [] => .tree (nonterminal A) [.empty]
  | .node A (c :: cs) => .tree (nonterminal A)
    (toSyntaxTree terminal nonterminal c :: toSyntaxTrees terminal nonterminal cs)

/-- The trees to draw for trees beside each other. -/
def toSyntaxTrees (terminal : T → String) (nonterminal : N → String) :
    List (ParseTree T N) → List SyntaxTree
  | [] => []
  | c :: cs => toSyntaxTree terminal nonterminal c :: toSyntaxTrees terminal nonterminal cs

end

end ParseTree

end PILean.Logic
