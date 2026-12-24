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
and the leaves spell `w`. The kernel decides it.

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
example : [.l, .r] ∈ brackets.language := (show pair.Parses brackets _ by decide).mem_language
```

The grammar is an `abbrev`, so Lean sees its type of nonterminals.

## Main definitions

* `ParseTree`, `ParseTree.root`, `ParseTree.yield`: a tree, the symbol at its root and its leaves.
* `ParseTree.Follows`, `ParseTree.Parses`: each branching is a rule; the tree is a parse tree of a
  word.
* `ParseTree.toSyntaxTree`: the tree to draw.

## Main results

* `ParseTree.mem_language_iff`: a word is in `g.language` exactly when it has a parse tree.
* `ParseTree.words_toSyntaxTree`: the leaves of the tree that is drawn are the letters of the word.
* `ParseTree.toSyntaxTree_injective`: different parse trees are drawn as different trees, when the
  names of the terminals are different, and those of the nonterminals too.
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

mutual

private theorem derives_aux : (t : ParseTree T g.NT) → t.Follows g →
    g.Derives [t.root] (t.yield.map .terminal)
  | .leaf _, _ => .refl _
  | .node A cs, h => by
    refine .head ⟨_, h.1, ContextFreeRule.Rewrites.input_output⟩ ?_
    simpa only [yield] using derivesList_aux cs h.2

private theorem derivesList_aux : (ts : List (ParseTree T g.NT)) → FollowsList g ts →
    g.Derives (ts.map root) ((yieldList ts).map .terminal)
  | [], _ => .refl _
  | c :: cs, h => by
    simp only [List.map_cons, yieldList, List.map_append]
    exact ((derives_aux c h.1).append_right (cs.map root)).trans
      ((derivesList_aux cs h.2).append_left _)

end

/-- The symbol at the root of a tree of the grammar derives the word at its leaves. -/
theorem Follows.derives {t : ParseTree T g.NT} (h : t.Follows g) :
    g.Derives [t.root] (t.yield.map .terminal) := derives_aux t h

/-- A word with a parse tree is in the language of the grammar. -/
theorem Parses.mem_language {t : ParseTree T g.NT} {w : List T} (h : t.Parses g w) :
    w ∈ g.language := by
  obtain ⟨hr, hf, rfl⟩ := h
  change g.Derives _ _
  rw [← hr]
  exact hf.derives

private theorem followsList_append (ts us : List (ParseTree T g.NT)) :
    FollowsList g (ts ++ us) ↔ FollowsList g ts ∧ FollowsList g us := by
  induction ts with
  | nil => simp [FollowsList]
  | cons t ts ih => simp [FollowsList, ih, and_assoc]

private theorem yieldList_append (ts us : List (ParseTree T N)) :
    yieldList (ts ++ us) = yieldList ts ++ yieldList us := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [yieldList, ih]

private theorem exists_trees {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) :
    ∃ ts : List (ParseTree T g.NT), ts.map root = u ∧ FollowsList g ts ∧ yieldList ts = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨w.map .leaf, by simp [Function.comp_def, root], ?_, ?_⟩ <;>
      induction w with
      | nil => simp [FollowsList, yieldList]
      | cons a w ih => simp [FollowsList, yieldList, Follows, yield, ih]
  | head h _ ih =>
    obtain ⟨ts, hu, hf, hy⟩ := ih
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.1 h
    obtain ⟨ts', tq, rfl, hu', rfl⟩ := List.map_eq_append_iff.1 hu
    obtain ⟨tp, tr, rfl, rfl, ho⟩ := List.map_eq_append_iff.1 hu'
    simp only [followsList_append] at hf
    refine ⟨tp ++ [.node r.input tr] ++ tq, by simp [root], ?_, ?_⟩
    · simp only [followsList_append, FollowsList, Follows, ho]
      exact ⟨⟨hf.1.1, ⟨hr, hf.1.2⟩, trivial⟩, hf.2⟩
    · rw [← hy]
      simp [yieldList_append, yieldList, yield]

/-- **A word is in the language of a grammar exactly when it has a parse tree.** -/
theorem mem_language_iff {w : List T} :
    w ∈ g.language ↔ ∃ t : ParseTree T g.NT, t.Parses g w := by
  refine ⟨fun h => ?_, fun ⟨t, h⟩ => h.mem_language⟩
  obtain ⟨ts, hr, hf, hy⟩ := exists_trees h
  obtain ⟨t, rfl, hr⟩ := List.map_eq_singleton_iff.1 hr
  exact ⟨t, by simpa using hr, hf.1, by simpa [yieldList] using hy⟩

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

section toSyntaxTree

variable {terminal : T → String} {nonterminal : N → String}

mutual

/-- The leaves of the tree that is drawn are the names of the terminals of the word, in order. -/
theorem words_toSyntaxTree : (t : ParseTree T N) →
    (t.toSyntaxTree terminal nonterminal).words = t.yield.map terminal
  | .leaf a => by simp [toSyntaxTree, SyntaxTree.words, yield]
  | .node A [] => by
    simp [toSyntaxTree, SyntaxTree.words, SyntaxTree.wordsList, yield, yieldList]
  | .node A (c :: cs) => by
    simp only [toSyntaxTree, SyntaxTree.words, yield, yieldList, List.map_append]
    rw [words_toSyntaxTree c, words_toSyntaxTrees cs]

private theorem words_toSyntaxTrees : (ts : List (ParseTree T N)) →
    SyntaxTree.wordsList (toSyntaxTrees terminal nonterminal ts) = (yieldList ts).map terminal
  | [] => rfl
  | c :: cs => by
    simp only [toSyntaxTrees, SyntaxTree.wordsList, yieldList, List.map_append]
    rw [words_toSyntaxTree c, words_toSyntaxTrees cs]

end

private theorem toSyntaxTree_ne_empty (t : ParseTree T N) :
    t.toSyntaxTree terminal nonterminal ≠ .empty := by
  rcases t with a | ⟨A, _ | ⟨c, cs⟩⟩ <;> simp [toSyntaxTree]

mutual

private theorem toSyntaxTree_inj (ht : Function.Injective terminal)
    (hn : Function.Injective nonterminal) : (t u : ParseTree T N) →
    t.toSyntaxTree terminal nonterminal = u.toSyntaxTree terminal nonterminal → t = u
  | .leaf a, u, h => by
    rcases u with b | ⟨B, _ | ⟨d, ds⟩⟩ <;> simp only [toSyntaxTree, SyntaxTree.tree.injEq,
      reduceCtorEq, and_false, and_true] at h
    rw [ht h]
  | .node A [], u, h => by
    rcases u with b | ⟨B, _ | ⟨d, ds⟩⟩ <;> simp only [toSyntaxTree, SyntaxTree.tree.injEq,
      reduceCtorEq, and_false, and_true, List.cons.injEq] at h
    · rw [hn h]
    · exact absurd h.2.1.symm (toSyntaxTree_ne_empty d)
  | .node A (c :: cs), u, h => by
    rcases u with b | ⟨B, _ | ⟨d, ds⟩⟩ <;> simp only [toSyntaxTree, SyntaxTree.tree.injEq,
      reduceCtorEq, and_false, List.cons.injEq] at h
    · exact absurd h.2.1 (toSyntaxTree_ne_empty c)
    · rw [hn h.1, toSyntaxTree_inj ht hn c d h.2.1, toSyntaxTrees_inj ht hn cs ds h.2.2]

private theorem toSyntaxTrees_inj (ht : Function.Injective terminal)
    (hn : Function.Injective nonterminal) : (ts us : List (ParseTree T N)) →
    toSyntaxTrees terminal nonterminal ts = toSyntaxTrees terminal nonterminal us → ts = us
  | [], us, h => by
    cases us <;> simp only [toSyntaxTrees, reduceCtorEq] at h
    rfl
  | c :: cs, us, h => by
    rcases us with _ | ⟨d, ds⟩ <;> simp only [toSyntaxTrees, reduceCtorEq, List.cons.injEq] at h
    rw [toSyntaxTree_inj ht hn c d h.1, toSyntaxTrees_inj ht hn cs ds h.2]

end

/-- Different parse trees are drawn as different trees, when different terminals have different
names, and different nonterminals too. -/
theorem toSyntaxTree_injective (ht : Function.Injective terminal)
    (hn : Function.Injective nonterminal) :
    Function.Injective (toSyntaxTree terminal nonterminal : ParseTree T N → SyntaxTree) :=
  toSyntaxTree_inj ht hn

end toSyntaxTree

end ParseTree

end PILean.Logic
