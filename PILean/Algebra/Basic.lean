/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Shared parts: the width of a formula, and a sort

A layout that is exact data cannot measure text: the text engine works in floating point. The kinds of
this folder leave room for a formula by `nameWidth`, which counts the letters. The estimate decides
distances only. It never decides what is drawn.

## Main definitions

* `nameWidth`: about the width of a formula, in eighths of a unit of 34 points.
* `orderBy`: a sort that the kernel evaluates.
-/

namespace PILean.Algebra

/-- The list with `x` before its first member that is not less than `x`. -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

/-- The list sorted by `le`; equal members keep their order. It is defined by structural recursion, so
the kernel evaluates it. -/
def orderBy {α : Type} (le : α → α → Bool) (xs : List α) : List α := xs.foldr (insertBy le) []

/-- The commands without a width of their own: fonts, accents and delimiters that grow. -/
def zeroWidth : List String :=
  ["mathbb", "mathrm", "mathbf", "mathcal", "mathfrak", "mathsf", "tilde", "hat", "bar", "overline",
    "left", "right", "operatorname", "text"]

/-- About the width of the formula `s` in eighths of a unit: 2 for a letter, 1 for a sign of
punctuation or a sign in an index, 3 for a command that is a wide letter or a sign. -/
def nameWidth (s : String) : Nat :=
  let endCommand := fun (n : Nat) (cmd : Option (List Char)) => match cmd with
    | none => n
    | some cs =>
      let c := String.ofList cs.reverse
      if zeroWidth.contains c then n
      else if ["otimes", "oplus", "times", "to", "sqrt"].contains c then n + 3 else n + 2
  -- the width so far, the letters of a command in reverse, and if an index is open
  let step := fun (st : Nat × Option (List Char) × Bool) (c : Char) =>
    let (n, cmd, small) := st
    if c = '\\' then (endCommand n cmd, some [], small)
    else match cmd, c.isAlpha with
      | some cs, true => (n, some (c :: cs), small)
      | some [], false => (n + if c = ',' then 0 else 1, none, small)
      | _, _ =>
        let n := endCommand n cmd
        if c = '_' || c = '^' then (n, none, true)
        else if c = '{' || c = ' ' then (n, none, small)
        else if c = '}' then (n, none, false)
        else if small || c = ',' || c = '(' || c = ')' then (n + 1, none, small)
        else (n + 2, none, false)
  let (n, cmd, _) := s.toList.foldl step (0, none, false)
  endCommand n cmd

end PILean.Algebra
