/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact.RealCyc
import PILean.Topology.Basic

/-!
# Shared parts: the room of a formula, a sort, and data that is refused

A layout that is exact data cannot measure text: the text engine works in floating point. The kinds
of this folder leave room for a formula by `nameWidth`, which counts the letters. The estimate
decides distances only. It never decides what is drawn.

The drawings reduce their layouts with `withReduced` (`PILean.Topology.Basic`), so the kernel computes
a layout one time and not again for each number of the picture. Thus the check of a link of a figure
(`figure_links`, `figures%`) stays cheap. The instances of `Reduce` are here for the data of this
folder.

## Main definitions

* `nameWidth`: about the width of a formula, in eighths of a unit of 34 points.
* `TextBox`: about the box of a text, with exact tests for the room between two texts and between a
  text and a segment.
* `orderBy`: a sort that the kernel evaluates.
* `refusal`: an element that makes a problem of the picture out of data that has no picture.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-- The list with `x` before its first member that is not less than `x`. -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

/-- The list sorted by `le`; equal members keep their order. It is defined by structural recursion,
so the kernel evaluates it. -/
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
  -- the width so far, the letters of a command in reverse, and the index: 0 for none, 1 for an index
  -- of one sign or command, 2 for an index in braces
  let step := fun (st : Nat × Option (List Char) × Nat) (c : Char) =>
    let (n, cmd, index) := st
    match cmd, c.isAlpha with
    | some cs, true => (n, some (c :: cs), index)
    | some [], false => (n + if c = ',' then 0 else 1, none, index)
    | _, _ =>
      let n := endCommand n cmd
      let index := if cmd.isSome && index = 1 then 0 else index
      if c = '\\' then (n, some [], index)
      else if c = '_' || c = '^' then (n, none, 1)
      else if c = '{' then (n, none, if index = 1 then 2 else index)
      else if c = ' ' then (n, none, index)
      else if c = '}' then (n, none, 0)
      else if 0 < index then (n + 1, none, if index = 1 then 0 else index)
      else if c = ',' || c = '(' || c = ')' then (n + 1, none, 0)
      else (n + 2, none, 0)
  let (n, cmd, _) := s.toList.foldl step (0, none, 0)
  endCommand n cmd

/-! ### Room for texts -/

/-- About the box of a text: its center, and half of its width and of its height. -/
structure TextBox (K : Type) where
  /-- The center. -/
  center : K × K
  /-- Half of the width and half of the height. -/
  half : Rat × Rat
  deriving DecidableEq, Repr

/-- The absolute value. -/
def magnitude {K : Type} [Scalar K] (x : K) : K := if Scalar.pos x then x else -x

/-- Half of the width and of the height of the formula `s`, for a text of the size 10 points when
`scale` is 1. -/
def textHalf (s : String) (scale : Rat := 1) : Rat × Rat :=
  (scale * nameWidth s / 16, scale * (3 / 20))

namespace TextBox

variable {K : Type} [Scalar K]

/-- True if the two boxes are less than `gap` apart in both directions. -/
def meets (a b : TextBox K) (gap : Rat := 0) : Bool :=
  klt (magnitude (a.center.1 - b.center.1)) (Scalar.ofRat (a.half.1 + b.half.1 + gap)) &&
    klt (magnitude (a.center.2 - b.center.2)) (Scalar.ofRat (a.half.2 + b.half.2 + gap))

/-- True if the segment from `p` to `q` has a point in the box that is `gap` wider on each side.
The box and the segment have no common point exactly when one of the two axes or the line of the
segment separates them. -/
def onSegment (b : TextBox K) (p q : K × K) (gap : Rat := 0) : Bool :=
  let (h, k) : K × K := (Scalar.ofRat (b.half.1 + gap), Scalar.ofRat (b.half.2 + gap))
  let (p, q) := (vsub p b.center, vsub q b.center)
  let apart := fun (x y h : K) => (!klt x h && !klt y h) || (!klt (-x) h && !klt (-y) h)
  !(apart p.1 q.1 h || apart p.2 q.2 k ||
    !klt (magnitude (vcross p q)) (h * magnitude (q.2 - p.2) + k * magnitude (q.1 - p.1)))

/-- The vector in the direction of `u` that takes the center of a box with the half sides `half`
from a point to where the box touches the line through this point orthogonal to `u`. -/
def support (u : K × K) (half : Rat × Rat) : K × K :=
  vsmul ((Scalar.ofRat half.1 * magnitude u.1 + Scalar.ofRat half.2 * magnitude u.2) /
    vnormSq u) u

end TextBox

/-! ### Reduced layouts -/

instance : Reduce Int where
  reduce x f := match x with
    | .ofNat n => withReduced n fun n => f (.ofNat n)
    | .negSucc n => withReduced n fun n => f (.negSucc n)
  reduce_eq x f := by cases x <;> simp

/-- A formula is used as it is. -/
instance : Reduce String := ⟨fun s f => f s, fun _ _ => rfl⟩

instance : Reduce Float := ⟨fun x f => f x, fun _ _ => rfl⟩

instance {d : Nat} : Reduce (Exact.QSqrt d) where
  reduce x f := match x with
    | ⟨a, b⟩ => withReduced (a, b) fun (a, b) => f ⟨a, b⟩
  reduce_eq x f := by simp

instance {m : Nat} : Reduce (Exact.RealCyc m) where
  reduce x f := match x with
    | ⟨cs⟩ => withReduced cs fun cs => f ⟨cs⟩
  reduce_eq x f := by simp

instance {K : Type} [Reduce K] : Reduce (TextBox K) where
  reduce b f := match b with
    | ⟨c, h⟩ => withReduced (c, h) fun (c, h) => f ⟨c, h⟩
  reduce_eq b f := by simp

/-- A list that grows at its head: for each member of `xs` the entry that `step` finds from the list
so far, if there is one. The kernel reduces each entry before it goes on. -/
def growReduced {α β : Type} [Reduce β] (step : List β → α → Option β) (done : List β) :
    List α → List β
  | [] => done
  | x :: xs => match step done x with
    | some y => withReduced y fun y => growReduced step (y :: done) xs
    | none => growReduced step done xs

/-- The reduction of the entries changes no value. -/
theorem growReduced_eq {α β : Type} [Reduce β] (step : List β → α → Option β) (done : List β)
    (xs : List α) :
    growReduced step done xs = xs.foldl (fun ys x => (step ys x).toList ++ ys) done := by
  induction xs generalizing done with
  | nil => rfl
  | cons x xs ih =>
    rw [growReduced, List.foldl_cons]
    split <;> simp [*]

/-! ### Data without a picture -/

/-- An element for data that has no picture. It refers to `what`, which no element has as its name,
so the picture has a problem (`Picture.problems`) with these words and is not written. -/
def refusal {K : Type} [Scalar K] (what : String) : Elem K := node "" "" |>.pos (.anchor what)

end PILean.Algebra
