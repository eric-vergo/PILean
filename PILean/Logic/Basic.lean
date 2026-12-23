/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Basic
import PILean.Panel.CommDiagram
import PILean.Panel.CommText

/-!
# Shared parts: the room of a text, and trees whose nodes have a width

The kinds of `PILean.Logic` are laid out in rational arithmetic, so the kernel computes every
place. A layout cannot measure a text, because the text engine works in floating point. It leaves
room by an estimate (`roomOf`), which decides distances only. One unit of a picture is 28 points,
and the function `picture` of each kind gives a picture with this unit.

A tree is packed by its contour (`Contour`): the left and the right end of its ink on each level. A
subtree goes as far to the left as the contour of the subtrees before it permits, so a deep subtree
can reach over a shallow one.

## Main definitions

* `points`, `roomOf`, `tallOf`: lengths in units of the picture.
* `joined`: two texts, one after the other.
* `Contour`, `Contour.shiftFor`, `Contour.join`, `packed`: subtrees side by side.
* `sheet`: a picture with 28 points to the unit.

## Main results

* `Contour.shiftFor_le`: a subtree that is moved by its shift is at least `gap` to the right of the
  contour on every level that both have.
-/

namespace PILean.Logic

open PILean.Picture PILean.Topology

/-! ### Lengths -/

/-- The length of `p` points in units of the picture. -/
def points (p : Rat) : Rat := p / 28

/-- The number of the spaces outside of formulas; `math` is true inside a formula. -/
def spaces : List Char → Bool → Nat
  | [], _ => 0
  | c :: cs, math =>
    if c = '$' then spaces cs !math
    else if c = ' ' && !math then spaces cs math + 1
    else spaces cs math

/-- The signs of logic that are wider than a letter, as LaTeX, with their room in points beyond that
of a letter. -/
def signs : List (List Char × Rat) :=
  [("\\land", 5), ("\\lor", 5), ("\\vdash", 6), ("\\dashv", 6), ("\\models", 6), ("\\vDash", 6),
    ("\\Rightarrow", 8), ("\\leftrightarrow", 8), ("\\Leftrightarrow", 8), ("\\longrightarrow", 9)]
    |>.map fun (s, w) => (s.toList, w)

/-- The room in points that the signs of a text take beyond that of a letter for each. -/
def signRoom : List Char → Rat
  | [] => 0
  | c :: cs =>
    (if c = '\\' then ((signs.find? fun s => s.1.isPrefixOf (c :: cs)).map (·.2)).getD 0 else 0) +
      signRoom cs

/-- About the width of the text `s` in units of the picture. The text is LaTeX with its formulas
between dollar signs. -/
def roomOf (s : String) : Rat :=
  let cs := s.toList
  points (Diagram.cdTextWidth s + 3 * spaces cs false + signRoom cs)

/-- About the height of the text `s` in units of the picture. -/
def tallOf (s : String) : Rat := points (Diagram.cdTextHeight s)

/-- The baseline of a text is so far below the middle of a letter. -/
def axis : Rat := points (13 / 5)

/-- The greatest of the numbers, and at least `least`. -/
def greatest (least : Rat) (xs : List Rat) : Rat := xs.foldl max least

/-- The text `s` and then the text `t`. When `s` ends with a formula and `t` starts with one, the
two are one formula, so no `$$` comes between them. -/
def joined (s t : String) : String :=
  match s.toList.reverse, t.toList with
  | '$' :: a, '$' :: b => String.ofList (a.reverse ++ b)
  | _, _ => s ++ t

/-- A picture with 28 points to the unit. -/
def sheet {K : Type} (elems : List (Elem K)) (title : String := "") (description : String := "") :
    Picture K :=
  { elems, unit := some 28, title, description }

/-! ### Contours -/

/-- The left and the right end of the ink of a tree on each level, from its root on. -/
abbrev Contour := List (Rat × Rat)

namespace Contour

/-- The contour moved to the right by `x`. -/
def shift (c : Contour) (x : Rat) : Contour := c.map fun (a, b) => (a + x, b + x)

/-- The least shift that puts the contour `d` at least `gap` to the right of `c` on each level that
both have, where `best` is the greatest one that was found so far. -/
def shiftFrom (gap : Rat) : Contour → Contour → Rat → Rat
  | (_, b) :: c, (a, _) :: d, best => shiftFrom gap c d (max best (b + gap - a))
  | _, _, best => best

/-- The least shift that puts the contour `d` at least `gap` to the right of `c` on each level that
both have; zero when one of them is empty. -/
def shiftFor (gap : Rat) : Contour → Contour → Rat
  | (_, b) :: c, (a, _) :: d => shiftFrom gap c d (b + gap - a)
  | _, _ => 0

/-- The contour of two trees of which `d` is on the right of `c`. -/
def join : Contour → Contour → Contour
  | (a, _) :: c, (_, b) :: d => (a, b) :: join c d
  | [], d => d
  | c, [] => c

private theorem le_shiftFrom (gap : Rat) (c d : Contour) (best : Rat) :
    best ≤ shiftFrom gap c d best := by
  induction c generalizing d best with
  | nil => simp [shiftFrom]
  | cons p c ih =>
    cases d with
    | nil => simp [shiftFrom]
    | cons q d => exact Rat.le_trans (by grind) (ih d _)

private theorem shiftFrom_le (gap : Rat) (c d : Contour) (best : Rat) (k : Nat) (p q : Rat × Rat)
    (hp : c[k]? = some p) (hq : d[k]? = some q) : p.2 + gap ≤ q.1 + shiftFrom gap c d best := by
  induction c generalizing d best k with
  | nil => simp at hp
  | cons p' c ih =>
    cases d with
    | nil => simp at hq
    | cons q' d =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
        subst hp hq
        have := le_shiftFrom gap c d (max best (p'.2 + gap - q'.1))
        simp only [shiftFrom]
        grind
      | succ k =>
        simp only [List.getElem?_cons_succ] at hp hq
        exact ih d _ k hp hq

/-- The contour `d`, moved by its shift, is at least `gap` to the right of `c` on every level that
both have. -/
theorem shiftFor_le (gap : Rat) (c d : Contour) (k : Nat) (p q : Rat × Rat)
    (hp : c[k]? = some p) (hq : d[k]? = some q) : p.2 + gap ≤ q.1 + shiftFor gap c d := by
  cases c with
  | nil => simp at hp
  | cons p' c =>
    cases d with
    | nil => simp at hq
    | cons q' d =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
        subst hp hq
        have := le_shiftFrom gap c d (p'.2 + gap - q'.1)
        simp only [shiftFor]
        grind
      | succ k => exact shiftFrom_le gap c d _ k p q hp hq

end Contour

/-- The shifts that put trees with the contours `cs` side by side, `gap` apart, and the contour of
all of them. `done` is the contour of those on the left. -/
def packed (gap : Rat) (done : Contour) : List Contour → List Rat × Contour
  | [] => ([], done)
  | c :: cs =>
    let x := Contour.shiftFor gap done c
    let (xs, all) := packed gap (done.join (c.shift x)) cs
    (x :: xs, all)

/-- The least and the greatest abscissa of a contour. -/
def Contour.ends (c : Contour) : Rat × Rat :=
  (c.foldl (fun x p => min x p.1) ((c.head?.getD (0, 0)).1),
    c.foldl (fun x p => max x p.2) ((c.head?.getD (0, 0)).2))

end PILean.Logic
