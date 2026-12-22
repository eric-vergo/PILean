/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Init.Data.Rat

/-!
# The size of the texts of a commutative diagram, estimated

`cdTextSize` gives the width and the height of the box of a LaTeX text from its letters and commands,
without a typesetter. The kernel computes it, so the places of the columns of a
`Diagram.CDGrid` can be computed in a proof. It is an estimate: the box that an arrow ends at in a
picture is always the measured one.

The scan knows letters, raised and lowered parts, groups, and the usual commands. It is within a few
points for the names of objects. It takes a fraction as wide as its two parts beside each other, and
does not know what a macro of the text stands for.

## Main definitions

* `cdTextWidth`, `cdTextHeight`, `cdTextSize`
-/

namespace PILean.Diagram

/-- The state of the scan of a text by `cdTextWidth`. -/
structure Impl.Scan where
  /-- The width so far, in points. -/
  width : Rat := 0
  /-- The scales of the groups that are open, the innermost one first. -/
  scales : List Rat := [1]
  /-- True after `^` or `_`, before what is raised or lowered. -/
  script : Bool := false
  /-- The letters of the command that is read, the last one first. -/
  command : Option (List Char) := none

/-- The commands that have no width of their own. -/
def Impl.widthless : List String :=
  ["mathbb", "mathcal", "mathfrak", "mathrm", "mathsf", "mathbf", "mathit", "mathscr", "mathtt",
    "operatorname", "text", "textrm", "textit", "textbf", "mathop", "mathbin", "mathrel", "left",
    "right", "big", "Big", "bigl", "bigr", "overline", "underline", "widehat", "widetilde", "hat",
    "tilde", "bar", "vec", "dot", "limits", "nolimits", "frac", "tfrac", "dfrac", "displaystyle",
    "textstyle", "scriptstyle"]

/-- The commands that are words in upright letters. -/
def Impl.words : List String :=
  ["ker", "dim", "hom", "Hom", "deg", "det", "lim", "colim", "coker", "coim", "sup", "inf", "max", "min", "gcd",
    "exp", "log", "sin", "cos", "arg", "Spec", "End", "Aut"]

/-- The commands for a symbol with room on both sides. -/
def Impl.wide : List String :=
  ["times", "otimes", "oplus", "to", "rightarrow", "circ", "cong", "simeq", "sim", "cap", "cup",
    "wedge", "vee", "subset", "subseteq", "in", "amalg", "sqcup", "rtimes", "ltimes", "setminus",
    "leq", "geq", "le", "ge", "equiv", "approx", "mapsto", "hookrightarrow", "longrightarrow"]

/-- The width in points of one character of a formula at the text size 10. -/
def Impl.charWidth (c : Char) : Rat :=
  if c.isDigit then 5
  else if c = 'M' ∨ c = 'W' then 21 / 2
  else if c = 'i' ∨ c = 'j' ∨ c = 'l' ∨ c = 't' then 4
  else if c = 'm' ∨ c = 'w' then 9
  else if c.isLower then 11 / 2
  else if c.isUpper then 15 / 2
  else if c ∈ [' ', '$', '&', '~'] then 0
  else if c ∈ ['+', '-', '=', '<', '>', '×', '⊗', '⊕', '→', '≅', '≃', '∘', '∩', '∪', '*'] then 12
  else if ('₀' ≤ c ∧ c ≤ '₎') ∨ ('⁰' ≤ c ∧ c ≤ 'ⁿ') ∨ c ∈ ['¹', '²', '³'] then 4
  else if c ∈ ['(', ')', '[', ']', '.', ',', ':', ';', '|', '!', '\'', '/', '·'] then 4
  else 7

/-- The state with the width `w` added at the scale of the group. -/
def Impl.Scan.add (s : Scan) (w : Rat) : Scan :=
  let k := s.scales.headD 1
  { s with width := s.width + w * (if s.script then k * (7 / 10) else k), script := false }

/-- The state after the command that is read. -/
def Impl.Scan.finish (s : Scan) : Scan :=
  match s.command with
  | none => s
  | some cs =>
    let s := { s with command := none }
    let name := String.ofList cs.reverse
    if name ∈ widthless then s
    else if name = "quad" then s.add 10
    else if name = "varinjlim" ∨ name = "varprojlim" then s.add 14
    else if name ∈ words then s.add (5 * name.length)
    else if name ∈ wide then s.add 12
    else s.add 7

/-- The state after the character `c`. -/
def Impl.Scan.next (s : Scan) (c : Char) : Scan :=
  let plain (s : Scan) : Scan :=
    if c = '\\' then { s with command := some [] }
    else if c = '^' ∨ c = '_' then { s with script := true }
    else if c = '{' then
      let k := s.scales.headD 1
      { s with scales := (if s.script then k * (7 / 10) else k) :: s.scales, script := false }
    else if c = '}' then { s with scales := s.scales.drop 1 }
    else s.add (charWidth c)
  match s.command with
  | none => plain s
  | some cs =>
    if c.isAlpha then { s with command := some (c :: cs) }
    -- a command of one other character is a space, a brace or a bar
    else if cs.isEmpty then { s with command := none }.add (if c = '!' then 0 else 3)
    else plain s.finish

/-- The width in points of the LaTeX text `s` at the text size 10, estimated: each letter and each
symbol has a usual width, `7/10` of it when it is raised or lowered. The parts of a fraction are
counted beside each other. -/
def cdTextWidth (s : String) : Rat := (s.toList.foldl Impl.Scan.next {}).finish.width

/-- True if the list `w` is somewhere in the list of characters. -/
def Impl.occurs (w : List Char) : List Char → Bool
  | [] => w.isEmpty
  | c :: cs => w.isPrefixOf (c :: cs) || occurs w cs

/-- The height in points of the LaTeX text `s`, estimated: 7, and more for what is raised or lowered,
for parentheses and for a fraction. -/
def cdTextHeight (s : String) : Rat :=
  let cs := s.toList
  7 + (if cs.contains '^' then 3 else 0) + (if cs.contains '_' then 2 else 0) +
    (if cs.any (['(', '[', '/', '|'].contains ·) then 3 else 0) +
    (if Impl.occurs "frac".toList cs then 6 else 0)

/-- The size in points of the node with the LaTeX text `s`, estimated, with the room of `10/3` points
that the theme leaves around a text. -/
def cdTextSize (s : String) : Rat × Rat := (cdTextWidth s + 20 / 3, cdTextHeight s + 20 / 3)

end PILean.Diagram
