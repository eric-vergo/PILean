/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeAnTeX.Backend.MathML
import Verso.Output.Html

/-!
# Formulas in the captions of a film

A caption is text, and a part of it between dollar signs is a formula, as in the text that PILean
draws (`\$` is a dollar sign). A page typesets the formula the way the rest of its document
typesets mathematics: what does that is the document's own (`Formulas`), Verso's KaTeX by default
(`Formulas.browser`). Where a formula cannot be typeset or is spoken, a page has it as words
(`formulaWords`): `x²`, `(a + b)/2`, `√(1 − x²)`.

The source of a formula is untrusted text, like the rest of a caption: it is escaped where it is
written, and the words are text.

## Main definitions

* `captionRuns?`: the texts and the formulas of a caption
* `formulaWords`: a formula as words
* `Formulas`, `Formulas.browser`, `SetFormulas`: how a document typesets formulas, and the formulas
  of one film typeset
-/

namespace PILeanVerso

open Verso.Output (Html)

/-- The parts of a caption with formulas between dollar signs, in order: true with the source of a
formula, false with a text. `\$` is a dollar sign, in a text and in a formula. A dollar sign inside
the braces of a formula belongs to it (`$x \text{ if $y$ holds}$`). `none` when a formula is not
closed or is empty. -/
def captionRuns? (caption : String) : Option (Array (Bool × String)) := Id.run do
  let mut runs : Array (Bool × String) := #[]
  let mut cur := ""
  let mut isMath := false
  let mut depth := 0
  let mut escaped := false
  for c in caption.toList do
    if escaped then
      -- the backslash belongs to what follows it, but for a dollar sign of a text
      cur := if c == '$' && !isMath then cur.push c else (cur.push '\\').push c
      escaped := false
    else if c == '\\' then escaped := true
    else if c == '$' && depth == 0 then
      if isMath && cur.trimAscii.isEmpty then return none
      if !cur.isEmpty then runs := runs.push (isMath, cur)
      cur := ""
      isMath := !isMath
    else
      cur := cur.push c
      if isMath then
        depth := if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth
  if isMath then return none
  if escaped then cur := cur.push '\\'
  return some (if cur.isEmpty then runs else runs.push (false, cur))

/-! ### A formula as words -/

/-- A MathML document as a tree: only what `LeAnTeX.Backend.mathML` writes. -/
inductive MathTree where
  /-- A text, its character references resolved. -/
  | text (s : String)
  /-- An element: its name, its attributes as written, and what is in it. -/
  | node (tag attrs : String) (kids : Array MathTree)
deriving Inhabited

/-- The character that the start of `s` after `&#x` refers to (hexadecimal digits up to `;`), with
the text after it. -/
def referred? (s : String) : Option (Char × String) := do
  let digits := (s.takeWhile (· != ';')).toString
  guard (!digits.isEmpty && digits.length ≤ 6 && digits.length < s.length)
  let n ← digits.toList.foldlM (init := 0) fun n c =>
    (("0123456789abcdef".toList.zipIdx).find? (·.1 == c.toLower)).map fun d => 16 * n + d.2
  guard (n.isValidChar)
  return (Char.ofNat n, (s.drop (digits.length + 1)).toString)

/-- The text `s` with its hexadecimal character references (`&#x338;`) resolved. LeAnTeX writes a
combining character at the start of an element in this way. -/
def withoutReferences (s : String) : String :=
  match s.splitOn "&#x" with
  | [] => ""
  | t :: ts => ts.foldl (init := t) fun out piece => match referred? piece with
    | some (c, rest) => out.push c ++ rest
    | none => out ++ "&#x" ++ piece

/-- The tree of the markup `s`, or `none` when its tags do not match. -/
def MathTree.parse? (s : String) : Option MathTree := do
  let plain := fun (t : String) =>
    (((((withoutReferences t).replace "&lt;" "<").replace "&gt;" ">").replace "&quot;" "\"").replace
      "&#39;" "'").replace "&amp;" "&"
  -- the bars of an absolute value and of a norm as the keyboard has them
  let plain := fun (t : String) => ((plain t).replace "∣" "|").replace "∥" "‖"
  let mut stack : List (String × String × Array MathTree) := [("", "", #[])]
  for piece in (s.splitOn "<").drop 1 do
    let head :: rest := piece.splitOn ">" | none
    let text := plain (">".intercalate rest)
    let more := if text.isEmpty then #[] else #[MathTree.text text]
    if head.startsWith "/" then
      match stack with
      | (tag, attrs, kids) :: (up, upAttrs, upKids) :: below =>
        if (head.drop 1).toString != tag then none
        stack := (up, upAttrs, upKids.push (.node tag attrs kids) ++ more) :: below
      | _ => none
    else
      let tag := (head.splitOn " ").headD ""
      let attrs := (head.drop tag.length).toString
      if head.endsWith "/" then
        let (up, upAttrs, upKids) :: below := stack | none
        stack := (up, upAttrs, upKids ++ more) :: below
      else stack := (tag, attrs, more) :: stack
  match stack with
  | [(_, _, kids)] => kids[0]?
  | _ => none

/-- A part of a formula as words. -/
structure Words where
  /-- The words. -/
  text : String
  /-- True if it needs no parentheses under a root, in a fraction or in a script. -/
  single : Bool := true
  /-- True for a name such as `sin`, `lim` or a sum, which stands apart from its neighbours. -/
  apart : Bool := false
  /-- True for a sign between two parts, such as `=` or `+`. -/
  between : Bool := false
deriving Inhabited

/-- The words, in parentheses unless they are one thing. -/
def Words.closed (w : Words) : String := if w.single then w.text else s!"({w.text})"

/-- The characters of `s` replaced after the table (`source`, `target`), if every one is in it and
there are at most four: a longer script is easier to read in parentheses. -/
def smallScript? (source target s : String) : Option String :=
  let table := source.toList.zip target.toList
  let cs := s.toList.filter (· != ' ')
  if cs.isEmpty || cs.length > 4 then none
  else String.ofList <$> cs.mapM fun c => (table.find? (·.1 == c)).map (·.2)

/-- The words `base` with the superscript `sup`: `x²`, `x^(k/2)`, `90°`, `f′`. -/
def Words.withSup (base sup : Words) : Words :=
  let script := if sup.text.all (· == '′') then sup.text
    else if sup.text == "∘" then "°"
    else (smallScript? "0123456789+-−=()ni" "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁻⁼⁽⁾ⁿⁱ" sup.text).getD s!"^{sup.closed}"
  { base with text := base.closed ++ script, single := true }

/-- The words `base` with the subscript `sub`: `x₁`, `r_c`, `lim_(x → 0)`. -/
def Words.withSub (base sub : Words) : Words :=
  let script := (smallScript? "0123456789+-−=()" "₀₁₂₃₄₅₆₇₈₉₊₋₋₌₍₎" sub.text).getD
    s!"_{sub.closed}"
  { base with text := base.closed ++ script, single := true }

/-- The combining character of an accent, if there is one. -/
def combiningAccent? (accent : String) : Option Char :=
  match accent with
  | "^" | "ˆ" => some '\u0302'
  | "~" | "˜" => some '\u0303'
  | "¯" | "ˉ" | "‾" => some '\u0305'
  | "→" | "⃗" => some '\u20d7'
  | "˙" => some '\u0307'
  | "¨" => some '\u0308'
  | "ˇ" => some '\u030c'
  | "˘" => some '\u0306'
  | _ => none

/-- The parts of a row one after the other: a sign between two parts has spaces around it, a sign
before a part has none, and a name stands apart from what is beside it. -/
def Words.row (parts : Array Words) : Words := Id.run do
  let parts := parts.filter (!·.text.isEmpty)
  if let #[w] := parts then return w
  let openers := "([{⟨⌊⌈"
  let mut out := ""
  -- true where a sign has a part before it; true after a name
  let mut after := false
  let mut name := false
  for w in parts do
    let c := (w.text.toList.head?).getD ' '
    let last := (w.text.toList.getLast?).getD ' '
    if w.between then
      out := out ++ (if after then s!" {w.text} " else w.text)
      after := false
      name := false
    else
      let fence := ")]},;⟩⌋⌉([".contains c
      if (name || (w.apart && after)) && !fence then out := out.push ' '
      out := out ++ w.text ++ (if w.text == "," || w.text == ";" then " " else "")
      after := !(openers.contains last) && w.text != "," && w.text != ";"
      name := w.apart
  let first := parts[0]?.map (·.text)
  let final := parts.back?.map (·.text)
  let fenced := (first == some "(" && final == some ")") || (first == some "[" && final == some "]")
  return { text := out.trimAscii.toString, single := fenced }

/-- The words of a tree, or `none` for a formula that a line of words does not say well, such as a
matrix. -/
partial def MathTree.words? : MathTree → Option Words
  | .text s => some { text := s }
  | .node tag attrs kids => do
    let content := String.join (kids.toList.map fun
      | .text s => s
      | .node .. => "")
    let row := do return Words.row (← kids.mapM MathTree.words?)
    let part := fun (i : Nat) => do MathTree.words? (← kids[i]?)
    match tag with
    | "annotation" | "mphantom" => some { text := "" }
    | "math" | "semantics" | "mrow" | "mstyle" | "mpadded" => row
    | "mspace" => some { text := " " }
    | "mn" => some { text := content }
    | "mtext" => some { text := content, single := !content.contains ' ' }
    | "mi" => some { text := content, apart := content.length > 1 && content.all Char.isAlpha }
    | "mo" =>
      -- the signs that Unicode has for what is not seen (function application and its like)
      if ["\u2061", "\u2062", "\u2063", "\u2064"].contains content then some { text := "" }
      else if attrs.contains "largeop" then some { text := content, apart := true }
      else
        let near := "()[]{}⟨⟩⌊⌋⌈⌉|‖,;.!/′…⋯∘°∀∃¬∠∞∂∇".contains ((content.toList.head?).getD ' ')
        some { text := content, between := !near && !attrs.contains "fence" }
    | "mfrac" =>
      let (a, b) := (← part 0, ← part 1)
      if attrs.contains "linethickness" then
        some { text := s!"{a.text} over {b.text}", single := false }
      else some { text := s!"{a.closed}/{b.closed}", single := false }
    | "msqrt" => return { text := s!"√{(← row).closed}" }
    | "mroot" =>
      let n ← smallScript? "0123456789n" "⁰¹²³⁴⁵⁶⁷⁸⁹ⁿ" (← part 1).text
      return { text := s!"{n}√{(← part 0).closed}" }
    | "mover" =>
      let (base, over) := (← part 0, ← part 1)
      if attrs.contains "accent" then
        let c ← combiningAccent? over.text
        guard (base.text.length == 1 || c == '\u0305')
        some { base with text := base.text.foldl (fun s x => (s.push x).push c) "" }
      else if over.text.isEmpty || over.text == "⏞" then some base
      else some (base.withSup over)
    | "munder" =>
      let (base, under) := (← part 0, ← part 1)
      guard (!attrs.contains "accentunder")
      if under.text.isEmpty || under.text == "⏟" then some base else some (base.withSub under)
    | "msup" => return (← part 0).withSup (← part 1)
    | "msub" => return (← part 0).withSub (← part 1)
    | "msubsup" | "munderover" => return ((← part 0).withSub (← part 1)).withSup (← part 2)
    | _ => none

/-- The formula `tex` as words that can be read aloud or shown where nothing typesets it: `x²`,
`(a + b)/2`, `r_c`. Its TeX source when it cannot be read, or when it is a formula that a line of
words does not say well, such as a matrix. `texPrelude` holds the definitions of macros the formula
may use. -/
def formulaWords (tex : String) (texPrelude : String := "") : String :=
  let input := if texPrelude.trimAscii.isEmpty then tex else texPrelude ++ "\n" ++ tex
  let words? := do
    let markup ← (LeAnTeX.Backend.mathML input).toOption
    MathTree.words? (← MathTree.parse? markup)
  match words? with
  | some w => if w.text.trimAscii.isEmpty then tex else w.text.trimAscii.toString
  | none => tex

/-! ### Typesetting -/

/-- How a document typesets the formulas of captions. -/
structure Formulas where
  /-- The markup of the formula `tex`, as a part of a line of text. `place` is made of characters
  an id may have, and differs for every formula of a page. -/
  set : (place tex : String) → IO Html
  /-- The formula as words. -/
  words : String → String := (formulaWords ·)
deriving Inhabited

/-- A formula that a script of the page typesets: its source in a `code` element with the attributes
`attrs`, which the script looks for, and the formula as words, shown until it is typeset and on a
page without scripts (`pilean-player.css`). -/
def browserFormula (attrs : Array (String × String)) (tex words : String) : Html :=
  .element "span" #[("class", "pilean-formula")] (.seq #[
    .element "code" attrs (.text tex),
    .element "span" #[("class", "pilean-formula-text")] (.text words)])

/-- Formulas as Verso's Manual genre writes them: typeset by the page's KaTeX. -/
def Formulas.browser : Formulas :=
  { set := fun _ tex => pure (browserFormula #[("class", "math inline")] tex (formulaWords tex)) }

/-- The formulas of one film typeset (`Film.setFormulas`), as pure functions. By default a formula
is shown as its words, for a page that typesets nothing. -/
structure SetFormulas where
  /-- The markup of the formula at a place, as in `Formulas.set`. -/
  html : (place tex : String) → Html := fun _ tex => .text (formulaWords tex)
  /-- The formula as words. -/
  words : String → String := (formulaWords ·)
deriving Inhabited

end PILeanVerso
