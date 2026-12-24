/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The colors of code

The manual shows Lean code with a color for each kind of word: keywords, the names of definitions
and sorts, local variables, strings, numbers and comments. All other code has the color of the
text. `codeColorStyle` is the style sheet. It gives the light colors on a light page and in print,
and the dark colors when the page has `data-theme="dark"`, or when the system prefers dark and the
page does not have `data-theme="light"`. The lines of a `lakefile.toml` and of a shell
(`PILeanManual.CodeText`) have the same colors.

Each color has a contrast of at least 4.5 to 1 with each background that code has on a page
(`lowContrasts`), which `lake test` checks. A comment in a hover has the color of the text, because
a comment has a smaller contrast there.

## Main definitions

* `CodePalette`, `lightCode`, `darkCode`: the colors and the backgrounds of a theme.
* `contrast?`: the contrast of two colors, as the Web Content Accessibility Guidelines define it.
* `codeColorStyle`: the style sheet.
-/

namespace PILeanManual

/-- The colors of code in one theme, as `#rrggbb`. -/
structure CodePalette where
  /-- Keywords, in bold. -/
  keyword : String
  /-- The names of definitions, and sorts. -/
  const : String
  /-- Local variables. -/
  var : String
  /-- Strings and characters. -/
  string : String
  /-- Numbers. -/
  number : String
  /-- Comments and doc comments, in italics. -/
  comment : String
  /-- All other code. -/
  other : String
  /-- The background of code under which Lean has a warning, while the pointer is on it. -/
  warningHover : String
  /-- The background of code with an error, while the pointer is on it. -/
  errorHover : String
  /-- The other backgrounds that code has: the page, a panel, the page of a figure, a word under the
  pointer and code with a message under the pointer. -/
  backgrounds : List String
  /-- The background of a hover. -/
  tooltip : String

/-- The colors on a light page and in print. -/
def lightCode : CodePalette where
  keyword := "#1a49b8"
  const := "#0f6b63"
  var := "#7b3f98"
  string := "#a5480f"
  number := "#8a5a00"
  comment := "#5b6b78"
  other := "#152e42"
  warningHover := "#fff3cd"
  errorHover := "#fbe4e6"
  backgrounds := ["#ffffff", "#edf3fb", "#f6f7f9", "#eeeeee"]
  tooltip := "#e5e5e5"

/-- The colors on a dark page. -/
def darkCode : CodePalette where
  keyword := "#8fb4ff"
  const := "#6fd0c4"
  var := "#d3a6ea"
  string := "#f0a878"
  number := "#e2c074"
  comment := "#9aa9b5"
  other := "#dfe7ee"
  warningHover := "#4a390e"
  errorHover := "#5a2020"
  backgrounds := ["#131d2a", "#1d3046", "#1f2228", "#343a45"]
  tooltip := "#2a2e36"

/-- The relative luminance of a color `#rrggbb`; `none` for any other text. -/
def luminance? (color : String) : Option Float := do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let ['#', a, b, c, d, e, f] := color.toList | none
  let channel (x y : Char) : Option Float := do
    let v := (16 * (← digit x) + (← digit y)).toFloat / 255
    return if v ≤ 0.04045 then v / 12.92 else ((v + 0.055) / 1.055).pow 2.4
  return 0.2126 * (← channel a b) + 0.7152 * (← channel c d) + 0.0722 * (← channel e f)

/-- The contrast of two colors, from 1 to 21; `none` if one is not of the form `#rrggbb`. -/
def contrast? (a b : String) : Option Float := do
  let x ← luminance? a
  let y ← luminance? b
  return (max x y + 0.05) / (min x y + 0.05)

/-- The least contrast of code with its background. -/
def leastContrast : Float := 4.5

/-- The colors of `p` with a contrast below `leastContrast`, each with its background. -/
def CodePalette.lowContrasts (p : CodePalette) : List (String × String) :=
  let words := [p.keyword, p.const, p.var, p.string, p.number, p.other]
  let pairs := p.backgrounds.flatMap (fun b => (p.comment :: words).map (·, b)) ++
    [p.warningHover, p.errorHover, p.tooltip].flatMap fun b => words.map (·, b)
  pairs.filter fun (c, b) => !(contrast? c b).any (· ≥ leastContrast)

/-- The custom properties of a theme. -/
def CodePalette.properties (p : CodePalette) : String :=
  "    ".intercalate <| "" :: [
    s!"--verso-code-color: {p.other};\n",
    s!"--verso-code-keyword-color: {p.keyword};\n",
    s!"--verso-code-const-color: {p.const};\n",
    s!"--verso-code-var-color: {p.var};\n",
    s!"--manual-code-string-color: {p.string};\n",
    s!"--manual-code-number-color: {p.number};\n",
    s!"--manual-code-comment-color: {p.comment};\n",
    s!"--verso-code-warning-hover-bg-color: {p.warningHover};\n",
    s!"--verso-code-error-hover-bg-color: {p.errorHover};\n"]

/-- The rules that use the colors of a theme. `.hl.lean` is Lean code, and `.manual-text` is a block
of `PILeanManual.CodeText`. -/
private def codeRules : String := r#"
main .manual-text { color: var(--verso-code-color); }
.hl.lean .sort, main .manual-text .const { color: var(--verso-code-const-color); }
main .manual-text .keyword { color: var(--verso-code-keyword-color); font-weight: bold; }
main .manual-text .var { color: var(--verso-code-var-color); }
.hl.lean .literal:is(.string, .char), main .manual-text .string {
  color: var(--manual-code-string-color);
}
.hl.lean .literal.number, main .manual-text .number { color: var(--manual-code-number-color); }
.hl.lean:is(.block, .inline) :is(.comment, .doc-comment), main .manual-text .comment {
  color: var(--manual-code-comment-color);
  font-style: italic;
}
.tippy-box .hl.lean :is(.comment, .doc-comment) { color: var(--verso-code-color); }
main section > pre > .manual-text { font-family: var(--verso-code-font-family); }
"#

/-- The style sheet of the colors of code. -/
def codeColorStyle : String :=
  "\nhtml:root {\n" ++ lightCode.properties ++ "}\n" ++
  "@media screen {\n  html:root[data-theme=\"dark\"] {\n" ++ darkCode.properties ++ "  }\n}\n" ++
  "@media screen and (prefers-color-scheme: dark) {\n" ++
  "  html:root:not([data-theme=\"light\"]) {\n" ++ darkCode.properties ++ "  }\n}\n" ++ codeRules

end PILeanManual
