/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Name
import PILean.Text.Engine

/-!
# The parts that a LaTeX source names

A part of a formula is one symbol, a number, or a group that LaTeX makes: a base with its scripts
(`b^2`), a command with its arguments (`\frac{a}{b}`), the material between braces, or between
`\left` and `\right`. A run of terms such as `7 - 3` is no part; it becomes one with braces or with
a tag (`\htmlId{rest}{7 - 3}`, whose name is `#rest`). A formula in a text of a formula, as in
`$x \text{ if $y$ holds}$`, has no name of its own here; its parts have theirs (`y`). The typesetter
gives the parts of a formula (`TextEngine.pieces?`). `hasPart` finds them in the source alone,
without a font, by functions that the kernel evaluates, so a scene and a reference to a part are
checked before anything is drawn. The tests compare it with the typesetter.

## Method

The source is read as tokens: a control word with the letters after its backslash, a control
symbol, and every other character; spaces outside a control word are no tokens. So the `r` of
`\pi r` is a symbol, `x ^2` and `x^2` are one name, and the `a` of `\alpha` is no part. At each
token, `lengths` gives the numbers of tokens of the parts that start there. A part `src` is in the
source as often as its tokens are at such a place with such a length.

A command that is not in `takers` is a symbol without arguments. The name of a macro with
arguments is the name of the command alone (`\boxed`), as the typesetter has it.

## Main definitions

* `tokens`: the tokens of a source.
* `PartRef`, `readPart`: the name of a part, with its number.
* `countPart`, `hasPart`: how often a source has a part, and if it does.
-/

namespace PILean.Picture

/-! ### Tokens -/

/-- A token of a LaTeX source, as its bytes: a control word or a control symbol with its backslash,
or a character. -/
abbrev Token := List Nat

/-- What the reader of tokens is in: nothing, a backslash, a control word or a character of several
bytes, with the bytes so far, the last first. -/
inductive TokenRead where
  /-- Between two tokens. -/
  | plain
  /-- After a backslash. -/
  | slash
  /-- In a control word. -/
  | word (w : List Nat)
  /-- In a character of several bytes. -/
  | wide (w : List Nat)

/-- The byte as the start of a token: the token, when the byte is one, and what the reader is in
after it. -/
def startToken (b : Nat) : List Token × TokenRead :=
  if b == 32 || b == 9 || b == 10 || b == 13 then ([], .plain)
  else if b == 92 then ([], .slash)
  else if 192 ≤ b then ([], .wide [b])
  else ([[b]], .plain)

/-- The tokens of the bytes. -/
def tokensFrom : TokenRead → List Nat → List Token
  | .plain, [] => []
  | .slash, [] => [[92]]
  | .word w, [] | .wide w, [] => [w.reverse]
  | .plain, b :: bs => let (t, r) := startToken b; t ++ tokensFrom r bs
  | .slash, b :: bs =>
    if letterByte b then tokensFrom (.word [b, 92]) bs
    else if 192 ≤ b then tokensFrom (.wide [b, 92]) bs
    else [92, b] :: tokensFrom .plain bs
  | .word w, b :: bs =>
    if letterByte b then tokensFrom (.word (b :: w)) bs
    else let (t, r) := startToken b; w.reverse :: (t ++ tokensFrom r bs)
  | .wide w, b :: bs =>
    if 128 ≤ b && b < 192 then tokensFrom (.wide (b :: w)) bs
    else let (t, r) := startToken b; w.reverse :: (t ++ tokensFrom r bs)

/-- The characters that the typesetter makes of several characters of the source, each with these:
the ligatures, the quotation marks and the dashes of a text. -/
def ligatures : List (Token × List Token) :=
  [([239, 172, 128], [[102], [102]]), ([239, 172, 129], [[102], [105]]),
    ([239, 172, 130], [[102], [108]]), ([239, 172, 131], [[102], [102], [105]]),
    ([239, 172, 132], [[102], [102], [108]]), ([226, 128, 152], [[96]]),
    ([226, 128, 153], [[39]]), ([226, 128, 156], [[96], [96]]),
    ([226, 128, 157], [[39], [39]]), ([226, 128, 147], [[45], [45]]),
    ([226, 128, 148], [[45], [45], [45]])]

/-- The tokens of the bytes of a LaTeX source, without its spaces. A ligature is written as its
characters. -/
def tokensOf (bs : List Nat) : List Token :=
  (tokensFrom .plain bs).flatMap fun t =>
    if t.length == 3 then (ligatures.lookup t).getD [t] else [t]

/-- The tokens of a LaTeX source, without its spaces. -/
def tokens (s : String) : List Token := tokensOf (nameBytes s)

/-- The character that a superscript sign (`true`) or a subscript sign of Unicode raises or
lowers. -/
def scriptSign? : Token → Option (Bool × Token)
  | [194, b] => ([(185, 49), (178, 50), (179, 51)].lookup b).map fun c => (true, [c])
  | [226, 129, b] =>
    if 180 ≤ b && b ≤ 185 then some (true, [b - 128])
    else ([(176, 48), (177, 105), (186, 43), (187, 45), (188, 61), (189, 40), (190, 41),
      (191, 110)].lookup b).map fun c => (true, [c])
  | [226, 130, b] =>
    if 128 ≤ b && b ≤ 137 then some (false, [b - 80])
    else ([(138, 43), (139, 45), (140, 61), (141, 40), (142, 41), (144, 97), (145, 101), (146, 111),
      (147, 120), (149, 104), (150, 107), (151, 108), (152, 109), (153, 110), (154, 112), (155, 115),
      (156, 116)].lookup b).map fun c => (false, [c])
  | _ => none

/-- What the token `t` is for the reader of the formulas of a text; `ts` are the tokens after it. -/
def formulaMark (t : Token) (ts : List Token) : FormulaMark :=
  match t with
  | [36] => .dollar (ts.head? == some [36])
  | [92, 40] | [92, 91] => .start
  | [92, 41] | [92, 93] => .stop
  | [123] => .brace
  | [125] => .unbrace
  | _ => .other

/-- The tokens of a text with each run of superscript or subscript signs outside its formulas as a
formula, as the typesetter reads it. `place` is where the tokens start, and `run` is the kind of the
run that the tokens go on. -/
def scriptsAsTokens : (place : FormulaRead) → (run : Option Bool) → List Token → List Token
  | _, none, [] => []
  | _, some _, [] => [[125], [36]]
  | place, run, t :: ts =>
    let stop : List Token := if run.isSome then [[125], [36]] else []
    match if place != .text then none else scriptSign? t with
    | some (up, c) =>
      if run == some up then c :: scriptsAsTokens place run ts
      else stop ++ [[36], [123], [125], [if up then 94 else 95], [123], c] ++
        scriptsAsTokens place (some up) ts
    | none =>
      stop ++ t :: scriptsAsTokens (place.next (formulaMark t ts)) none ts

/-! ### Names of parts -/

/-- The number that the decimal digits give, `none` for no digit or another byte. -/
def digits? : List Nat → Option Nat → Option Nat
  | [], acc => acc
  | b :: bs, acc => if 48 ≤ b && b ≤ 57 then digits? bs (some (10 * acc.getD 0 + (b - 48))) else none

/-- The bytes of the name of a part without its number, and the number: `b^2#3` is `b^2` and 3. A
name without a number stands for every occurrence of the part. A `#` after a backslash is the
symbol `\#`. -/
def partNumber (part : List Nat) : List Nat × Option Nat :=
  let (after, before) := part.reverse.span (· != 35)
  match before with
  | _ :: before =>
    match digits? after.reverse none, before with
    | some k, b :: _ => if b == 92 then (part, none) else (before.reverse, some k)
    | _, _ => (part, none)
  | [] => (part, none)

/-- The name of a part of a text, read. -/
inductive PartRef where
  /-- The tag that the text gives a piece: `#name`. -/
  | tag (name : List Nat)
  /-- A position in the text: `@path`. -/
  | position
  /-- The occurrence `number` of the source text with these tokens, counted from 1 in reading order,
  or every occurrence. -/
  | source (ts : List Token) (number : Option Nat)
  deriving BEq, DecidableEq, Repr

/-- The name of a part, read. -/
def readPart (part : String) : PartRef :=
  match (nameBytes part).filter (· != 32), nameBytes part with
  | 64 :: _, _ => .position
  | 35 :: tag, _ => .tag tag
  | _, bs => let (name, k) := partNumber bs; .source (tokensOf name) k

/-! ### Commands -/

/-- The commands that take arguments, with their numbers and with `true` for a macro, whose name is
the name of the command alone. -/
def takers : List (String × Nat × Bool) :=
  ["acute", "grave", "ddot", "tilde", "bar", "breve", "check", "hat", "vec", "dot", "mathring",
    "widecheck", "widehat", "widetilde", "overrightarrow", "overleftarrow", "Overrightarrow",
    "overleftrightarrow", "overgroup", "overlinesegment", "overleftharpoon", "overrightharpoon",
    "textcircled", "underleftarrow", "underrightarrow", "underleftrightarrow", "undergroup",
    "underlinesegment", "utilde", "cancel", "bcancel", "xcancel", "phase", "sout", "fbox", "angl",
    "mathrm", "mathit", "mathbf", "mathnormal", "mathsfit", "mathbb", "mathcal", "mathfrak",
    "mathscr", "mathsf", "mathtt", "Bbb", "bold", "frak", "hbox", "overbrace", "underbrace",
    "overbracket", "underbracket", "url", "mathllap", "mathrlap", "mathclap", "mathord", "mathbin",
    "mathrel", "mathopen", "mathclose", "mathpunct", "mathinner", "boldsymbol", "bm", "mathop",
    "operatorname", "operatornamewithlimits", "overline", "phantom", "pmb", "reflectbox",
    "mathreflectbox", "text", "textrm", "textsf", "texttt", "textnormal", "textbf", "textmd",
    "textit", "textup", "emph", "underline", "vcenter", "vphantom", "includegraphics", "smash",
    "sqrt", "xleftarrow", "xrightarrow", "xLeftarrow", "xRightarrow", "xleftrightarrow",
    "xLeftrightarrow", "xhookleftarrow", "xhookrightarrow", "xmapsto", "xrightharpoondown",
    "xrightharpoonup", "xleftharpoondown", "xleftharpoonup", "xrightleftharpoons",
    "xleftrightharpoons", "xlongequal", "xtwoheadrightarrow", "xtwoheadleftarrow", "xtofrom",
    "xrightleftarrows", "xrightequilibrium", "xleftequilibrium", "bigl", "Bigl", "biggl", "Biggl",
    "bigr", "Bigr", "biggr", "Biggr", "bigm", "Bigm", "biggm", "Biggm", "big", "Big", "bigg",
    "Bigg", "kern", "mkern", "hskip", "mskip"].map (·, 1, false) ++
  ["textcolor", "colorbox", "cfrac", "dfrac", "frac", "tfrac", "dbinom", "binom", "tbinom", "href",
    "htmlClass", "htmlId", "htmlStyle", "htmlData", "stackrel", "overset", "underset", "raisebox",
    "rule"].map (·, 2, false) ++
  [("fcolorbox", 3, false), ("mathchoice", 4, false), ("genfrac", 6, false)] ++
  ["hphantom", "llap", "rlap", "clap", "underbar", "substack", "boxed", "dddot",
    "ddddot", "pod", "pmod", "mod", "hspace", "bra", "ket", "braket", "Bra", "Ket", "Braket", "set",
    "Set", "tag", "blue", "red", "green", "orange", "pink", "gray", "purple"].map (·, 1, true)

/-- The commands whose first arguments are names or lengths, or draw nothing, with the numbers of
these arguments. -/
def unread : List (String × Nat) :=
  ["end", "color", "textcolor", "colorbox", "htmlClass", "htmlId", "htmlStyle", "htmlData",
    "raisebox", "href", "url", "includegraphics", "hspace", "kern", "mkern", "hskip", "mskip",
    "phantom", "hphantom", "vphantom", "left", "right", "middle"].map (·, 1) ++
  ["fcolorbox", "rule"].map (·, 2)

/-- The environments that have an argument after their name. -/
def armed : List String := ["array", "darray", "subarray", "alignat", "alignat*", "alignedat"]

/-- The commands that change the rest of the group that they are in. -/
def spreading : List String :=
  ["displaystyle", "textstyle", "scriptstyle", "scriptscriptstyle", "color", "rm", "sf", "tt", "bf",
    "it", "cal", "tiny", "sixptsize", "scriptsize", "footnotesize", "small", "normalsize", "large",
    "Large", "LARGE", "huge", "Huge"]

/-- The commands between the two halves of a group. -/
def dividing : List String := ["over", "choose", "atop", "brace", "brack", "above"]

/-- The tokens that start no part: marks of the structure, and spaces. -/
def structural : List Token :=
  [[94], [95], [125], [38], [36], [126], [92, 92], [92, 32], [92, 44], [92, 33], [92, 58], [92, 59],
    [92, 62], [92, 40], [92, 41], [92, 91], [92, 93]] ++
  ["right", "end", "limits", "nolimits", "middle", "quad", "qquad", "cr"].map (92 :: nameBytes ·)

/-- True if the token is the command `name`. -/
def Token.is (t : Token) (name : String) : Bool := t == 92 :: nameBytes name

/-- True if the token is one of the commands. -/
def Token.isOneOf (t : Token) (names : List String) : Bool :=
  match t with
  | 92 :: w => names.any (nameBytes · == w)
  | _ => false

/-- What the list has for the command. -/
def Token.find? {α : Type} (t : Token) (xs : List (String × α)) : Option α :=
  match t with
  | 92 :: w => (xs.find? fun x => nameBytes x.1 == w).map (·.2)
  | _ => none

/-- True if the token is a digit. -/
def Token.isDigit : Token → Bool
  | [b] => 48 ≤ b && b ≤ 57
  | _ => false

/-- True if the token is a superscript or a subscript sign of Unicode. -/
def Token.isScript (t : Token) : Bool := (scriptSign? t).isSome

/-! ### Lengths -/

/-- True if the token opens a group. -/
def Token.opens (t : Token) : Bool := t == [123] || t.is "left" || t.is "begin"

/-- True if the token closes a group. -/
def Token.closes (t : Token) : Bool := t == [125] || t.is "right" || t.is "end"

/-- The number of tokens to the end of the `depth` groups around them and of the one that the token
before them opened, with the token that closes it. -/
def closing : (depth : Nat) → List Token → Nat
  | _, [] => 0
  | d, t :: ts =>
    if t.closes then (match d with
      | 0 => 1
      | d + 1 => closing d ts + 1)
    else closing (if t.opens then d + 1 else d) ts + 1

/-- The number of tokens to the end of the group, of the cell or of the formula that they are in. -/
def restOfGroup : (depth : Nat) → List Token → Nat
  | _, [] => 0
  | 0, t :: ts =>
    if t.closes || t == [38] || t == [36] || t == [92, 92] || t.is "cr" || t.is "middle" then 0
    else restOfGroup (if t.opens then 1 else 0) ts + 1
  | d + 1, t :: ts =>
    restOfGroup (if t.closes then d else if t.opens then d + 2 else d + 1) ts + 1

/-- The number of tokens of an argument in brackets, 0 for none. -/
def bracketed : List Token → Nat
  | [91] :: ts => ts.findIdx (· == [93]) + 2
  | _ => 0

/-- The number of tokens of the first thing of the tokens, without the scripts after it: a symbol, a
group, or a command with its arguments. `fuel` bounds the depth of commands that are arguments
without braces. -/
def atomLength : (fuel : Nat) → List Token → Nat
  | _, [] => 0
  | 0, _ => 1
  | fuel + 1, t :: ts =>
    if t == [123] then closing 0 ts + 1
    else if t.is "left" then closing 0 ts + 2
    else if t.is "begin" then
      let k := closing 0 ts
      k + 1 + closing 0 ((ts.drop k).drop 1) + 1
    else if t.isOneOf spreading then restOfGroup 0 ts + 1
    else match t.find? takers with
      | none => 1
      | some (n, _) =>
        let star := if ts.head? == some [42] then 1 else 0
        let start := star + bracketed (ts.drop star)
        1 + (List.range n).foldl (fun k _ => k + atomLength fuel (ts.drop k)) start

/-- The number of tokens of the scripts at the start of the tokens. -/
def scriptsLength : (fuel : Nat) → List Token → Nat
  | 0, _ | _, [] => 0
  | fuel + 1, t :: ts =>
    if t == [39] || t.isScript || t.is "limits" || t.is "nolimits" then
      1 + scriptsLength fuel ts
    else if t == [94] || t == [95] then
      let k := 1 + atomLength 8 ts
      k + scriptsLength fuel (ts.drop (k - 1))
    else 0

/-- The number of tokens of the number at the start of the tokens: digits, with at most one decimal
point between two of them. `point` is true after the point. -/
def numberLength (point : Bool) : List Token → Nat
  | [] => 0
  | t :: ts =>
    if t.isDigit then numberLength point ts + 1
    else if t == [46] && !point && (ts.head?.map Token.isDigit).getD false then
      numberLength true ts + 1
    else 0

/-- The numbers of tokens of the parts that start at the first of the tokens; `before` is the token
before them. -/
def lengths (before : Option Token) (ts : List Token) : List Nat :=
  match ts with
  | [] => []
  | t :: rest =>
    if structural.contains t then []
    else
      let a := atomLength 8 ts
      let s := a + scriptsLength rest.length (ts.drop a)
      let macro_ := ((t.find? takers).map (·.2)).getD false
      let own := if macro_ then [1] else [a]
      let whole := if s != a then [s] else []
      let number := if t.isDigit && !(before.any fun (b : Token) => b.isDigit || b == [46]) then
          -- a script takes the last digit away from its number
          let n := numberLength false ts
          [if scriptsLength 1 (ts.drop n) > 0 then n - 1 else n]
        else []
      -- the characters of a ligature are one symbol
      let ligature := ligatures.filterMap fun (_, l) =>
        if l.length > 1 && l.isPrefixOf ts then some l.length else none
      -- the argument of a command in brackets, as the index of a root
      let index :=
        if (before.any fun (b : Token) => (b.find? takers).isSome) && bracketed ts > 0 then
          [bracketed ts]
        else []
      let first := match before with
        | none => true
        | some b => b == [123] || b == [36] || b == [38] || b == [92, 92]
      let n := restOfGroup 0 ts
      let divided := if first && (ts.take n).any (·.isOneOf dividing) then [n] else []
      own ++ whole ++ number ++ ligature ++ index ++ divided

/-- The number of tokens after the token `t` that name no part: a name, a length or a delimiter. -/
def skipped (t : Token) (ts : List Token) : Nat :=
  if t.is "begin" then
    let k := atomLength 8 ts
    let name := (ts.take k).flatten
    if armed.any fun n => name == 123 :: nameBytes n ++ [125] then k + atomLength 8 (ts.drop k)
    else k
  else if t == [92, 92] then bracketed ts
  else match t.find? unread with
    | none => 0
    | some n => (List.range n).foldl (fun k _ => k + atomLength 8 (ts.drop k)) 0

/-- The number of places at which the tokens have the part `part`. The first `skip` tokens name no
part, and `before` is the token before the tokens. -/
def countPart (part : List Token) : (skip : Nat) → (before : Option Token) → List Token → Nat
  | _, _, [] => 0
  | skip + 1, _, t :: ts => countPart part skip (some t) ts
  | 0, before, t :: ts =>
    (if part.isPrefixOf (t :: ts) && (lengths before (t :: ts)).contains part.length then 1
      else 0) +
      countPart part (skipped t ts) (some t) ts

/-- True if a text with the LaTeX source `text` has the part `part`: the source has it as often as
its number asks for (`countPart`); or it gives a piece the tag `part`; or the part is a position
(`@…`), which is not looked for. The typesetter decides: the renderer reports a part that a text
does not have. -/
def hasPart (text part : String) : Bool :=
  match readPart part with
  | .position => true
  | .tag name => countBytes ([123] ++ name ++ [125]) ((nameBytes text).filter (· != 32)) > 0
  | .source [] _ => false
  | .source ts k =>
    let k := k.getD 1
    0 < k && k ≤ countPart ts 0 none (scriptsAsTokens .text none (tokens text))

end PILean.Picture
