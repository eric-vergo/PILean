/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Text.Lettering
import Std.Data.HashMap

/-!
# The text engine interface

What a figure needs of a typesetter: the box of a text (its width, its height above the baseline
and its depth below it), the shape of the text, and, where the typesetter can fail, the reason. The
shape is given as filled outlines, as center lines to stroke, or both.

Two kinds of engine implement the interface:

* **Typesetters** with exact boxes (`TextEngine.set?`), such as LeAnTeX (`PILean.Text.TeX`, the
  default of every figure). Such an engine sets a text, or gives the reason that it cannot. Its
  box is rational, in the unit of the size of the text. It can also give the named pieces of a
  text (`TextEngine.pieces?`).
* **Estimators** without exact boxes, such as the built-in single-stroke lettering
  (`TextEngine.lettering`). The width is `measure`, the height and the depth are fractions of the
  size (`ascent`, `descent`), and the engine never fails.

An engine also says who it is (`id`, which the fingerprint of a figure drawn with it covers). It
also says whether its strings are plain text that an SVG document can keep as `text` elements
(`native`). The text of an engine whose strings are markup is always written as shapes.

## The width of a box

The width of a box can be zero or negative: a typesetter sets material that overlaps its
neighbors (`\rlap{x}`) or a space of negative width (`a\hspace{-2em}b`) at its natural width, and
the ink is then outside the box. Every reader of a width in PILean takes a negative width as zero
(`TextEngine.width`): a box is never narrower than nothing, an anchor never moves the text the
wrong way, and a division by the width never takes place with a width that is not positive.

## Main definitions

* `TextShape`: the shape of a string: outlines to fill, center lines to stroke, the stroke width.
* `TextStyle`, `TextSet`, `TextPiece`: a request to a typesetter, and its results.
* `TextEngine`: the interface. `TextEngine.width`, `TextEngine.problem?`,
  `TextEngine.warnings`: what PILean reads of an engine. `TextEngine.prepare`: the texts of a
  figure set once. `TextEngine.magnified`: the texts of a magnified drawing.
* `TextEngine.lettering`: the built-in lettering as an engine.
* `FormulaRead`: where the formulas of a LaTeX text start and end.
-/

namespace PILean

/-- Where a reader of a LaTeX text is: outside its formulas, or in one. A formula starts and ends
with `$`, with `$$`, or with `\(` and `\)` or `\[` and `\]`. A delimiter inside the braces of a
formula does not end it: it belongs to a formula in a text of the formula
(`$x \text{ if $y$ holds}$`). -/
inductive FormulaRead where
  /-- Outside the formulas. -/
  | text
  /-- Between the two dollar signs that start a displayed formula. -/
  | opening
  /-- In a formula between dollar signs, `$` or (`display`) `$$`, inside `depth` braces. -/
  | dollars (display : Bool) (depth : Nat)
  /-- In a formula between `\(` and `\)` or `\[` and `\]`, inside `depth` braces. -/
  | brackets (depth : Nat)
  /-- Between the two dollar signs that end a displayed formula. -/
  | closing
  deriving DecidableEq, Repr

/-- What a reader of the formulas of a LaTeX text sees of a token. -/
inductive FormulaMark where
  /-- A dollar sign, and if another one follows it. -/
  | dollar (twice : Bool)
  /-- `\(` or `\[`. -/
  | start
  /-- `\)` or `\]`. -/
  | stop
  /-- An opening brace. -/
  | brace
  /-- A closing brace. -/
  | unbrace
  /-- Any other token. -/
  | other

/-- What a reader sees of the character `c` of a text, which comes after an odd number of backslashes
(`escaped`) or not; `after` is the character after it. -/
def FormulaMark.ofChar (escaped : Bool) (c : Char) (after : Option Char) : FormulaMark :=
  if escaped then
    if c == '(' || c == '[' then .start else if c == ')' || c == ']' then .stop else .other
  else match c with
    | '$' => .dollar (after == some '$')
    | '{' => .brace
    | '}' => .unbrace
    | _ => .other

/-- Where the reader is after a token. -/
def FormulaRead.next : FormulaRead → FormulaMark → FormulaRead
  | .text, .dollar true => .opening
  | .text, .dollar false => .dollars false 0
  | .text, .start => .brackets 0
  | .text, _ => .text
  | .opening, _ => .dollars true 0
  | .dollars display 0, .dollar _ => if display then .closing else .text
  | .brackets 0, .stop => .text
  | .dollars display d, .brace => .dollars display (d + 1)
  | .dollars display d, .unbrace => .dollars display (d - 1)
  | .brackets d, .brace => .brackets (d + 1)
  | .brackets d, .unbrace => .brackets (d - 1)
  | .dollars display d, _ => .dollars display d
  | .brackets d, _ => .brackets d
  | .closing, _ => .text

/-- The shape of a string: filled outlines and/or center lines to stroke, with the baseline origin
at `(0, 0)` and `y` down. -/
structure TextShape where
  /-- Closed outlines to fill. -/
  fill : Outline := {}
  /-- Center lines to stroke with round caps and joins. -/
  strokes : Outline := {}
  /-- The stroke width in pixels. -/
  strokeWidth : Float := 0

/-- How a typesetter sets a text: the size of its font, bold or not, and the width of its lines.
Lengths are in one unit, which the box of the result has too (points for a picture). -/
structure TextStyle where
  /-- The size of the font (the length of one em). -/
  size : Rat
  /-- True for the bold face. -/
  bold : Bool := false
  /-- The width of the lines of a paragraph, or `none` for the natural width of the text, whose
  lines end only where the text ends them. -/
  width : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

/-- A text as a typesetter sets it, in the unit of its size: its box, its shape and the warnings
of the typesetter. -/
structure TextSet where
  /-- The width. It can be zero or negative (see the module docstring). -/
  width : Rat
  /-- The height above the baseline. -/
  height : Rat
  /-- The depth below the baseline. -/
  depth : Rat
  /-- The shape, with the baseline origin of the first line at `(0, 0)` and `y` down, made when it
  is read. -/
  shape : Thunk TextShape := Thunk.pure {}
  /-- What the typesetter warns of: an overfull line, a character that no font has. -/
  warnings : Array String := #[]

/-- A named piece of a set text: a glyph (a leaf), or a group of pieces. Lengths are in the unit
of the size of the text, with the baseline origin of the first line at `(0, 0)` and `y` down. -/
structure TextPiece where
  /-- The name of the piece, which no other piece of the text has: `#name` for a tag of the text,
  the source text of the piece (with `#k` for the `k`th of several), or `@path` for a position in
  the text. -/
  id : String
  /-- The tag that the text gave the piece, if any. -/
  tag : Option String := none
  /-- True for a group of pieces, false for a leaf. -/
  group : Bool := false
  /-- The index of the group that the piece is in. -/
  parent : Option Nat := none
  /-- The source text of the piece, if it has one. -/
  text : Option String := none
  /-- The number of the piece among the pieces with its source text, from 1 in reading order; 0
  without a source text. -/
  occurrence : Nat := 0
  /-- The box of the outline of the piece (of its leaves, for a group): left, top, right,
  bottom. -/
  box : Rat × Rat × Rat × Rat
  /-- The outline of a leaf, to fill; a group has none of its own. -/
  outline : Outline := {}

/-- A text engine: measures strings and shapes them (see the module docstring). -/
structure TextEngine where
  /-- The advance width of a string at a size in pixels. -/
  measure : String → Float → Float
  /-- The ascent as a fraction of the size. -/
  ascent : Float
  /-- The descent as a fraction of the size, positive. -/
  descent : Float
  /-- A string at a size in pixels and a weight (1 is regular), its baseline origin at `(0, 0)`
  and `y` down. -/
  shape : String → Float → Float → TextShape
  /-- The engine's identity, covered by the fingerprint of every figure drawn with it (see
  `PILean.Trust.rendererWith`). It is empty for the built-in lettering, whose code the renderer's
  identity already covers. Another engine names its code, its version and its data (fonts) here, so
  that a change to any of them changes the fingerprint. -/
  id : String := ""
  /-- True if a string is plain text that SVG can write as a `text` element in a font family. It is
  `false` for an engine whose strings are markup, whose SVG text is always shapes. -/
  native : Bool := true
  /-- For a typesetter: a string set in a style, exactly, or the reason that the engine cannot set
  it. `none` for an engine whose box is `measure`, `ascent` and `descent`. -/
  set? : Option (String → TextStyle → Except String TextSet) := none
  /-- For a typesetter that names the pieces of a text: the pieces of a string set in a style, or
  the reason that the engine cannot set it. -/
  pieces? : Option (String → TextStyle → Except String (Array TextPiece)) := none

namespace TextEngine

/-- The built-in single-stroke lettering as an engine. Small text is shaped a little heavier, so
that a stroke is never thinner than a pixel (an optical size for the single-stroke lettering). -/
def lettering : TextEngine where
  measure s size := Lettering.measure s size
  ascent := Lettering.ascent
  descent := Lettering.descent
  shape s size weight :=
    let (p, w) := Lettering.shape s size
      (max weight (if size > 0 then 1.05 / (0.078 * size) else weight))
    { strokes := p, strokeWidth := w }

/-- The weight above which a typesetter sets a string in bold. -/
def boldWeight : Float := 1.15

/-- A size in pixels as a rational number, to `1/65536` (a scaled point of a point). -/
def ratOfSize (x : Float) : Rat :=
  if !x.isFinite then 0
  else
    let y := (x * 65536).round
    let n : Int := if y < 0 then -((-y).toUInt64.toNat : Int) else (y.toUInt64.toNat : Int)
    n / 65536

/-- The style of a string at a size in pixels and a weight. -/
def styleOf (size weight : Float) : TextStyle :=
  { size := ratOfSize size, bold := weight > boldWeight }

/-- The width of a string at a size in pixels and a weight (1 is regular), as a reader of a box
takes it: for a typesetter, the width of the face that is drawn (bold above `boldWeight`); for an
estimator, its measure; and zero for a width that is negative or not a number (see the module
docstring). -/
def width (e : TextEngine) (s : String) (size : Float) (weight : Float := 1) : Float :=
  let w := match e.set? with
    | some f => if weight > boldWeight then
        match f s (styleOf size weight) with
        | .ok t => Float.ofInt t.width.num / Float.ofNat t.width.den
        | .error _ => e.measure s size
      else e.measure s size
    | none => e.measure s size
  if w.isNaN || w < 0 then 0 else w



/-- The reason that the engine cannot set the string at a size in pixels and a weight, or `none`
when it can. An estimator never fails. -/
def problem? (e : TextEngine) (s : String) (size : Float) (weight : Float := 1) :
    Option String :=
  match e.set? with
  | none => none
  | some f => match f s (styleOf size weight) with
    | .ok _ => none
    | .error m => some m

/-- What the engine warns of when it sets the string at a size in pixels and a weight. -/
def warnings (e : TextEngine) (s : String) (size : Float) (weight : Float := 1) :
    Array String :=
  match e.set? with
  | none => #[]
  | some f => match f s (styleOf size weight) with
    | .ok t => t.warnings
    | .error _ => #[]

/-- The key of a text and its style in the table of `prepare`. -/
def tableKey (s : String) (st : TextStyle) : String :=
  s!"{st.size}\x00{st.bold}\x00{st.width}\x00{s}"

/-- The engine `e` with the texts `texts` set once, in advance: a table of their results that
`set?`, `measure`, `shape`, `problem?`, `warnings` and `width` read, so that a figure that measures,
draws and checks each text several times sets it once. The pieces of a text of the table
(`pieces?`) are made when they are first read, and once. A text that is not in the table is set
by `e`. It is a value like any other (no cache of the process): the table belongs to the figure
whose texts it holds. The engine of an estimator is returned as it is.

The prepared engine gives the same results as `e` for every text, by construction (stated here,
not proved): the table holds `f s st` under `tableKey s st`, and that key determines `s` and `st`
(the size, the boldness and the width, none of whose texts holds the separator `\x00`, come
before the text), so a lookup finds `f s st` or nothing, and nothing gives `f s st` too. `measure`
and `shape` are those of `e` made from the same results. -/
def prepare (e : TextEngine) (texts : Array (String × TextStyle)) : TextEngine :=
  match e.set? with
  | none => e
  | some f =>
    let table : Std.HashMap String (Except String TextSet) :=
      texts.foldl (init := {}) fun m (s, st) =>
        let k := tableKey s st
        if m.contains k then m else m.insert k (f s st)
    let g := fun (s : String) (st : TextStyle) => (table[tableKey s st]?).getD (f s st)
    let named : Std.HashMap String (Thunk (Except String (Array TextPiece))) :=
      match e.pieces? with
      | none => {}
      | some h => texts.foldl (init := {}) fun m (s, st) =>
        m.insertIfNew (tableKey s st) (Thunk.mk fun _ => h s st)
    { e with
      set? := some g
      pieces? := e.pieces?.map fun h s st => match named[tableKey s st]? with
        | some t => t.get
        | none => h s st
      measure := fun s size => match g s (styleOf size 1) with
        | .ok t => Float.ofInt t.width.num / Float.ofNat t.width.den
        | .error _ => e.measure s size
      shape := fun s size weight => match g s (styleOf size weight) with
        | .ok t => t.shape.get
        | .error _ => e.shape s size weight }

/-- The engine `e` for a drawing magnified `k` times: a text at the size `k * size` is the text that
`e` sets at `size`, magnified. Thus the magnified drawing has the texts of the drawing itself, and a
text that `e` can set at its size is set at every magnification. -/
def magnified (e : TextEngine) (k : Nat) : TextEngine :=
  if k ≤ 1 then e
  else
    let f := k.toFloat
    let grow := fun (t : TextShape) =>
      { fill := t.fill.transform (Affine.scale f f),
        strokes := t.strokes.transform (Affine.scale f f),
        strokeWidth := f * t.strokeWidth : TextShape }
    { e with
      measure := fun s size => f * e.measure s (size / f)
      shape := fun s size weight => grow (e.shape s (size / f) weight)
      set? := e.set?.map fun set s st =>
        (set s { st with size := st.size / k, width := st.width.map (· / k) }).map fun t =>
          { t with
            width := k * t.width, height := k * t.height, depth := k * t.depth,
            shape := Thunk.mk fun _ => grow t.shape.get }
      pieces? := none }

/-- A text and what is wrong with it, for a message: the text cut to 60 characters. -/
def describe (s : String) (m : String) : String :=
  let t := if s.length > 60 then (s.take 60).toString ++ "…" else s
  s!"the text {repr t} cannot be set: {m}"

end TextEngine

end PILean
