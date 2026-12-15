/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Text.Engine
import PILean.Exact
import PILean.Picture.Resolve

/-!
# Themes of a picture

A theme gives what a picture leaves open: the colors of the roles (`Role`), the line widths, the
dash patterns, the sizes of text, of tips and of the marks of geometry, and the named styles that
a picture does not define (`thick`, `thin`). One picture is drawn in a light and in a dark theme.

A theme is a parameter of the drawing. No theorem speaks about a theme.

A named style of a theme is not seen by the plan of a picture, which computes the boxes of the
nodes. So a style of a theme sets no field of the box of a node (`Theme.boxErrors`), and the
metrics that the plan reads come from the measure of the theme (`Theme.measure`).

## Main definitions

* `Theme`, `Theme.light`, `Theme.dark`.
* `Theme.color`, `Theme.rgba`: the color of a role and of an ink.
* `Theme.expand`: a style with the named styles of the theme put in place.
* `Theme.measure`: the measure of a theme with a text engine.
* `plainText`: a text of simple LaTeX as plain text, for a text engine whose strings are plain.
-/

namespace PILean.Picture

open PILean.Exact

/-- A theme: the colors, the lengths in points and the named styles that a picture leaves open. -/
structure Theme where
  /-- The ink of lines and text. -/
  ink : Rgba := ⟨24, 24, 27, 255⟩
  /-- The faint ink of construction lines. -/
  faint : Rgba := ⟨116, 116, 126, 255⟩
  /-- The page. -/
  page : Rgba := ⟨255, 255, 255, 255⟩
  /-- The accents. -/
  accents : Array Rgba := #[⟨0, 104, 166, 255⟩, ⟨180, 68, 0, 255⟩, ⟨0, 120, 82, 255⟩]
  /-- The colors of series. -/
  series : Array Rgba := #[⟨0, 114, 178, 255⟩, ⟨230, 159, 0, 255⟩, ⟨0, 158, 115, 255⟩,
    ⟨204, 121, 167, 255⟩, ⟨86, 180, 233, 255⟩, ⟨213, 94, 0, 255⟩]
  /-- The roles with a name. -/
  named : List (String × Rgba) := []
  /-- The line width. -/
  lineWidth : Rat := 4 / 5
  /-- The named styles. None sets a field of the box of a node. -/
  styles : List (String × StyleDelta) :=
    [("ultra thin", { width := some (1 / 10) }), ("very thin", { width := some (1 / 5) }),
     ("thin", { width := some (2 / 5) }), ("semithick", { width := some (3 / 5) }),
     ("thick", { width := some (8 / 5) }), ("very thick", { width := some (12 / 5) }),
     ("ultra thick", { width := some (16 / 5) }),
     ("every node", {}), ("every path", {}), ("every edge", {})]
  /-- The opacity of a fill that is not solid (`Paint.flat`). -/
  tint : Rat := 1 / 5
  /-- The lengths on and off of the dashes, for a line of the width one. -/
  dashes : List Rat := [3, 3]
  /-- The gap between dots. -/
  dotGap : Rat := 2
  /-- The size of text. -/
  textSize : Rat := 10
  /-- The room between a node's text and its outline. -/
  innerSep : Rat := 10 / 3
  /-- The radius of the marker of a point. -/
  dotRadius : Rat := 9 / 5
  /-- The distance of a label from its element. -/
  labelDistance : Rat := 3
  /-- The side of the square of a right angle. -/
  rightAngle : Rat := 7
  /-- The radius of the arc of an angle. -/
  angleRadius : Rat := 14
  /-- The length of the sides of a corner mark. -/
  corner : Rat := 6
  /-- The room around the drawing on the page. -/
  margin : Rat := 2
  /-- The length of a world unit when the picture gives no unit and has no width to fit. -/
  unit : Rat := 28
  deriving Inhabited

namespace Theme

/-- The light theme. -/
def light : Theme := {}

/-- The dark theme: the same picture on a dark page. -/
def dark : Theme :=
  { ink := ⟨232, 232, 236, 255⟩, faint := ⟨150, 150, 160, 255⟩, page := ⟨24, 24, 27, 255⟩,
    accents := #[⟨90, 180, 240, 255⟩, ⟨255, 150, 80, 255⟩, ⟨70, 200, 150, 255⟩],
    series := #[⟨86, 180, 233, 255⟩, ⟨240, 180, 40, 255⟩, ⟨40, 190, 150, 255⟩,
      ⟨225, 150, 195, 255⟩, ⟨130, 205, 245, 255⟩, ⟨245, 130, 50, 255⟩] }

/-- The color number `k` of a list of colors, around its end; the ink of the theme for no
color. -/
def pick (th : Theme) (cs : Array Rgba) (k : Nat) : Rgba :=
  if cs.isEmpty then th.ink else cs[k % cs.size]?.getD th.ink

/-- The color of a role. A role with a name that the theme does not have is the ink. -/
def color (th : Theme) : Role → Rgba
  | .ink => th.ink
  | .faint => th.faint
  | .page => th.page
  | .accent k => th.pick th.accents k
  | .series k => th.pick th.series k
  | .named n => (th.named.lookup n).getD th.ink

/-- The color of an ink. A mixture is linear in the sRGB values, and its fraction is kept between
zero and one. -/
def rgba (th : Theme) : Ink → Rgba
  | .role r => th.color r
  | .rgba c => c
  | .mix a b t =>
    let x := th.rgba a
    let y := th.rgba b
    let t := toFloat (if t < 0 then 0 else if t > 1 then 1 else t)
    let ch := fun (u v : UInt8) =>
      (u.toNat.toFloat + t * (v.toNat.toFloat - u.toNat.toFloat)).round.toUInt8
    ⟨ch x.r y.r, ch x.g y.g, ch x.b y.b, ch x.a y.a⟩

/-- The style with the named styles of the theme put in place. A name that the theme does not
have stays in `use`. -/
def expand (th : Theme) (d : StyleDelta) : StyleDelta := d.expand th.styles (th.styles.length + 1)

/-- True if the change of style sets a field that the box of a node is computed from. -/
def setsBox (d : StyleDelta) : Bool :=
  d.shape.isSome || d.innerSep.isSome || d.minSize.isSome || d.textSize.isSome ||
    d.textWidth.isSome

/-- The errors of the theme: each named style that sets a field of the box of a node. The plan of
a picture does not see the styles of a theme, so such a style would draw a node with a box other
than the box that the plan computed. -/
def boxErrors (th : Theme) : List String :=
  (th.styles.filter fun (_, d) => setsBox d).map fun (n, _) =>
    s!"the style {n} of the theme sets a field of the box of a node"

/-- A number as a rational with the denominator 1024, for a size from a text engine; zero for a
number that is not finite. -/
def ratOf (x : Float) : Rat :=
  if !x.isFinite then 0
  else
    let y := (x * 1024).round
    let n : Int := if y < 0 then -((-y).toUInt64.toNat : Int) else (y.toUInt64.toNat : Int)
    n / 1024

end Theme

/-- A text of simple LaTeX as plain text, for a text engine whose strings are plain text: the
signs `$`, `{` and `}` are left out, a command with a known sign becomes the sign, another
command is left out with its backslash, and one character after `_` or `^` becomes its subscript
or superscript sign where there is one. A text engine that reads LaTeX gets the text as it is. -/
def plainText (s : String) : String :=
  String.ofList (scripts (go s.toList none []))
where
  /-- The characters with `_c` and `^c` made the subscript and the superscript sign of `c`, where
  there is one; else the mark `_` or `^` is left out. -/
  scripts : List Char → List Char
    | [] => []
    | [c] => [c]
    | c :: d :: rest =>
      if c == '_' then
        ((("0123456789+-=()aeoxhklmnpst".toList.zip "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜ".toList).lookup
          d).getD d) :: scripts rest
      else if c == '^' then
        ((("0123456789+-=()ni".toList.zip "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱ".toList).lookup d).getD d) ::
          scripts rest
      else c :: scripts (d :: rest)
  /-- The characters `cs` read after `acc` (in reverse); `cmd` has the letters of the command
  that is being read, in reverse. -/
  go : List Char → Option (List Char) → List Char → List Char
    | [], none, acc => acc.reverse
    | [], some w, acc => ((sign w).reverse ++ acc).reverse
    | c :: rest, some w, acc =>
      if c.isAlpha then go rest (some (c :: w)) acc
      else if w.isEmpty then go rest none (c :: acc)
      else
        let acc := (sign w).reverse ++ acc
        if c == '\\' then go rest (some []) acc
        else if c == '$' || c == '{' || c == '}' then go rest none acc
        else go rest none (c :: acc)
    | c :: rest, none, acc =>
      if c == '\\' then go rest (some []) acc
      else if c == '$' || c == '{' || c == '}' then go rest none acc
      else go rest none (c :: acc)
  /-- The sign of a command, whose letters are given in reverse. -/
  sign (w : List Char) : List Char :=
    let signs : List (String × String) :=
      [("times", "×"), ("to", "→"), ("rightarrow", "→"), ("leftarrow", "←"), ("cdot", "·"),
       ("alpha", "α"), ("beta", "β"), ("gamma", "γ"), ("delta", "δ"), ("epsilon", "ε"),
       ("theta", "θ"), ("lambda", "λ"), ("mu", "μ"), ("pi", "π"), ("sigma", "σ"), ("phi", "φ"),
       ("omega", "ω"), ("le", "≤"), ("ge", "≥"), ("ne", "≠"), ("infty", "∞"), ("in", "∈"),
       ("otimes", "⊗"), ("oplus", "⊕"), ("circ", "∘"), ("pm", "±")]
    ((signs.lookup (String.ofList w.reverse)).getD "").toList

/-- The measure of a theme with the text engine `engine`, in points, with the node metrics of the
theme.

* A typesetter (`TextEngine.set?`, LeAnTeX by default) gives the exact box of a text at its size
  and the width of its lines, and the height of the letter `x` is the height of its box. A text
  that it cannot set has the box `0 × 0`; the drawing reports it as an error
  (`Picture.drawWith`).
* An estimator (the built-in lettering) gives the width of the text as plain text (`plainText`),
  the height and the depth as fractions of the size, and the height of a lowercase letter as `51`
  hundredths of the size; it does not break lines.

A width that the engine gives as negative is kept: the box of a node takes it as zero
(`nodeBox`). The measure is a parameter of resolution: a theorem about a picture holds for every
measure, and the measure of LeAnTeX is opaque to the kernel (`PILean.Text.TeX.set`). -/
def Theme.measure (th : Theme) (engine : TextEngine) : Measure :=
  match engine.set? with
  | some f =>
    { text s size width :=
        match f s { size := size.getD th.textSize, width } with
        | .ok t => ⟨t.width, t.height, t.depth⟩
        | .error _ => ⟨0, 0, 0⟩
      innerSep := th.innerSep
      dotRadius := th.dotRadius
      exHeight size :=
        let sz := size.getD th.textSize
        match f "x" { size := sz } with
        | .ok t => t.height
        | .error _ => sz * 51 / 100 }
  | none =>
    { text s size _ :=
        let sz := toFloat (size.getD th.textSize)
        let str := if engine.native then plainText s else s
        ⟨Theme.ratOf (engine.measure str sz), Theme.ratOf (engine.ascent * sz),
          Theme.ratOf (engine.descent * sz)⟩
      innerSep := th.innerSep
      dotRadius := th.dotRadius
      exHeight size := (size.getD th.textSize) * 51 / 100 }

end PILean.Picture
