/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Marks
import PILean.Picture.Theme

/-!
# What can hide a mark, or add one

A picture with exact marks can still be drawn so that an exact mark is not seen, or so that a
thing is seen that no mark has. Each such route is data of the picture: a feature of a style, of a
scope, of a text, or of the picture itself. `Picture.hidden` lists every use of such a feature that
the rules below find, with the place and the route. The trust package refuses a theorem of the
class `linked` for a picture with one (`PILean.Trust.unconditionalProblem?`), and the kernel
computes the list (`(Picture.hidden pic).isEmpty = true`), so the rule depends on no compiled code.

The rules judge what is drawn: the color of an ink as the light and the dark theme give it, with
the page and every opacity on the way to it; the size that the transformations of the scopes give a
mark; the place of every location of a mark in the view; the commands of every text. They are
conservative: a feature is refused where it can hide or add something, also when in this picture
it does not. The thresholds are named below; a picture that needs more is an illustration, or its
theorem is linked with `figure_links_weak`.

The routes, and what is refused:

1. `clip`: every clip of a scope.
2. `clipOut`: every inverse clip.
3. `opacity`: an opacity of a line, a fill or a text below `minOpacity`, where the opacity is the
   product of the opacities of the scopes around the mark, the mark's `opacity` and its
   `strokeOpacity`, `fillOpacity` or `textOpacity`; a scope whose opacity is below `minOpacity`.
4. `pageInk`: an ink that differs too little from the page. The contrast of an ink is the
   difference of the luma (`(299 r + 587 g + 114 b) / 1000`, of values from 0 to 255) of its color
   and of the page, times its alpha and its opacity (route 3); a fill that is not solid is the
   theme's tint of its ink over the page. The contrast must be at least `minContrast` for a line, a
   text and a tip, and at least `minFillContrast` for a fill, a pattern and each stop of a shading,
   in the light and in the dark theme. A role that a theme names is refused: its color is the
   site's. The middle of a double line is the page by design (route 12).
5. `thin`: a line width below `minLineWidth`; a path that is neither stroked nor filled; a text
   size below `minTextSize`.
6. `dash`: a dash pattern whose gaps are more than three times its dashes, with a gap longer than
   `maxDashGap`, without a dash, or with a phase.
7. `covers`: a filled mark (not a dot or a point) drawn after another mark, unless the filled mark
   is a path of exact points, of straight segments and Bézier curves only, and every location of
   the other mark is an exact point outside the box of those points; a line wider than
   `maxThinWidth`, a double line, or a text larger than `maxPlainTextSize`, drawn after any other
   mark; a dot or a point with a least size above `maxDotSize`.
8. `cut`: a `trim` that keeps less than `minTrim` of the path, or reaches outside it (below 0 or
   above 1); a `shorten` longer than `maxShorten` at an end, either way (a negative `shorten`
   draws the line past its end).
9. `lineless`: a decoration that replaces the line by marks (`waves`, `expandingWaves`,
   `crosses`, `triangles`, `shapes`, `text`), and markings without a marking.
10. `raise`: a decoration raised off its path, or with an amplitude above `maxAmplitude` either
    way.
11. `shadow`: every shadow.
12. `double`: a double line whose two lines are more than `maxDouble` apart (its middle is the
    color of the page and covers what is under it, as a wide line does).
13. `halo`: every halo.
14. `rounded`: rounded corners of a radius above `maxRounded`, as a style or a node shape; rounded
    corners of a path that leave less than `minStraight` of a straight side between two of them,
    when the picture fixes the length of its unit on the page (`pageScale?`) and the ends of the
    side are exact points without an offset on the page (`Hide.overRounded`).
15. `view`: with a view, a location of a mark that is not shown to lie in it: each location must
    be an exact point whose offset on the page is a constant, and the picture must fix the length
    of its unit on the page when an offset is not zero (`pageScale?`); a unit below `minUnit`,
    given or as the width over the view's width; a page below `minPageHeight` high; sides of the
    page whose ratio is above `maxAspect`; a width below `minPageWidth`.
16. `miter`: a miter limit above `maxMiter`.
17. `pic`: a small picture as a pattern tile or as a marking.
18. `shapeOffset`: a node shape of the picture with an offset in points.
19. `tip`: a tip longer or wider than `maxTipLength`, of a negative length or width, of a scale
    that is not above zero and at most `maxTipScale`, or reversed.
20. `labelDistance`: a label farther than `maxLabelDistance` from its element on either side (a
    negative distance too), or a pin longer than `maxPinLength` either way.
21. `frame`: a frame of the picture with a fill.
22. `collapse`: a mark whose scopes' transformations may make it smaller than `minScale` times its
    size in some direction. The bound is checked on a lower bound of the square of the least
    singular value of the composed linear map (`Hide.scaleSq`): the product, over the steps, of the
    lesser square of the factors of a scaling, of `det M ^ 2 / ‖M‖ ^ 2` for a matrix `M` (with its
    Frobenius norm), and of 1 for a translation, a rotation or a reflection. A scaling by zero,
    `scaleXY 1 0` and the zero matrix are refused.
23. `text`: a text (of a node, a label or a pin) with a control word that is not in
    `textCommands`, a control symbol that is not in `textSymbols`, `^^`, or more than
    `Hide.maxTextSpaces` spaces. The listed commands set symbols, fonts, fractions, roots, accents
    and delimiters; none moves, covers, hides, colors or resizes ink, and none defines a command,
    so no macro of the text can stand for a command that the list leaves out.
24. `wide`: a line wider than `maxLineWidth`, or than a fortieth of the picture's width.
25. `glyph`: a text larger than `maxTextSize`, or with a character that fills a block or draws a
    box (`Hide.blockChar`).
26. `under`: a line, a text, or the fill of a mark without a line, drawn on the fill of an earlier
    mark that may cover it, in a color whose contrast with that fill is below the threshold of
    route 4, in either theme; the text of a node on its own fill likewise.
27. `lens`: every second view of the picture (`Picture.lenses`): its box covers what is under it,
    and it draws the marks a second time at another place. So are marks that are fixed to the page
    (`Picture.pinned`): they are drawn away from their places, over the rest.
28. `change`: every scope in a change (`Scope.change`): its elements are drawn at other places and
    with other shapes than their own.

The styles checked are the style of every mark (its scopes' changes and its own, as resolution
merged them), every named style of the picture (`Picture.styles`), the style of the frame, and the
styles of the parts of a text. The named styles of a theme are PILean's: a test checks that those
of the light and the dark theme use no such feature.

What the value does not show is checked when the build draws a figure of the standing `linked` or
`linked-floating`: the ink of each text must lie in its box, near its place and in the view, and the
rounded corners of each path must leave `minStraight` of each straight side between two of them,
also where the picture does not fix its unit (`PILean.Picture.Drawing.inkProblems`). And every mark
must be seen when the picture is drawn (`PILean.Picture.visibility`, a render check in compiled
code, which the audit repeats).

## Main definitions

* `Hide`, `Hide.word`, and the thresholds from `Hide.minOpacity` to `Hide.maxAspect`.
* `Hide.textHides`, `Hide.contrast?`, `Hide.faint`, `Hide.scaleSq`, `Hide.overRounded`.
* `StyleDelta.hides`, `Picture.hidden`.
-/

namespace PILean.Picture

/-- A route by which a picture can hide a mark or show a thing that no mark has. -/
inductive Hide where
  /-- A clip of a scope. -/
  | clip
  /-- An inverse clip. -/
  | clipOut
  /-- An opacity below `Hide.minOpacity`. -/
  | opacity
  /-- An ink that differs too little from the page. -/
  | pageInk
  /-- A line, a text or a mark too thin to see, or drawn neither stroked nor filled. -/
  | thin
  /-- A dash pattern that draws little of its line. -/
  | dash
  /-- A filled mark drawn over another mark, or a large dot. -/
  | covers
  /-- A `trim` or a `shorten` that can cut a line to nothing or draw it past its end. -/
  | cut
  /-- A decoration that draws no line. -/
  | lineless
  /-- A decoration raised off its path, or of a large amplitude. -/
  | raise
  /-- A shadow: a second copy at another place. -/
  | shadow
  /-- A double line whose middle, the color of the page, is wide. -/
  | double
  /-- A halo, which paints the color of the page over the marks under it. -/
  | halo
  /-- Rounded corners of a large radius. -/
  | rounded
  /-- A view that may leave a mark outside, or a unit or a width that makes the picture a
  point. -/
  | view
  /-- A miter limit that lets a corner reach far from its path. -/
  | miter
  /-- A small picture as a pattern tile or a marking. -/
  | pic
  /-- A node shape with an offset in points. -/
  | shapeOffset
  /-- A large or reversed tip. -/
  | tip
  /-- A label far from its element, or a long pin. -/
  | labelDistance
  /-- A frame with a fill. -/
  | frame
  /-- A second view, which covers a part of the page and draws marks again. -/
  | lens
  /-- A transformation that can make marks too small to see. -/
  | collapse
  /-- A text with a command that can move, cover, hide, color or resize its ink. -/
  | text
  /-- A line too wide for the drawing. -/
  | wide
  /-- A text too large, or with a glyph that fills a block. -/
  | glyph
  /-- A mark drawn on an earlier fill whose color differs too little from its own. -/
  | under
  /-- A scope in a change, whose elements are not drawn as they are. -/
  | change
  deriving DecidableEq, Repr, Inhabited

namespace Hide

/-- The route's word, as the trust check names it. -/
def word : Hide → String
  | .clip => "clip" | .clipOut => "clipOut" | .opacity => "opacity" | .pageInk => "pageInk"
  | .thin => "thin" | .dash => "dash" | .covers => "covers" | .cut => "cut"
  | .lineless => "lineless" | .raise => "raise" | .shadow => "shadow" | .double => "double"
  | .halo => "halo" | .rounded => "rounded" | .view => "view" | .miter => "miter" | .pic => "pic"
  | .shapeOffset => "shapeOffset" | .tip => "tip" | .labelDistance => "labelDistance"
  | .frame => "frame" | .lens => "lens" | .collapse => "collapse" | .text => "text"
  | .wide => "wide"
  | .glyph => "glyph" | .under => "under" | .change => "change"

/-- The least opacity of a line, a fill, a text or a scope, as a product (route 3). -/
def minOpacity : Rat := 1 / 4

/-- The least contrast of a line, a text or a tip with the page: a difference of luma, of values
from 0 to 255 (route 4). The least of PILean's roles, the second series color on the light page,
has 93; the ink at the opacity `minOpacity` has 57, which a thin line does not show clearly. -/
def minContrast : Rat := 80

/-- The least contrast of a fill, a pattern or a stop of a shading with the page (route 4). A fill
that is not solid is drawn at the theme's tint, a fifth of its ink; the least of PILean's roles so
drawn has 18. -/
def minFillContrast : Rat := 16

/-- The least line width, in points: TikZ's `ultra thin`. -/
def minLineWidth : Rat := 1 / 10

/-- The least text size, in points. -/
def minTextSize : Rat := 4

/-- The longest gap of a dash pattern, in points. -/
def maxDashGap : Rat := 10

/-- The largest least size of a dot or a point, in points. -/
def maxDotSize : Rat := 10

/-- The least part of a path that a `trim` keeps. -/
def minTrim : Rat := 1 / 2

/-- The longest `shorten` at one end, in points, either way. -/
def maxShorten : Rat := 5

/-- The largest amplitude of a decoration, in points, either way. -/
def maxAmplitude : Rat := 10

/-- The widest middle of a double line, in points. -/
def maxDouble : Rat := 3

/-- The largest radius of rounded corners, in points. -/
def maxRounded : Rat := 10

/-- The least part of a straight side between two rounded corners that stays straight (route 14). A
corner of the radius `r` takes the length `r` from each of its sides. -/
def minStraight : Rat := 1 / 2

/-- The least unit, in points to a unit of the picture. -/
def minUnit : Rat := 1

/-- The least width of a picture, in points. -/
def minPageWidth : Rat := 36

/-- The largest miter limit (TikZ's default is 10). -/
def maxMiter : Rat := 10

/-- The longest and widest tip, in points. -/
def maxTipLength : Rat := 10

/-- The largest scale of a tip. -/
def maxTipScale : Rat := 3

/-- The farthest distance of a label from its element, in points, on either side. -/
def maxLabelDistance : Rat := 10

/-- The longest pin, in points, either way. -/
def maxPinLength : Rat := 30

/-- The least factor by which the transformations of a mark's scopes may scale it (route 22). -/
def minScale : Rat := 1 / 10

/-- The widest line, in points (route 24); a line may not be wider than a fortieth of the width of
the picture either. -/
def maxLineWidth : Rat := 4

/-- The widest line, in points, that does not count as covering what is under it (route 7). -/
def maxThinWidth : Rat := 2

/-- The largest text size, in points (route 25). -/
def maxTextSize : Rat := 30

/-- The largest text size, in points, that does not count as covering what is under it (route 7). -/
def maxPlainTextSize : Rat := 12

/-- The least height of the page, in points (route 15). -/
def minPageHeight : Rat := 12

/-- The largest ratio of the width of the page to its height, or of its height to its width
(route 15). -/
def maxAspect : Rat := 40

/-- The control words that a text may use (route 23): symbols, fonts, fractions, roots, accents,
delimiters, and `htmlId`, which names a piece of the text and draws nothing. `quad` and `qquad`
are not among them: a run of wide spaces can put ink far from its place or draw a long bar. -/
def textCommands : List String :=
  ["alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta", "theta", "vartheta",
    "iota", "kappa", "lambda", "mu", "nu", "xi", "pi", "varpi", "rho", "varrho", "sigma",
    "varsigma", "tau", "upsilon", "phi", "varphi", "chi", "psi", "omega", "Gamma", "Delta",
    "Theta", "Lambda", "Xi", "Pi", "Sigma", "Upsilon", "Phi", "Psi", "Omega",
    "cdot", "times", "div", "pm", "mp", "le", "leq", "ge", "geq", "ne", "neq", "lt", "gt", "ll",
    "gg", "approx", "equiv", "sim", "simeq", "cong", "propto", "in", "notin", "ni", "subset",
    "subseteq", "supset", "supseteq", "cup", "cap", "setminus", "emptyset", "varnothing",
    "infty", "partial", "nabla", "forall", "exists", "nexists", "neg", "lnot", "land", "lor",
    "wedge", "vee", "to", "rightarrow", "leftarrow", "Rightarrow", "Leftarrow", "leftrightarrow",
    "Leftrightarrow", "longrightarrow", "longleftarrow", "mapsto", "longmapsto",
    "hookrightarrow", "uparrow", "downarrow", "iff", "implies", "impliedby", "circ", "bullet",
    "star", "ast", "oplus", "ominus", "otimes", "odot", "bot", "top", "perp", "parallel", "mid",
    "nmid", "angle", "triangle", "prec", "succ", "preceq", "succeq", "ldots", "cdots", "vdots",
    "ddots", "dots", "prime", "hbar", "ell", "Re", "Im", "aleph", "colon",
    "sum", "prod", "coprod", "int", "iint", "iiint", "oint", "bigcup", "bigcap", "bigoplus",
    "bigotimes", "bigvee", "bigwedge", "limits", "nolimits",
    "lim", "limsup", "liminf", "sin", "cos", "tan", "cot", "sec", "csc", "arcsin", "arccos",
    "arctan", "sinh", "cosh", "tanh", "log", "ln", "lg", "exp", "min", "max", "sup", "inf",
    "det", "dim", "ker", "deg", "gcd", "arg", "Pr", "hom",
    "frac", "dfrac", "tfrac", "sqrt", "binom", "overline", "underline", "hat", "widehat", "bar",
    "tilde", "widetilde", "vec", "dot", "ddot", "check", "breve", "acute", "grave", "mathring",
    "overrightarrow", "overleftarrow",
    "mathbb", "mathbf", "mathrm", "mathit", "mathcal", "mathfrak", "mathsf", "mathtt",
    "boldsymbol", "operatorname", "text", "textbf", "textit", "textrm", "textsf", "texttt",
    "emph", "displaystyle", "textstyle",
    "left", "right", "middle", "big", "Big", "bigg", "Bigg", "bigl", "bigr", "Bigl", "Bigr",
    "langle", "rangle", "lfloor", "rfloor", "lceil", "rceil", "lvert", "rvert", "lVert",
    "rVert", "vert", "Vert", "backslash",
    "htmlId"]

/-- The control symbols that a text may use (route 23): thin positive spaces, a line break, and
characters written with a backslash. The negative space `\!` is not among them. -/
def textSymbols : List Char := [',', ';', ':', ' ', '\\', '{', '}', '|', '%', '$', '&', '#', '_']

end Hide

/-- True if `c` is a letter of a control word: `a` to `z`, `A` to `Z`, or `@`. -/
def Hide.isWordChar (c : Char) : Bool := c.isAlpha || c == '@'

/-- The control words and the control symbols of the characters of a TeX text, read from the state
`st` with the results `acc` so far: the words, the symbols, and whether the text has `^^`. A
control word is a backslash and the longest run of letters (`Hide.isWordChar`) after it; a control
symbol is a backslash and the one character after it. The state is `none` outside a control
sequence, `some []` just after a backslash, and `some w` inside the control word `w` (reversed);
`hat` is true after a `^`. A backslash at the end is the control symbol of a line feed. The
recursion is on the characters, so that the kernel computes it. -/
def Hide.textTokens : List Char → Option (List Char) → Bool → List String × List Char × Bool →
    List String × List Char × Bool
  | [], none, _, acc => acc
  | [], some [], _, (ws, ss, h) => (ws, '\n' :: ss, h)
  | [], some w, _, (ws, ss, h) => (String.ofList w.reverse :: ws, ss, h)
  | c :: rest, none, hat, (ws, ss, h) =>
    if c == '\\' then Hide.textTokens rest (some []) false (ws, ss, h)
    else Hide.textTokens rest none (c == '^') (ws, ss, h || (hat && c == '^'))
  | c :: rest, some [], _, (ws, ss, h) =>
    if Hide.isWordChar c then Hide.textTokens rest (some [c]) false (ws, ss, h)
    else Hide.textTokens rest none false (ws, c :: ss, h)
  | c :: rest, some w, _, (ws, ss, h) =>
    if Hide.isWordChar c then Hide.textTokens rest (some (c :: w)) false (ws, ss, h)
    else
      let ws := String.ofList w.reverse :: ws
      if c == '\\' then Hide.textTokens rest (some []) false (ws, ss, h)
      else Hide.textTokens rest none (c == '^') (ws, ss, h)

/-- True if the character fills a block or draws a box: the Unicode blocks Box Drawing
(U+2500 to U+257F), Block Elements (U+2580 to U+259F) and Geometric Shapes (U+25A0 to U+25FF), and
the full block and squares of the Miscellaneous Symbols and Arrows (U+2B1B to U+2B1C). -/
def Hide.blockChar (c : Char) : Bool :=
  (0x2500 ≤ c.val && c.val ≤ 0x25FF) || (0x2B1B ≤ c.val && c.val ≤ 0x2B1C)

/-- The most spaces that a text may have (route 23): the control symbols `\,`, `\;`, `\:` and
`\ `, the character `~`, and the space characters of Unicode other than the plain space (no-break,
en, em and the other wide spaces), each a space that TeX does not drop. -/
def Hide.maxTextSpaces : Nat := 8

/-- True if the character is `~` or a space character of Unicode other than the plain space:
U+00A0, U+1680, U+2000 to U+200B, U+202F, U+205F, U+3000. -/
def Hide.spaceChar (c : Char) : Bool :=
  c == '~' || c.val == 0xA0 || c.val == 0x1680 || (0x2000 ≤ c.val && c.val ≤ 0x200B) ||
    c.val == 0x202F || c.val == 0x205F || c.val == 0x3000

/-- True if the text `s` has a control word that is not in `Hide.textCommands`, a control symbol
that is not in `Hide.textSymbols`, `^^`, or more than `Hide.maxTextSpaces` spaces (route 23). -/
def Hide.textHides (s : String) : Bool :=
  let (ws, ss, hat) := Hide.textTokens s.toList none false ([], [], false)
  let spaces := (ss.filter fun c => c == ',' || c == ';' || c == ':' || c == ' ').length +
    (s.toList.filter Hide.spaceChar).length
  hat || ws.any (!Hide.textCommands.contains ·) || ss.any (!Hide.textSymbols.contains ·) ||
    spaces > Hide.maxTextSpaces

/-- A color as rationals: red, green and blue from 0 to 255, and the alpha from 0 to 1. -/
structure Hide.Color where
  /-- The red value. -/
  r : Rat
  /-- The green value. -/
  g : Rat
  /-- The blue value. -/
  b : Rat
  /-- The alpha. -/
  a : Rat

/-- The color `c` as rationals. -/
def Hide.colorOf (c : Rgba) : Hide.Color :=
  ⟨c.r.toNat, c.g.toNat, c.b.toNat, (c.a.toNat : Rat) / 255⟩

/-- The color of the ink in the theme `th`, exactly (`Theme.rgba` rounds a mixture): a mixture is
linear in the values, with its fraction kept between zero and one. `none` for a role that the theme
names, and for a mixture with one: its color is the site's. -/
def Hide.inkColor? (th : Theme) : Ink → Option Hide.Color
  | .role (.named _) => none
  | .role r => some (Hide.colorOf (th.color r))
  | .rgba c => some (Hide.colorOf c)
  | .mix a b t => do
    let x ← Hide.inkColor? th a
    let y ← Hide.inkColor? th b
    let t := if t < 0 then 0 else if t > 1 then 1 else t
    let f := fun (u v : Rat) => u + t * (v - u)
    some ⟨f x.r y.r, f x.g y.g, f x.b y.b, f x.a y.a⟩

/-- The luma of a color: `(299 r + 587 g + 114 b) / 1000`. -/
def Hide.luma (c : Hide.Color) : Rat := (299 * c.r + 587 * c.g + 114 * c.b) / 1000

/-- The contrast of the ink `i` drawn at the opacity `alpha` on the page of the theme `th`: the
difference of the lumas of its color and of the page, times its own alpha and `alpha`. `none` for an
ink whose color is the site's (`Hide.inkColor?`). -/
def Hide.contrast? (th : Theme) (i : Ink) (alpha : Rat) : Option Rat := do
  let c ← Hide.inkColor? th i
  let d := Hide.luma c - Hide.luma (Hide.colorOf th.page)
  some (alpha * c.a * (if d < 0 then -d else d))

/-- The color that the paint `p` drawn at the opacity `alpha` gives a region on the page of the
theme `th`: each color that it can give, composed over the page (a fill that is not solid is the
theme's tint of its ink over the page; a pattern its ink; a shading each of its stops). `none` for
a color that is the site's. -/
def Hide.paintColors? (th : Theme) (p : Paint) (alpha : Rat) : Option (List Hide.Color) := do
  let page := Hide.colorOf th.page
  let over := fun (i : Ink) => do
    let c ← Hide.inkColor? th i
    let a := alpha * c.a
    some (⟨page.r + a * (c.r - page.r), page.g + a * (c.g - page.g),
      page.b + a * (c.b - page.b), 1⟩ : Hide.Color)
  match p with
  | .none => some []
  | .flat i true => (over i).map ([·])
  | .flat i false => (over (.mix .page i th.tint)).map ([·])
  | .pattern _ i => (over i).map ([·])
  | .shade (.axis stops _) => stops.mapM (over ·.2)
  | .shade (.radial stops _) => stops.mapM (over ·.2)
  | .shade (.ball i) => (over i).map ([·])

/-- True if the ink `i` drawn at the opacity `alpha` on the paint `p` (drawn at the opacity
`fillAlpha`) has a contrast below `least` with a color of that paint, in the light or the dark
theme, or a color that is the site's (route 26). -/
def Hide.faintOn (i : Ink) (alpha : Rat) (p : Paint) (fillAlpha least : Rat) : Bool :=
  [Theme.light, Theme.dark].any fun th =>
    match Hide.inkColor? th i, Hide.paintColors? th p fillAlpha with
    | some c, some bgs => bgs.any fun bg =>
      let d := Hide.luma c - Hide.luma bg
      alpha * c.a * (if d < 0 then -d else d) < least
    | _, _ => true

/-- True if the ink `i` drawn at the opacity `alpha` has a contrast below `least` with the page of
the light or of the dark theme, or a color that is the site's (route 4). -/
def Hide.faint (i : Ink) (alpha least : Rat) : Bool :=
  [Theme.light, Theme.dark].any fun th => match Hide.contrast? th i alpha with
    | some c => c < least
    | none => true

/-- True if the paint `p` drawn at the opacity `alpha` is faint (route 4): its ink, the theme's tint
of it over the page for a fill that is not solid, the ink of a pattern, or a stop of a shading, has
a contrast below `Hide.minFillContrast`. -/
def Paint.faint (p : Paint) (alpha : Rat) : Bool :=
  let low := fun (i : Ink) => Hide.faint i alpha Hide.minFillContrast
  match p with
  | .none => false
  | .flat i true => low i
  | .flat i false => low (.mix .page i Theme.light.tint) || low (.mix .page i Theme.dark.tint)
  | .pattern _ i => low i
  | .shade (.axis stops _) => stops.any (low ·.2)
  | .shade (.radial stops _) => stops.any (low ·.2)
  | .shade (.ball i) => low i

/-- True if the paint fills: anything but `Paint.none`. -/
def Paint.fills : Paint → Bool
  | .none => false
  | _ => true

/-- The routes of one tip, drawn in the line's ink `line` at the opacity `alpha`. -/
def Tip.hides (t : Tip) (line : Ink := .ink) (alpha : Rat := 1) : List Hide :=
  (if t.length.any (fun l => l > Hide.maxTipLength || l < 0) ||
      t.width.any (fun w => w > Hide.maxTipLength || w < 0) ||
      t.scale > Hide.maxTipScale || t.scale ≤ 0 || t.reversed then [.tip] else []) ++
    (if Hide.faint (t.ink.getD line) alpha Hide.minContrast ||
        (!t.hollow && Hide.faint (t.fill.getD (t.ink.getD line)) alpha Hide.minContrast) then
      [.pageInk] else [])

/-- The routes of a marking, on a line in the ink `line` at the opacity `alpha`. -/
def Marking.hides (m : Marking) (line : Ink := .ink) (alpha : Rat := 1) : List Hide :=
  match m with
  | .tip t => t.hides line alpha
  | .pic _ => [.pic]
  | _ => []

/-- The routes of a decoration, on a line in the ink `line` at the opacity `alpha`. -/
def Decoration.hides (d : Decoration) (line : Ink := .ink) (alpha : Rat := 1) : List Hide :=
  (match d.kind with
    | .waves | .expandingWaves | .crosses | .triangles | .shapes _ | .text _ => [.lineless]
    | .markings [] => [.lineless]
    | .markings ms => ms.flatMap (·.2.hides line alpha)
    | _ => []) ++
  (if d.raise != 0 || d.amplitude > Hide.maxAmplitude || d.amplitude < -Hide.maxAmplitude then
    [.raise] else [])

/-- The routes of a dash pattern. -/
def Dash.hides : Dash → List Hide
  | .pattern ls phase =>
    let on := (ls.zipIdx.filter (·.2 % 2 == 0)).map (·.1)
    let off := (ls.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
    let sum := fun (xs : List Rat) => xs.foldl (· + ·) 0
    if phase != 0 || sum on ≤ 0 || sum off > 3 * sum on || off.any (· > Hide.maxDashGap) then
      [.dash]
    else []
  | _ => []

/-- The routes of a node shape. -/
def NodeShape.hides : NodeShape → List Hide
  | .rounded r => if r > Hide.maxRounded then [.rounded] else []
  | _ => []

/-- The routes of a style (see the module docstring), inside scopes whose opacities multiply to
`outer`: the opacities and the contrasts of its line, its fill, its text and its tips as drawn. -/
def StyleDelta.hides (s : StyleDelta) (outer : Rat := 1) : List Hide :=
  let op := outer * s.opacity.getD 1
  let lineA := op * s.strokeOpacity.getD 1
  let fillA := op * s.fillOpacity.getD 1
  let textA := op * s.textOpacity.getD 1
  let line := s.stroke.getD .ink
  let low := fun (a : Rat) => a < Hide.minOpacity
  let stroked := s.stroked != some false
  (if (stroked && low lineA) || (s.fill.any Paint.fills && low fillA) || low textA then
      [.opacity] else []) ++
  (if (stroked && Hide.faint line lineA Hide.minContrast) ||
      Hide.faint (s.textInk.getD .ink) textA Hide.minContrast || s.fill.any (·.faint fillA) ||
      (s.shadow.bind (·.ink)).any (Hide.faint · lineA Hide.minContrast) then [.pageInk]
    else []) ++
  (if s.width.any (· < Hide.minLineWidth) || s.textSize.any (· < Hide.minTextSize) ||
      (s.stroked == some false && !(s.fill.any Paint.fills)) then [.thin] else []) ++
  (if s.width.any (· > Hide.maxLineWidth) then [.wide] else []) ++
  (if s.textSize.any (· > Hide.maxTextSize) then [.glyph] else []) ++
  (s.dash.map Dash.hides).getD [] ++
  (if s.trim.any (fun (a, b) => b - a < Hide.minTrim || a < 0 || b > 1) ||
      s.shorten.any (fun (a, b) => a > Hide.maxShorten || b > Hide.maxShorten ||
        a < -Hide.maxShorten || b < -Hide.maxShorten) then [.cut]
    else []) ++
  ((s.decoration.map (·.hides line lineA)).getD []) ++
  (if s.shadow.isSome then [.shadow] else []) ++
  (if s.double.any (· > Hide.maxDouble) then [.double] else []) ++
  (if s.halo.isSome then [.halo] else []) ++
  (if s.rounded.any (· > Hide.maxRounded) then [.rounded] else []) ++
  (s.shape.map NodeShape.hides).getD [] ++
  (if s.miterLimit.any (· > Hide.maxMiter) then [.miter] else []) ++
  (if s.fill.any (fun p => match p with | .pattern (.tile _) _ => true | _ => false) then [.pic]
    else []) ++
  ((s.tips.map fun ts => (ts.tail ++ ts.head).flatMap (·.hides line lineA)).getD [])

variable {K : Type} [Scalar K]

/-- True if `x ≤ y` in the field. -/
def Hide.le (x y : K) : Bool := !Scalar.pos (x - y)

/-- The lesser of two numbers of the field. -/
def Hide.min (x y : K) : K := if Hide.le x y then x else y

/-- A lower bound of the square of the least factor by which the step `st` scales a length: the
lesser square of the factors of a scaling; `det M ^ 2 / ‖M‖ ^ 2` for a matrix `M`, with its
Frobenius norm (zero for the zero matrix); 1 for a translation, a rotation and a reflection, which
keep lengths. -/
def Hide.stepScaleSq : Xform.Step K → K
  | .scale sx sy => Hide.min (sx * sx) (sy * sy)
  | .matrix a b c d =>
    let det := a * d - b * c
    let norm := a * a + b * b + c * c + d * d
    if Scalar.isZero norm then Scalar.ofRat 0 else det * det / norm
  | _ => Scalar.ofRat 1

/-- A lower bound of the square of the least singular value of the linear part of the
transformation `x`: the product of the bounds of its steps (`Hide.stepScaleSq`), since the least
singular value of a product is at least the product of the least singular values. -/
def Hide.scaleSq (x : Xform K) : K :=
  x.steps.foldl (fun acc st => acc * Hide.stepScaleSq st) (Scalar.ofRat 1)

/-- The box of the points of a path when every location is exact, without an offset on the page,
and every segment is a straight segment or a Bézier curve, which stays inside the box of its
points: its least and greatest coordinates. -/
def Hide.exactBox? (p : Path (SLoc K)) : Option ((K × K) × (K × K)) := do
  let .segs ss _ := p | none
  guard (ss.all fun s => match s with
    | .move _ | .line _ | .hv _ | .vh _ | .quad .. | .cubic .. => true
    | _ => false)
  let pts ← (ss.flatMap Seg.coords).mapM fun l => match l with
    | .exact q => if q.page.isZero then some q.world else none
    | _ => none
  let first ← pts.head?
  return pts.foldl (init := (first, first)) fun ((x0, y0), (x1, y1)) (x, y) =>
    ((if Hide.le x x0 then x else x0, if Hide.le y y0 then y else y0),
      (if Hide.le x1 x then x else x1, if Hide.le y1 y then y else y1))

/-- True if the location is an exact point without an offset on the page, strictly outside the
box `b`. -/
def Hide.outside (b : (K × K) × (K × K)) : SLoc K → Bool
  | .exact q =>
    q.page.isZero && (!Hide.le b.1.1 q.world.1 || !Hide.le q.world.1 b.2.1 ||
      !Hide.le b.1.2 q.world.2 || !Hide.le q.world.2 b.2.2)
  | _ => false

/-- True if the plan's mark `mk` is filled: its style fills, and it is not a dot or a point, which
cover only their own place. -/
def Hide.filled (mk : PMark K) : Bool :=
  mk.style.fill.any Paint.fills &&
    match mk.shape with
    | .node _ _ .dot .. | .node _ _ .point .. => false
    | _ => true

/-- True if the filled mark `top` can cover the mark `below`, which is drawn before it (see the
module docstring, route 7). -/
def Hide.mayCover (top below : PMark K) : Bool :=
  match top.shape with
  | .path p => match Hide.exactBox? p with
    | some b =>
      let ls := below.shape.locs
      ls.isEmpty || !ls.all (Hide.outside b)
    | none => true
  | _ => true

/-- The marks that a filled mark at place `j` of `ms` is drawn after: those on a lower layer, and
those before it on its layer. -/
def Hide.drawnBefore (ms : List (PMark K)) (j : Nat) (mk : PMark K) : List (PMark K) :=
  (ms.zipIdx.filter fun (m, i) => i != j && (m.layer.rank < mk.layer.rank ||
    (m.layer.rank == mk.layer.rank && i < j))).map (·.1)

/-- True if the location `l` is shown to lie in the box from `lo` to `hi`: an exact point whose
offset on the page is zero, or a constant turned into units of the picture by the length `scale`
of a unit on the page. -/
def Hide.locIn (lo hi : K × K) (scale : Option K) : SLoc K → Bool
  | .exact q =>
    let off : Option (K × K) :=
      if q.page.isZero then some (Scalar.ofRat 0, Scalar.ofRat 0)
      else if q.page.x.terms.isEmpty && q.page.y.terms.isEmpty then
        scale.map fun u => (Scalar.ofRat q.page.x.const / u, Scalar.ofRat q.page.y.const / u)
      else none
    match off with
    | some (dx, dy) =>
      let x := q.world.1 + dx
      let y := q.world.2 + dy
      Hide.le lo.1 x && Hide.le x hi.1 && Hide.le lo.2 y && Hide.le y hi.2
    | none => false
  | _ => false

/-- True if every location of the marks `ms` is shown to lie in the view `v` (`Hide.locIn`), with
the length `scale` of a unit on the page. -/
def Hide.inView (v : (K × K) × (K × K)) (scale : Option K) (ms : List (PMark K)) : Bool :=
  let lo : K × K := (if Hide.le v.1.1 v.2.1 then v.1.1 else v.2.1,
    if Hide.le v.1.2 v.2.2 then v.1.2 else v.2.2)
  let hi : K × K := (if Hide.le v.1.1 v.2.1 then v.2.1 else v.1.1,
    if Hide.le v.1.2 v.2.2 then v.2.2 else v.1.2)
  ms.all fun m => m.shape.locs.all (Hide.locIn lo hi scale)

/-- The product of the opacities of the groups `gs` (by id) among the plan's groups `groups`. -/
def Hide.groupOpacity (groups : List (GroupOf (SPos K) K)) (gs : List String) : Rat :=
  gs.foldl (fun acc id => acc * ((groups.find? (·.id == id)).bind (·.opacity)).getD 1) 1

/-- The texts of a mark: the text of a node, and the text of a label or a pin. -/
def Hide.texts (mk : PMark K) : List String :=
  match mk.shape with
  | .node _ _ _ t .. => [t]
  | .label _ l => [l.text]
  | _ => []

/-- True if the mark `mk` draws a line: a path, a box that fits, a mark of geometry, or a node with
an outline, when its style strokes. -/
def Hide.drawsLine (mk : PMark K) : Bool :=
  mk.style.stroked != some false &&
    match mk.shape with
    | .node _ _ s .. => !(s matches .plain | .point)
    | .label .. | .raster .. => false
    | _ => true

/-- True if the mark `mk` can cover any mark drawn before it whatever their places (route 7): a
line wider than `Hide.maxThinWidth`, a double line (its middle is the color of the page), or a text
larger than `Hide.maxPlainTextSize`. -/
def Hide.coversAround (mk : PMark K) : Bool :=
  (Hide.drawsLine mk && mk.style.width.any (· > Hide.maxThinWidth)) || mk.style.double.isSome ||
    (!(Hide.texts mk).isEmpty && mk.style.textSize.any (· > Hide.maxPlainTextSize))

/-- The opacity of the fill of the mark `mk` inside the plan's groups `groups`. -/
def Hide.fillAlpha (groups : List (GroupOf (SPos K) K)) (mk : PMark K) : Rat :=
  Hide.groupOpacity groups mk.groups * mk.style.opacity.getD 1 * mk.style.fillOpacity.getD 1

/-- True if the mark `mk` is drawn on the fill of the earlier mark `f` in a color that differs too
little from it (route 26): its line (at `Hide.minContrast`), its text (at `Hide.minContrast`), or,
for a mark that fills and draws no line, its fill (at `Hide.minFillContrast`). -/
def Hide.faintOnFill (groups : List (GroupOf (SPos K) K)) (mk f : PMark K) : Bool :=
  match f.style.fill with
  | none => false
  | some fp =>
    let fa := Hide.fillAlpha groups f
    let outer := Hide.groupOpacity groups mk.groups
    let op := outer * mk.style.opacity.getD 1
    (Hide.drawsLine mk &&
      Hide.faintOn (mk.style.stroke.getD .ink) (op * mk.style.strokeOpacity.getD 1) fp fa
        Hide.minContrast) ||
    (!(Hide.texts mk).isEmpty &&
      Hide.faintOn (mk.style.textInk.getD .ink) (op * mk.style.textOpacity.getD 1) fp fa
        Hide.minContrast) ||
    (!Hide.drawsLine mk && match mk.style.fill with
      | some (.flat i _) =>
        Hide.faintOn i (op * mk.style.fillOpacity.getD 1) fp fa Hide.minFillContrast
      | _ => false)

/-- A piece of a subpath as the rule of rounded corners reads it: `none` for a curve, `some none`
for a straight piece without two exact ends, and the vector from its start to its end for another
one. -/
abbrev Hide.Piece (K : Type) := Option (Option (K × K))

/-- The pieces of the subpaths of the segments, each subpath with `true` when it is closed. `start`
and `cur` are the first point and the present point of the subpath when they are exact, and `acc`
has its pieces so far, the last one first. A straight piece between two equal points is left
out. -/
def Hide.pieces (start cur : Option (K × K)) (acc : List (Hide.Piece K)) :
    List (Seg (SLoc K)) → List (Bool × List (Hide.Piece K))
  | [] => [(false, acc)]
  | s :: rest =>
    let exact := fun (l : SLoc K) => match l with
      | .exact q => if q.page.isZero then some q.world else none
      | _ => none
    let push := fun (p q : Option (K × K)) (acc : List (Hide.Piece K)) => match p, q with
      | some (x, y), some (x', y') =>
        if Scalar.isZero (x' - x) && Scalar.isZero (y' - y) then acc
        else some (some (x' - x, y' - y)) :: acc
      | _, _ => some none :: acc
    let turn := fun (l : SLoc K) (across : Bool) =>
      let q := exact l
      let corner := do
        let a ← cur
        let b ← q
        return if across then (b.1, a.2) else (a.1, b.2)
      Hide.pieces start q (push corner q (push cur corner acc)) rest
    match s with
    | .move l => (false, acc) :: Hide.pieces (exact l) (exact l) [] rest
    | .line l => Hide.pieces start (exact l) (push cur (exact l) acc) rest
    | .hv l => turn l true
    | .vh l => turn l false
    | .close => (true, push cur start acc) :: Hide.pieces start start [] rest
    | s => Hide.pieces start (s.coords.getLast?.bind exact) (none :: acc) rest

/-- True if corners of the radius `r` points leave less than `Hide.minStraight` of a straight side
between two corners, in a picture with `unit` points to a unit: the length of the side is below
`2 * r / (1 - Hide.minStraight)`. A side has a corner at an end when the piece next to it is
straight too. -/
def Hide.overRounded (r : Rat) (unit : K) : Path (SLoc K) → Bool
  | .segs ss _ =>
    let least := 2 * r / (1 - Hide.minStraight)
    let short := fun (p : Hide.Piece K) => match p with
      | some (some (x, y)) =>
        !Hide.le (Scalar.ofRat (least * least)) (unit * unit * (x * x + y * y))
      | _ => false
    (Hide.pieces none none [] ss).any fun (closed, ps) =>
      let next := if closed then ps.drop 1 ++ ps.take 1 else ps.drop 1
      let prev := if closed then ps.drop (ps.length - 1) ++ ps else none :: ps
      (ps.zip (prev.zip next)).any fun (p, a, b) => a.isSome && b.isSome && short p
  | _ => false

/-- The routes of the mark `mk` at place `j` of the plan's marks `ms`, inside the plan's groups
`groups`, in a picture `width` points wide with `unit` points to a unit, when it fixes that length
(see the module docstring). -/
def Hide.markHides (groups : List (GroupOf (SPos K) K)) (ms : List (PMark K)) (mk : PMark K)
    (j : Nat) (width : Rat := 360) (unit : Option K := none) : List Hide :=
  let outer := Hide.groupOpacity groups mk.groups
  let before := Hide.drawnBefore ms j mk
  mk.style.hides outer ++ mk.parts.flatMap (·.2.hides outer) ++
    (match mk.shape with
      | .node _ _ s .. => s.hides ++
          (if (s matches .dot | .point) &&
              mk.style.minSize.any (fun (w, h) => w > Hide.maxDotSize || h > Hide.maxDotSize)
            then [.covers] else [])
      | .fit _ _ s => s.hides
      | .path p => match mk.style.rounded, unit with
        | some r, some u => if Hide.overRounded r u p then [.rounded] else []
        | _, _ => []
      | .label _ l =>
        if l.distance.any (fun d => d > Hide.maxLabelDistance || d < -Hide.maxLabelDistance) ||
            l.pin.any (fun p => p > Hide.maxPinLength || p < -Hide.maxPinLength) then
          [.labelDistance]
        else []
      | _ => []) ++
    (if (Hide.filled mk && before.any (Hide.mayCover mk ·)) ||
        (Hide.coversAround mk && !before.isEmpty) then [.covers]
      else []) ++
    (if Hide.le (Scalar.ofRat (Hide.minScale * Hide.minScale)) (Hide.scaleSq mk.frame) then []
      else [.collapse]) ++
    (if (Hide.texts mk).any Hide.textHides then [.text] else []) ++
    (if mk.style.width.any (· > width / 40) then [.wide] else []) ++
    (if (Hide.texts mk).any (·.toList.any Hide.blockChar) then [.glyph] else []) ++
    (if (Hide.filled mk && !(Hide.texts mk).isEmpty && Hide.faintOnFill groups
          { mk with style := { mk.style with stroked := some false, fill := none } } mk) ||
        (before.any fun f => Hide.filled f && Hide.mayCover f mk && Hide.faintOnFill groups mk f)
      then [.under] else [])

/-- The routes of the view of the picture (route 15): with a view, its unit on the page (the
picture's unit, or its width over the view's width) must be at least `Hide.minUnit`, the page at
least `Hide.minPageHeight` high, and the ratio of the page's sides at most `Hide.maxAspect`. -/
def Hide.viewHides (pic : Picture K) : List Hide :=
  match pic.view with
  | none => []
  | some (lo, hi) =>
    let abs := fun (x : K) => if Hide.le x (Scalar.ofRat 0) then Scalar.ofRat 0 - x else x
    let vw := abs (hi.1 - lo.1)
    let vh := abs (hi.2 - lo.2)
    let unit : K := match pic.unit with
      | some u => Scalar.ofRat u
      | none => if Scalar.isZero vw then Scalar.ofRat 0 else Scalar.ofRat pic.width / vw
    if Scalar.isZero vw || Scalar.isZero vh ||
        !Hide.le (Scalar.ofRat Hide.minUnit) unit ||
        !Hide.le (Scalar.ofRat Hide.minPageHeight) (unit * vh) ||
        !Hide.le vw (Scalar.ofRat Hide.maxAspect * vh) ||
        !Hide.le vh (Scalar.ofRat Hide.maxAspect * vw) then [.view]
    else []

/-- The places of the picture that hide a mark or add a thing that no mark has, each with its
route (see the module docstring): the marks, by id; the scopes, by the id of their group; the
named styles, the shapes and the small pictures, by name; `picture` for the picture's own fields.
A picture whose list is empty has none of the features that the rules find. -/
def hidden (pic : Picture K) : List (String × Hide) :=
  let plan := pic.plan
  let ms := plan.marks
  let at_ := fun (place : String) (hs : List Hide) => hs.map (place, ·)
  let marks := ms.zipIdx.flatMap fun (m, j) =>
    at_ m.id (Hide.markHides plan.groups ms m j pic.width pic.pageScale?)
  let groups := plan.groups.flatMap fun g =>
    at_ g.id ((match g.clip with
        | some _ => if g.clipInverse then [.clipOut] else [.clip]
        | none => []) ++
      (if g.opacity.any (· < Hide.minOpacity) then [.opacity] else []) ++
      (if g.change.isSome then [.change] else []))
  let styles := pic.styles.flatMap fun (n, s) => at_ n s.hides
  let shapes := pic.shapes.flatMap fun (n, d) =>
    at_ n (if d.outline.any (fun s => s.coords.any fun b => b.dx != 0 || b.dy != 0) ||
        d.anchors.any (fun (_, b) => b.dx != 0 || b.dy != 0) then [.shapeOffset] else [])
  let own := at_ "picture" ((match pic.view with
      | some v => if Hide.inView v pic.pageScale? ms then [] else [.view]
      | none => []) ++
    (if pic.unit.any (· < Hide.minUnit) || pic.width < Hide.minPageWidth then [.view] else []) ++
    Hide.viewHides pic ++
    (match pic.frame with
      | some st => (if st.fill.any Paint.fills then [.frame] else []) ++ st.hides
      | none => []) ++
    pic.lenses.map (fun _ => Hide.lens) ++ (pic.pinned.map fun _ => Hide.lens).toList)
  marks ++ groups ++ styles ++ shapes ++ own

end PILean.Picture
