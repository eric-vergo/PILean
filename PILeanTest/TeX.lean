/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean
import PILean.Text.TeXFull
import PILean.Picture
import PILean.Trust.Figure
import PILeanTest.Bounds
import PILeanTest.TeXExamples

/-!
# The checks of the text set by LeAnTeX

`PILeanTest.TeX.checks` and the checks with effects below (`lake test` runs them):

* **the engine** (`engineChecks`): the box is LeAnTeX's box divided by `65536`, exactly; the
  width scales with the size; bold is another face; the shapes are outlines to fill and lie in
  the box; a text of negative width (`a\hspace{-2em}b`, `-618660` sp at ten points) and of zero
  width keep their widths; a line beyond `\maxdimen`, a formula that breaks lines with `\\`,
  typewriter text (with the fonts for figures) and a source that is too long are refused, each
  with LeAnTeX's reason; the engine with all fonts sets typewriter text; warnings pass through
  (an overfull line of `\hsize`, a `%` comment); a missing glyph is refused; Unicode scripts
  are set as formulas; the measure of a picture is the engine's box; the pieces carry tags, boxes and
  outlines.
* **places** (`placeChecks`): a text drawn whole has the bounds, the area and the first moments of
  the outlines of its pieces, which LeAnTeX places itself, for texts with fitted, repeated, slanted,
  mirrored, shadowed, stretched and clipped glyphs and paths, in both default engines.
* **errors surface** (`errorChecks`): a figure of each kind (plot, plane figure, graph, explorer,
  animation, motion, picture) with a text that LeAnTeX refuses has outputs that are errors, and
  a picture has the error in `Drawing.errors`; the warnings reach the problems of the outputs.
* **negative widths** (`widthChecks`): every reader of a width takes a negative width as zero:
  the anchor of the canvas, the box of a plane label, the fit of a title of panels, the rows of
  a legend, the plate of an edge label, the box of a graph node, the lines of a caption.
* **trust** (`trustChecks`): the identity names the revision and every font file with its
  SHA-256; the outputs record it, and the fingerprint covers it.
* **goldens** (`goldenChecks`): the files of `PILeanTest.TeXExamples.files` are their files in
  `examples/`, and drawing them twice gives the same bytes; their SVG documents have no `text`
  element and are inert.
* **the fonts** (`fontChecks`): `pilean-info --fonts DIR` prints the notice and writes the
  fonts, each with the SHA-256 of LeAnTeX's manifest, the license texts and `README.txt`;
  `pilean-info --fonts-full` prints the notice of the nineteen files of a program with the
  typewriter fonts.
* **the pin** (`pinChecks`): `leantexRevision` is the revision of `lake-manifest.json` and
  `lakefile.lean`.
* **bounds** (`boundChecks`): hostile labels drawn by `pilean-tex-probe` in child processes under
  a CPU limit, a wall-clock limit and a memory bound.
* **the disks** (`diskChecks`): the exact places of the points of `planeDisks`.

## Changes that the checks catch

Each rule was changed once in the library, and a check failed each time:

| Change | Caught by |
|---|---|
| `Canvas.anchorOffset` keeps a negative width | `widthChecks` (anchor) |
| `TextEngine.width` keeps a negative width | `widthChecks` |
| `Plane.labelBox`, `Plot.legendRows`, `Graph.plateSize`, `Graph.nodeSize` read the raw measure | `widthChecks` (one check each) |
| `Plane.titleFit` divides by a width that is not positive | `widthChecks` (title) |
| `Trust.wrapText` lets a line get narrower | `widthChecks` (caption) |
| `Picture.nodeBox` keeps a negative width | `widthChecks` (node of a picture) |
| `Trust.textChecked` never fails | `errorChecks` |
| a picture drops its text errors, or its warnings | `errorChecks` |
| a motion drops its text errors | `errorChecks` (motion) |
| the scale, the shift or the number of the glyphs of a character is not that of LeAnTeX | `placeChecks` |
| the `%` warning is dropped; Unicode scripts are not made formulas; a missing glyph is drawn as a box | `engineChecks` |
| the measure is not the engine's box; the box is not divided by `65536` | `engineChecks` |
| `Text.TeX.set` is a definition; an engine calls `setImpl`; a theorem uses `setImpl` | `#assert_typesetter_opaque` (`PILeanTest.Axioms`) |
| `@[figure]` accepts every `@[implemented_by]` constant | the fixtures of `PILeanTest.TrustBoundary` |

More changes, and the checks that catch them:

* the audit takes a project's copy of LeAnTeX for a library of its own: `AuditChecks` (group
  `boundary`)
* a picture does not check the texts of decorations or of small pictures, or a width that is not
  positive: `ruleChecks`
* a motion does not check its keys that are not stills: `ruleChecks`
* the opacity check scans no private theorem, no definition whose type is a proposition, only
  PILean's modules, or uses a deny-list: the planted fixtures of `PILeanTest.Axioms`,
  `packageChecks`
* an explorer, an animation or a motion drops its text warnings; a `%` after `\\` is no comment:
  `ruleChecks`
* Unicode scripts in formulas are rewritten; captions are split in formulas; bold is measured
  regular: `ruleChecks`
* `\href` and the other commands that write a link, a class, a style or an image are accepted, also
  through a macro, `\let` or a group (`labelSettings`): `ruleChecks`
* a graph is checked at the size of its SVG only: `ruleChecks`
* a graph sets each label at each reading: `PILeanTest.Bounds` (the slow engine)
* the copy of the relay check has no packages: `AuditRelay.identityChecks` (no network)
-/

open PILean PILean.Plot PILean.Text.TeX

namespace PILeanTest.TeX

/-- True if `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The style of a text at ten points. -/
def ten : TextStyle := { size := 10 }

/-- The setting of the default engine. -/
def setTex (s : String) (st : TextStyle := ten) : Except String TextSet :=
  match TextEngine.tex.set? with
  | some f => f s st
  | none => .error "no typesetter"

/-- True if the default engine refuses `s` with a reason that contains `why`. -/
def refused (s why : String) : Bool :=
  match setTex s with
  | .error m => has m why
  | .ok _ => false

/-- The width of `s` at ten points by the default engine. -/
def widthOf (s : String) : Option Rat := (setTex s).toOption.map (·.width)

/-- The checks of the engine. -/
def engineChecks : Array (String × Bool) :=
  let e := TextEngine.tex
  let w10 := e.measure "$x^2 + y^2$" 10
  let w20 := e.measure "$x^2 + y^2$" 20
  let shp := e.shape "Mass $m$" 20 1
  let bold := e.shape "Mass $m$" 20 1.5
  let fonts := LeAnTeX.Fonts.builtinFigure.get
  #[("engine: the box is LeAnTeX's box in sp divided by 65536, exactly",
      match fonts, setTex "$\\frac{a}{b} + \\sqrt{x}$" with
      | .ok f, .ok t => match LeAnTeX.measureLabel f "$\\frac{a}{b} + \\sqrt{x}$" with
        | .ok b => t.width = (b.width : Rat) / 65536 && t.height = (b.height : Rat) / 65536 &&
            t.depth = (b.depth : Rat) / 65536
        | .error _ => false
      | _, _ => false),
    ("engine: a formula has a width, which scales with the size",
      w10 > 0 && (w20 - 2 * w10).abs < 1e-3),
    ("engine: bold is set in another font", shp.fill != bold.fill),
    ("engine: shapes are outlines to fill, not strokes", shp.strokes.cmds.isEmpty &&
      !shp.fill.cmds.isEmpty),
    ("engine: the shape lies within the box, with the ascent and the descent",
      match shp.fill.bounds, setTex "Mass $m$" { size := 20 } with
      | some b, .ok t => b.x0 > -1 && b.x1 < Exact.toFloat t.width + 1 &&
          b.y0 > -Exact.toFloat t.height - 1 && b.y1 < Exact.toFloat t.depth + 1
      | _, _ => false),
    ("engine: not native, with an identity that names the revision",
      !e.native && has e.id leantexRevision),
    ("engine: a negative natural width is kept: a\\hspace{-2em}b is -618660 sp",
      widthOf "a\\hspace{-2em}b" == some (-618660 / 65536)),
    ("engine: a zero natural width is kept: \\hspace{0pt}", widthOf "\\hspace{0pt}" == some 0),
    ("engine: a line beyond \\maxdimen is refused",
      refused "\\rule{16000pt}{1pt}\\rule{1000pt}{1pt}" "maxdimen"),
    ("engine: a formula that breaks lines with \\\\ is refused", refused "$x\\\\y$" "breaks lines"),
    ("engine: typewriter text is refused with the fonts for figures",
      refused "\\texttt{x}" "No font"),
    ("engine: the engine with all fonts sets typewriter text",
      match TextEngine.texFull.set? with
      | some f => (f "\\texttt{x}" ten).isOk && TextEngine.texFull.id != e.id
      | none => false),
    ("engine: a source over LeAnTeX's limit is refused",
      (setTex (String.ofList (List.replicate 5000 'M'))).isOk == false),
    ("engine: \\hsize gives one overfull line and a warning, not a broken paragraph",
      match setTex "\\hsize=20pt aaaa bbbb cccc dddd", setTex "aaaa bbbb cccc dddd" with
      | .ok t, .ok u => t.warnings.any (has · "overfull") && t.height == u.height &&
          t.depth == u.depth
      | _, _ => false),
    ("engine: a character that no font has is refused, not drawn as a box",
      refused "snow ☃" "U+2603"),
    ("engine: a % without a backslash is a warning, \\% is not",
      match setTex "50% done", setTex "50\\% done" with
      | .ok t, .ok u => t.warnings.any (has · "comment") && u.warnings.isEmpty
      | _, _ => false),
    ("engine: Unicode superscripts are set as a formula",
      scriptsAsFormulas "10⁻³" == "10${}^{-3}$" &&
      match setTex "10⁻³" with
      | .ok t => t.warnings.isEmpty && t.width > 0
      | .error _ => false),
    ("engine: a paragraph width breaks the lines",
      match setTex "aaaa bbbb cccc dddd" { size := 10, width := some 40 } with
      | .ok t => t.width == 40 && t.depth > 10
      | .error _ => false),
    ("engine: a width that is not positive is refused",
      (setTex "x" { size := 10, width := some 0 }).isOk == false &&
        (setTex "x" { size := 0 }).isOk == false),
    ("engine: plain text, ligatures and the Unicode minus are set",
      (setTex "office −1.5").isOk && (setTex "fi ffl").isOk),
    ("engine: the slash of \\ne lies over its equals sign, not left of the label",
      -- the equals sign's ink is from 0.056 em to 0.722 em; the slash is centred on it
      match (e.shape "$\\ne$" 20 1).fill.bounds, (e.shape "$=$" 20 1).fill.bounds with
      | some n, some q => n.x0 ≥ q.x0 - 0.5 && n.x1 ≤ q.x1 + 0.5
      | _, _ => false),
    ("engine: a refused string is measured and drawn by the lettering, which does not fail",
      let rejected := "$\\frac{1}{"
      e.problem? rejected 16 != none &&
        e.measure rejected 16 == TextEngine.lettering.measure rejected 16 &&
        (e.shape rejected 16 1).strokes == (TextEngine.lettering.shape rejected 16 1).strokes),
    ("engine: a refused string over maxFallback characters is cut for the lettering",
      let long := String.ofList (List.replicate (maxFallback + 50) 'M') ++ "$x\\\\y$"
      e.measure long 10 == TextEngine.lettering.measure (fallbackText long) 10 &&
        (fallbackText long).length == maxFallback + 1),
    ("sans: Greek letters are drawn from the sans-serif math font",
      (TextEngine.texSans.shape "$\\zeta\\varphi$" 20 1).fill !=
        (e.shape "$\\zeta\\varphi$" 20 1).fill),
    ("sans: plain Latin text keeps its measure", TextEngine.texSans.measure "abc" 10 > 0),
    ("measure: the measure of a theme is the engine's box, at the theme's size",
      let m := Picture.Theme.light.measure e
      match setTex "$x$" { size := Picture.Theme.light.textSize } with
      | .ok t => m.text "$x$" none none == ⟨t.width, t.height, t.depth⟩
      | .error _ => false),
    ("measure: a text that cannot be set measures 0 × 0",
      (Picture.Theme.light.measure e).text "$x\\\\y$" none none == ⟨0, 0, 0⟩),
    ("measure: the height of x is the box of x",
      match setTex "x" { size := 10 } with
      | .ok t => (Picture.Theme.light.measure e).exHeight (some 10) == t.height
      | .error _ => false),
    ("measure: the lettering's measure is unchanged",
      (Picture.Theme.light.measure .lettering).exHeight (some 10) == 51 / 10),
    ("pieces: a tag names a group with a box, and the leaves have outlines",
      match e.pieces? with
      | some f => match f "$\\htmlId{lhs}{x^2} + y$" ten with
        | .ok ps =>
          (ps.find? (·.id == "#lhs")).any (fun p => p.group && p.box.1 < p.box.2.2.1) &&
            ps.any (fun p => !p.group && p.id == "y" && !p.outline.cmds.isEmpty) &&
            ps.all (fun p => p.group || !p.outline.cmds.isEmpty)
        | .error _ => false
      | none => false),
    ("pieces: a text that cannot be set has no pieces",
      match e.pieces? with
      | some f => (f "$x\\\\y$" ten).isOk == false
      | none => false)]

/-- The area of the contours of a path, with a sign for their direction, and its first moments. -/
def moments (p : Outline) : Float × Float × Float :=
  (p.flatten 0.001).foldl (init := (0, 0, 0)) fun acc c =>
    (List.range c.points.size).foldl (init := acc) fun (a, mx, my) i =>
      let p := c.points[i]!
      let q := c.points[(i + 1) % c.points.size]!
      let d := (p.x * q.y - q.x * p.y) / 2
      (a + d, mx + d * (p.x + q.x) / 3, my + d * (p.y + q.y) / 3)

/-- True if the text `s` at a hundred points has the same shape drawn whole and by its pieces
(whose outlines LeAnTeX places itself): the same bounds, the same area and the same first moments
of the area. -/
def pieceShapes (e : TextEngine) (s : String) : Bool :=
  match (e.pieces?.map fun f => (f s { size := 100 }).toOption).join with
  | some ps =>
    let whole := (e.shape s 100 1).fill
    let parts := ps.foldl (init := Outline.empty) fun out p => out.append p.outline
    let near := fun (x y : Float) => (x - y).abs < 0.05
    let (a, x, y) := moments whole
    let (a', x', y') := moments parts
    -- the moments are compared as a length: the size of the text is 100
    (match whole.bounds, parts.bounds with
      | some b, some c => near b.x0 c.x0 && near b.y0 c.y0 && near b.x1 c.x1 && near b.y1 c.y1
      | none, none => true
      | _, _ => false) &&
      near (a / 100) (a' / 100) && near (x / 10000) (x' / 10000) && near (y / 10000) (y' / 10000)
  | none => false

/-- Texts with every way in which a glyph, a rule or a path picture is placed: at its natural size,
fitted to a box, as several glyphs, slanted, mirrored, with a shadow, stretched, clipped, and
without a size. -/
def placedTexts : List String :=
  ["Mass $m$", "$x^2 + y_1 = \\frac{a}{b}$", "$a \\ne b \\not\\subset c \\notin D$",
    "$\\ldots \\cdots \\vdots \\ddots$", "$\\therefore \\because$",
    "$\\surd x \\shortmid \\nshortparallel$",
    "$\\sum_{i=1}^n \\int_0^1 \\prod \\bigcup$",
    "$\\sqrt{x} + \\sqrt{\\frac{a}{\\frac{b}{c}}}$",
    "$\\left(\\frac{\\frac{a}{b}}{\\frac{c}{d}}\\right) \\Bigg\\{ \\big|$",
    "$\\left\\{\\begin{array}{c}a\\\\b\\\\c\\\\d\\\\e\\\\f\\end{array}\\right\\}$",
    "$\\pmb{x \\cdots \\ne}$", "$\\reflectbox{$R \\ne \\cdots \\surd$}$",
    "$\\reflectbox{$\\overrightarrow{AB} \\underbrace{a+b+c}$}$",
    "$\\hat x \\vec v \\widehat{abc} \\overrightarrow{AB} \\underbrace{a+b+c}_n$",
    "$\\mathsf{\\Gamma x} \\mathscr{L} \\mathfrak{g} \\mathbb{R} \\Bbbk$",
    "$\\mathit{\\Gamma} \\boldsymbol{\\Gamma \\ne} \\thicksim$", "$a \\rule{1em}{0.2em} b$",
    "$a \\rule{-1em}{1em} b \\rule{1em}{-1em}$", "a\\rule{-1em}{1em}b"]

/-- The checks that a text is drawn where LeAnTeX places its pieces, with both default engines. -/
def placeChecks : Array (String × Bool) :=
  placedTexts.toArray.flatMap fun s =>
    #[(s!"places: drawn as its pieces: {s}", pieceShapes .tex s),
      (s!"places: drawn as its pieces, sans serif: {s}", pieceShapes .texSans s)]

/-- A plot whose title is `t`, drawn with the engine `e`. -/
def plotWith (t : String) (e : TextEngine := .tex) : Figure :=
  { title := t, style := { Style.light with text := e },
    panels := #[{ series := #[.function "$y$" (fun x => x) 0 1] }] }

/-- A text that LeAnTeX refuses. -/
def bad : String := "$x\\\\y$"

/-- True if every output of `os` is an error that names the text. -/
def allFail (os : Array Trust.Output) : Bool :=
  !os.isEmpty && os.all fun o => match o.bytes () with
    | .error m => has m "cannot be set"
    | .ok _ => false

/-- The checks that a text that cannot be set is an error of every output. -/
def errorChecks : Array (String × Bool) :=
  let tex : Style := { Style.light with text := .tex }
  let plane : Plane.Figure :=
    { width := 200, style := tex, items := #[Plane.Exact.label bad (Exact.Zeta5.ofInt 0) .auto] }
  let graph : Graph := Graph.ofRelation [1, 2] (fun a b => a < b) fun d =>
    if d == 1 then bad else "$y$"
  let pic : Picture Rat := { unit := some 10, elems := [Picture.node "A" bad] }
  let d := pic.drawing { engine := .tex }
  let ok : Picture Rat := { unit := some 10, elems := [Picture.node "A" "50% x"] }
  let dOk := ok.drawing { engine := .tex }
  let anim : Animation :=
    { width := 40, height := 20, duration := 0.1, fps := 10, text := .tex,
      frame := fun _ => .text bad ⟨2, 12⟩ 10 ⟨0, 0, 0, 255⟩ }
  let key := fun (l : String) => ({ plane with items := #[Plane.Exact.label l
    (Exact.Zeta5.ofInt 0) .auto] } : Plane.Figure)
  let motion : Plane.Motion :=
    { keys := #[key bad, key bad], captions := #["Before.", "After."],
      steps := #[Plane.MotionStep.idle], info := { title := "A still label" } }
  let motionOk : Plane.Motion := { motion with keys := #[key "$x$", key "$x$"] }
  #[("errors: a plot with a refused title has only failing outputs",
      allFail (Trust.ToOutputs.outputs (plotWith bad))),
    ("errors: the same plot with a title that can be set has outputs",
      (Trust.ToOutputs.outputs (plotWith "$y = x$")).all fun o => (o.bytes ()).isOk),
    ("errors: the lettering never refuses a text",
      (Trust.ToOutputs.outputs (plotWith bad .lettering)).all fun o => (o.bytes ()).isOk),
    ("errors: a plane figure with a refused label has only failing outputs",
      allFail (Trust.ToOutputs.outputs plane)),
    ("errors: a graph with a refused node name has only failing outputs",
      allFail (Trust.ToOutputs.outputs ({ graph, style := tex } : Trust.GraphFigure))),
    ("errors: an animation with a refused text has only failing outputs",
      allFail (Trust.ToOutputs.outputs anim)),
    ("errors: an explorer with a refused label in a frame has only failing outputs",
      let p : ExplorerParam Nat := { name := "k", values := #[0, 1], label := toString }
      allFail (Trust.ToOutputs.outputs (Explorer.family p fun k =>
        ExplorerFrame.ofPlane (key (if k == 1 then bad else "$x$"))))),
    ("errors: a motion with a refused label has only failing outputs",
      allFail (Trust.ToOutputs.outputs motion) &&
        (Trust.ToOutputs.outputs motionOk).any fun o => (o.bytes ()).isOk),
    ("errors: a picture with a refused node text has the error, and no file",
      d.errors.any (has · "cannot be set") && (Picture.toSvg pic { engine := .tex }).isOk == false),
    ("errors: the warnings of a picture's texts are the drawing's warnings",
      dOk.errors.isEmpty && dOk.warnings.any (has · "comment")),
    ("errors: the warnings of a plot's texts are problems of its SVG",
      match (Trust.ToOutputs.outputs (plotWith "50% of $x$"))[0]? with
      | some o => (o.problems ()).any (has · "comment") && (o.bytes ()).isOk
      | none => false),
    ("errors: a refused text is still drawn, as lettering, by the calls without errors",
      (plotWith bad).toSvg.length > 0 && TextEngine.tex.width bad 10 > 0)]

/-- The checks of the texts of decorations, widths of lines, keys that are not
stills, warnings of each kind of figure, graphs at the size of their PNG, scripts in formulas,
captions with formulas, bold widths and the commands that are refused. -/
def ruleChecks : Array (String × Bool) :=
  open Picture in
  let tex : Style := { Style.light with text := .tex }
  let deco : Picture Rat :=
    { unit := some 10, elems := [segment at(0, 0) at(4, 0) |>.decorate { kind := .text "a_b" }] }
  let marked : Picture Rat :=
    { unit := some 10, elems := [segment at(0, 0) at(4, 0) |>.decorate
        { kind := .markings [(1 / 2, .text bad)] }] }
  let zeroWidth : Picture Rat :=
    { unit := some 10, elems := [Picture.node "n" "hello world" |>.textWidth 0] }
  let narrow : Picture Rat :=
    { unit := some 10, elems := [Picture.node "n" "aaaaaaaaaa bbbbbbbbbb" |>.textWidth 5] }
  let key := fun (l : String) => ({ width := 200, style := tex,
                                     items := #[Plane.Exact.label l (Exact.Zeta5.ofInt 0) .auto] } :
    Plane.Figure)
  let moving : Plane.Motion :=
    { keys := #[key "$x$", key bad, key "$x$"], captions := #["A.", "B.", "C."],
      steps := #[Plane.MotionStep.idle, Plane.MotionStep.idle],
      keyOptions := #[{}, { still := false }, {}], info := { title := "t" } }
  let pct : Plane.Motion :=
    { keys := #[key "$x$", key "50% done"], captions := #["A.", "B."],
      steps := #[Plane.MotionStep.idle], info := { title := "t" } }
  let anim : Animation :=
    { width := 80, height := 20, duration := 0.1, fps := 10, text := .tex,
      frame := fun _ => .text "50% done" ⟨2, 12⟩ 10 ⟨0, 0, 0, 255⟩ }
  let ep : ExplorerParam Nat := { name := "k", values := #[0, 1], label := toString }
  let explorer := Explorer.family ep fun k =>
    ExplorerFrame.ofPlane (key (if k == 1 then "50% done" else "$x$"))
  let warnsOf := fun (os : Array Trust.Output) =>
    (os[0]?.map fun o => (o.problems ()).any (has · "comment")).getD false
  let wide := "a\\hspace{1000em}b"
  let graph : Graph := Graph.ofRelation [1, 2] (fun a b => a < b) fun d =>
    if d == 1 then wide else "$y$"
  let cap := "The point turns by $\\frac{2\\pi}{5}$ about $A$, so that $x^2 + y^2 = r^2$ holds."
  let lines := Trust.wrapText .tex Trust.sheetCaptionSize 200 cap
  #[("rules: a text along a path that LeAnTeX refuses is an error of the picture",
      ((deco.drawing {}).errors.any (has · "cannot be set")) && (Picture.toSvg deco).isOk == false),
    ("rules: a text of a marking that LeAnTeX refuses is an error of the picture",
      (marked.drawing {}).errors.any (has · "cannot be set")),
    ("rules: a text of a small picture that LeAnTeX refuses is an error of the picture",
      let withPic : Picture Rat :=
        { unit := some 10, pics := [("p", { body := [Picture.node "a" bad] })],
          elems := [segment at(0, 0) at(4, 0) |>.decorate
            { kind := .markings [(1 / 2, .pic "p")] }] }
      (withPic.drawing {}).errors.any (has · "cannot be set")),
    ("rules: a width of lines that is not positive is an error of the picture",
      (zeroWidth.drawing {}).errors.any (has · "width of its lines is not positive")),
    ("rules: the warnings of a text set in its width (an overfull line) are the drawing's",
      (narrow.drawing {}).warnings.any (has · "overfull")),
    ("rules: a refused label in a key that is not a still stops every output of the motion",
      allFail (Trust.ToOutputs.outputs moving)),
    ("rules: a refused label in a key of a picture of panels that is not a still stops every \
      output",
      let panels : Plane.MotionPanels :=
        { panels := #[{ title := "$p$", motion := { moving with info := {} } }],
          captions := #["A.", "B.", "C."], keyOptions := #[{}, { still := false }, {}],
          info := { title := "t" } }
      allFail (Trust.ToOutputs.outputs panels)),
    ("rules: the warnings of a motion's texts are problems of its animated SVG",
      warnsOf (Trust.ToOutputs.outputs pct)),
    ("rules: the warnings of an animation's texts are problems of its SVG",
      warnsOf (Trust.ToOutputs.outputs anim)),
    ("rules: the warnings of an explorer's texts are problems of its poster's SVG",
      warnsOf (Trust.ToOutputs.outputs explorer)),
    ("rules: a graph's texts are checked at the size of its PNG too",
      TextEngine.tex.problem? wide 11 == none && TextEngine.tex.problem? wide 22 != none &&
        allFail (Trust.ToOutputs.outputs
          ({ graph, style := { tex with nodeLabelSize := 11 }, scale := 2 } : Trust.GraphFigure))),
    ("rules: a graph whose labels are more than the typesetter's budget is an error that names \
      the lettering, and the lettering draws it",
      let many := Graph.ofRelation (List.range 30) (fun a b => b == a + 1) fun d => s!"$n_{d}$"
      let o : Graph.LayeredOptions := { maxTypesetLabels := 10 }
      let os := Trust.ToOutputs.outputs ({ graph := many, options := o, style := tex } :
        Trust.GraphFigure)
      !os.isEmpty && os.all (fun o => match o.bytes () with
        | .error m => has m "30 labels" && has m "text := .lettering"
        | .ok _ => false) &&
        let lettered : Trust.GraphFigure :=
          { graph := many, options := o, style := { tex with text := .lettering } }
        (Trust.ToOutputs.outputs lettered).all fun o => (o.bytes ()).isOk),
    ("rules: the DOT reader refuses a graph over the typesetter's budget before any label is set",
      let dot := "digraph { " ++ " ".intercalate ((List.range 20001).map fun k => s!"n{k};") ++
        " }"
      match Graph.layoutDot dot tex with
      | .error m => has m "20001 labels" && has m "text := .lettering"
      | .ok _ => false),
    ("rules: a graph's SVG over its byte cap and PNG over its pixel cap are errors",
      let small := Graph.ofRelation [1, 2] (fun a b => a < b) fun d => s!"$x_{d}$"
      let capped : Trust.GraphFigure :=
        { graph := small, style := tex, maxSvgBytes := 100, maxPixels := 100 }
      let os := Trust.ToOutputs.outputs capped
      let err := fun (i : Nat) => match os[i]? with
        | some o => match o.bytes () with
          | .error m => m
          | .ok _ => ""
        | none => ""
      has (err 0) "bytes, more than 100" && has (err 1) "pixels, more than 100"),
    ("rules: Unicode scripts inside a formula are left to the math layout",
      ["$x²$", "$a₁ + a₂$", "$e^{x²}$", "$\\text{x²}$", "$$x²$$", "\\(x²\\)", "\\[x²\\]",
        "$x \\text{ if $y²$ holds, z²}$", "$$x \\text{ if $y²$ holds, z²}$$"].all fun t =>
        TextEngine.tex.problem? t 10 == none && scriptsAsFormulas t == t),
    ("rules: Unicode scripts between two formulas are set as a formula",
      scriptsAsFormulas "$a$m²$b²$ $$c²$$s⁻¹" == "$a$m${}^{2}$$b²$ $$c²$$s${}^{-1}$" &&
        TextEngine.tex.problem? "$a$ m² $\\text{$b$}$ s⁻¹" 10 == none),
    ("rules: a caption is broken only at spaces outside its formulas",
      lines.size > 1 && lines.all (TextEngine.tex.problem? · Trust.sheetCaptionSize == none) &&
        lines.any (has · "$x^2 + y^2 = r^2$")),
    ("rules: a caption is broken only at spaces outside its groups in braces",
      Trust.captionWords "a \\textbf{two words} b" == #["a", "\\textbf{two words}", "b"] &&
        Trust.captionWords "a $$b + c$$ d \\(e + f\\) g" ==
          #["a", "$$b + c$$", "d", "\\(e + f\\)", "g"] &&
        Trust.captionWords "$a \\text{ if $b$ holds} + c$ d" ==
          #["$a \\text{ if $b$ holds} + c$", "d"] &&
        (Trust.wrapText .tex Trust.sheetCaptionSize 20 "a \\textbf{two words} b").any
          (has · "\\textbf{two words}")),
    ("rules: a bold text is measured in the bold face",
      match TextEngine.tex.set? with
      | some f => match f "The point P turns" { size := 15, bold := true },
          f "The point P turns" { size := 15 } with
        | .ok b, .ok r => TextEngine.tex.width "The point P turns" 15 1.3 ==
            Exact.toFloat b.width && b.width > r.width
        | _, _ => false
      | none => false),
    ("rules: commands that link, load or style outside the text are refused",
      ["$\\href{javascript:alert(1)}{x}$", "$\\includegraphics{/etc/passwd}$",
        "$\\htmlStyle{color:red}{x}$", "$\\htmlClass{a}{x}$", "$\\url{http://a}$"].all
          fun t => ((TextEngine.tex.problem? t 10).map (has · "not permitted")).getD false &&
        (TextEngine.tex.problem? "\\href{http://e}{x}" 10).isSome),
    ("rules: a macro, a definition, \\let or a group does not hide a refused command",
      ["$\\def\\h{\\href}\\h{http://a}{x}$", "\\def\\h{\\href}$\\h{http://a}{x}$",
        "$\\newcommand{\\h}{\\htmlClass}\\h{a}{x}$", "$\\let\\h=\\url\\h{http://a}$",
        "${{\\htmlStyle{color:red}{x}}}$", "$\\mathbf{\\includegraphics{a.png}}$"].all fun t =>
          (TextEngine.tex.problem? t 10).isSome &&
        labelSettings.math.refuseUntrusted && !labelSettings.math.trust),
    ("rules: \\htmlId and an escaped command name are accepted",
      TextEngine.tex.problem? "$\\htmlId{a}{x}$" 10 == none &&
        TextEngine.tex.problem? "a\\\\href" 10 == none),
    ("rules: \\% after a line break starts a comment, \\% alone does not",
      !(commentWarning "a\\\\% b").isEmpty && (commentWarning "a\\% b").isEmpty)]

/-- An engine whose every width is `-50`. -/
def negative : TextEngine := { TextEngine.lettering with measure := fun _ _ => -50 }

/-- The checks that every reader of a width takes a negative width as zero. -/
def widthChecks : Array (String × Bool) :=
  let st : Style := { Style.light with text := negative }
  let (box, _) := Plane.labelBox st "x" 10 4 .above
  #[("width: TextEngine.width takes a negative or NaN width as zero",
      negative.width "x" 10 == 0 &&
        ({ negative with measure := fun _ _ => (0 : Float) / 0 } : TextEngine).width "x" 10 == 0),
    ("width: the anchor of the canvas does not move a text of negative width",
      [Svg.Anchor.start, .middle, .finish].all (Canvas.anchorOffset · (-50) == 0) &&
        Canvas.anchorOffset .finish 50 == -50),
    ("width: the box of a plane label is never inverted", box.x0 ≤ box.x1 && box.y0 ≤ box.y1),
    ("width: the title of panels fits at the size of the style",
      Plane.titleFit st "x" 100 == (st.panelTitleSize, true) &&
        Plane.titleFit st "x" (-10) == (st.panelTitleSize, false)),
    ("width: a legend entry of negative width keeps its row, and the entries go right",
      match legendRows st #[("a", default), ("b", default), ("c", default)] 1000 with
      | #[row] => (row.map (·.1)) == #[0, st.swatch + 6 + st.legendGap,
          2 * (st.swatch + 6 + st.legendGap)]
      | _ => false),
    ("width: the plate of an edge label is never narrower than its padding",
      (Graph.plateSize st "x").1 ≥ 10),
    ("width: the box of a graph node is never narrower than its least width or its padding",
      let o : Graph.LayeredOptions := {}
      (Graph.nodeSize st o { label := "x" }).1 ≥ o.minNodeWidth &&
        (Graph.nodeSize st { o with minNodeWidth := 0 } { label := "x" }).1 ≥
          2 * o.nodePadding),
    ("width: the box of a node of a picture takes a negative width as zero",
      let m : Picture.Measure :=
        { text := fun _ _ _ => ⟨-50, 8, 2⟩, innerSep := 3, dotRadius := 2,
          exHeight := fun _ => 4 }
      let b := Picture.nodeBox m { text := "x" }
      b.halfWidth == 3 && b.textHalfWidth == 0),
    ("width: a caption's line never gets narrower as it grows",
      let w : TextEngine := { TextEngine.lettering with
        measure := fun s size => if has s "neg" then -100 else TextEngine.lettering.measure s size }
      Trust.wrapText w 10 1000 "a b neg c" == #["a b", "neg c"] &&
        Trust.wrapText .lettering 10 1000 "a b c" == #["a b c"])]

/-- The trust checks: the engine's identity and the fingerprints. -/
def trustChecks : Array (String × Bool) :=
  let e := TextEngine.tex
  let fig : Figure := plotWith "$y$"
  let plain : Figure := plotWith "y" .lettering
  let outs := Trust.ToOutputs.outputs fig
  let src : Trust.SourceData :=
    { module := "M", decl := "d", file := "M.lean", line := 1, column := 0,
      sourceHash := String.ofList (List.replicate 64 'a') }
  let entry : Trust.FigureEntry := { src with outputs := fun _ => outs }
  let fp := fun (o : Trust.Output) => (entry.source o).fingerprint
  #[("trust: the identity names every font file of the set with its SHA-256",
      LeAnTeX.Fonts.figureFiles.all fun f => has e.id f.name && has e.id f.sha256),
    ("trust: the identity is that of LeAnTeX's verified identity",
      match LeAnTeX.Fonts.verifiedIdentity LeAnTeX.Fonts.figureFiles with
      | .ok v => has e.id v
      | .error _ => false),
    ("trust: the sans-serif engine has its own identity", TextEngine.texSans.id != e.id),
    ("trust: outputs record the engine", outs.all (·.textEngine == e.id) &&
      (Trust.ToOutputs.outputs plain).all (·.textEngine.isEmpty)),
    ("trust: the renderer of the engine is not the lettering's",
      Trust.rendererWith e.id != Trust.rendererId && Trust.rendererWith "" == Trust.rendererId),
    ("trust: the fingerprint covers the engine",
      match outs[0]? with
      | some o => fp o != fp { o with textEngine := e.id ++ "x" } &&
          fp o != fp { o with textEngine := "" }
      | none => false)]

/-- The disk labels keep their positions and contrast on both fills, for both math fonts.
Replacing the two roles with the colors of their construction lines must lose contrast. -/
private def diskChecks : Array (String × Bool) :=
  let e := TeXExamples.chordEnd
  let a := TeXExamples.leftCentre
  let b := TeXExamples.rightCentre
  let r2 := TeXExamples.radius.radicand
  #[("planeDisks: E is on the left circle and inside the right disk, and -E the other way round",
      (e - a).normSq == r2 && Exact.QSqrt.lt (e - b).normSq r2 &&
        (-e - b).normSq == r2 && Exact.QSqrt.lt (-e - a).normSq r2)] ++
  TeXExamples.planes.flatMap fun (name, f) =>
    let placed := f.autoPlaced
    let labels := placed.leaves.filterMap fun lf => match lf.geom with
      | .label _ _ side (some offset) => some (side, offset)
      | _ => none
    let lines := { placed with items := placed.items.map fun (it : Plane.Item) => match it with
      | .shape (.label ..) l _ => match l.tone with
        | .role "step label" => it.accent 2
        | .role "radius label" => it.faint
        | _ => it
      | _ => it }
    let contrasts := lines.problems.filter (·.kind == .lowContrast)
    #[(s!"{name} meets the layout and contrast checks", placed.problems.isEmpty),
      (s!"{name} label positions",
        match labels with
        | #[(.aboveRight, a), (.left, b), (.aboveRight, c), (.toward angle, d),
            (.aboveRight, e), (.belowLeft, g)] =>
          [a, b, c, d, e, g] == [6, 6, 6, 15, 10, 6] && (angle + 1.400936).abs < 1e-6
        | _ => false),
      (s!"{name} detects construction colors on labels",
        contrasts.any (·.items == #[12]) &&
        (f.style.plane.onDark || contrasts.any (·.items == #[10])))]

/-- All pure checks. -/
def checks : Array (String × Bool) :=
  engineChecks ++ placeChecks ++ errorChecks ++ ruleChecks ++ widthChecks ++ trustChecks ++
    diskChecks

/-- Compares the gallery of `TeXExamples` with `examples/` (or rewrites it with `update`). -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r : Array (String × Bool) := #[]
  let first := TeXExamples.files
  let again := TeXExamples.files
  for i in [0:first.size] do
    let (name, bytes) := first[i]!
    let f := System.FilePath.mk "examples" / name
    let second : Except String ByteArray := (again[i]?.map (·.2)).getD (.error "missing")
    match bytes, second with
    | .ok b, .ok b2 =>
      r := r.push (s!"tex: deterministic: {name}", b == b2)
      if update then
        IO.FS.writeBinFile f b
      else
        let old ← try IO.FS.readBinFile f catch _ => pure .empty
        r := r.push (s!"tex: golden: {name}", old == b)
      if name.endsWith ".svg" then
        let svg := String.fromUTF8! b
        let s : Trust.Source :=
          { module := "PILeanTest.TeXExamples", decl := "basel",
            file := "PILeanTest/TeXExamples.lean", line := 1, column := 0,
            version := PILean.version }
        r := r.push (s!"tex: svg: {name} has no text element and is inert",
          !has svg "<text" && Svg.isInert svg &&
            (match Trust.withSourceSvg svg s with | .ok t => Svg.isInert t | .error _ => false))
    | _, _ => r := r.push (s!"tex: golden: {name} drawn", false)
  return r

/-- `leantexRevision` against the pins of `lake-manifest.json` and `lakefile.lean`. -/
def pinChecks : IO (Array (String × Bool)) := do
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let lakefile ← IO.FS.readFile "lakefile.lean"
  return #[("pin: lake-manifest.json has the revision of LeAnTeX",
      has manifest s!"\"rev\": \"{leantexRevision}\""),
    ("pin: lakefile.lean requires the revision of LeAnTeX",
      has lakefile s!"\"{leantexRevision}\"")]

/-- A hostile label case: the probe's kind, the start of the expected output, the memory bound in
bytes and the CPU bound in milliseconds. -/
structure Case where
  /-- The kind `pilean-tex-probe` is given. -/
  kind : String
  /-- The start of the expected output. -/
  expect : String := "ok"
  /-- The bound on peak memory. -/
  maxRss : Nat := 768 <<< 20
  /-- The bound on user CPU time. -/
  maxUserMs : Nat := 20000

/-- The hostile labels (`PILeanTest/TeXProbe.lean` makes them). -/
def cases : Array Case :=
  #[{ kind := "recursive-macro" }, { kind := "newcommand-bomb" }, { kind := "math-macro" },
    { kind := "deep-groups" }, { kind := "deep-scripts" }, { kind := "deep-fractions" },
    { kind := "long" }, { kind := "too-long" }, { kind := "huge-rule" },
    { kind := "huge-math-size" }, { kind := "unbalanced" }, { kind := "controls" },
    { kind := "markup" }, { kind := "many-formulas" }]

/-- Runs every hostile case in a child under limits; each passes when the child ends in time with
`ok`, an inert SVG and consistent errors, within its memory and CPU bounds. -/
def boundChecks : IO (Array (String × Bool)) := do
  let scratch ← IO.FS.createTempDir
  let mut r := #[]
  try
    for c in cases do
      let run ← PILeanTest.Bounds.runLimited "pilean-tex-probe" #[c.kind] 60 120000 scratch
      let mem := match run.rss with
        | some m => s!"{m / 1048576} MiB (bound {c.maxRss / 1048576} MiB)"
        | none => "memory not measured"
      let cpu := match run.userMs with | some t => s!"{t} ms" | none => "?"
      IO.println s!"bounds: tex {c.kind}: {run.out}; {mem}; user {cpu}"
      let ok := run.status == some 0 && run.out.startsWith c.expect &&
        has run.out "inert true" && has run.out "errors true" &&
        (run.rss.map (fun m => decide (m ≤ c.maxRss))).getD true &&
        (run.userMs.map (fun t => decide (t ≤ c.maxUserMs))).getD true
      r := r.push (s!"bounds: tex {c.kind}", ok)
  finally
    IO.FS.removeDirAll scratch
  return r

/-- `pilean-info --fonts DIR` prints the notice and writes the fonts of the program, each with the
SHA-256 of LeAnTeX's manifest, the license texts and the notice. -/
def fontChecks : IO (Array (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  try
    let exe := ((← IO.appPath).parent.getD ".") / "pilean-info"
    let r ← IO.Process.output { cmd := exe.toString, args := #["--fonts", dir.toString] }
    let mut same := true
    for f in LeAnTeX.Fonts.figureFiles do
      let b ← try IO.FS.readBinFile (dir / f.name) catch _ => pure .empty
      unless LeAnTeX.Fonts.sha256 b == f.sha256 do same := false
    let licenses ← LeAnTeX.Fonts.licenseTexts.allM fun (n, t) => do
      return (← try IO.FS.readFile (dir / n) catch _ => pure "") == t
    let notice ← try IO.FS.readFile (dir / "README.txt") catch _ => pure ""
    let full ← IO.Process.output { cmd := exe.toString, args := #["--fonts-full"] }
    return #[("fonts: pilean-info --fonts-full prints the notice of the nineteen files",
        full.exitCode == 0 && has full.stdout "NewCMMono10-Book.otf" &&
          has full.stdout "NewCM10-Book.otf" && has full.stdout "GUST Font License" &&
          !has r.stdout "NewCMMono10-Book.otf"),
      ("fonts: pilean-info --fonts prints the notice of the fonts",
        r.exitCode == 0 && has r.stdout "New Computer Modern, version 8.1.1" &&
          has r.stdout "GUST Font License" && has r.stdout "LaTeX Project Public License"),
      ("fonts: pilean-info --fonts DIR writes each font with its SHA-256, the license texts \
        and the notice", same && licenses && notice == fontReadme LeAnTeX.Fonts.figureFiles &&
          has notice "GUST license except")]
  finally
    IO.FS.removeDirAll dir

/-- `#assert_typesetter_opaque Foo` in a package of its own, outside PILean's modules: a theorem of
the module `Foo.A` that depends on the implementation of the measure is reported when `Foo.B`
runs the check, and a module that does not depend on it passes. -/
def packageChecks : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("opacity: a package of its own is checked (LEAN is not set)", false)]
  let dir ← IO.FS.createTempDir
  try
    let path := ((← IO.getEnv "LEAN_PATH").getD "")
    let sep := toString System.SearchPath.separator
    let env := #[("LEAN_PATH", some s!"{dir / "out"}{sep}{path}")]
    let dyn ← PILeanTest.Bounds.leantexDynlibArgs
    IO.FS.createDirAll (dir / "src" / "Foo")
    IO.FS.createDirAll (dir / "out" / "Foo")
    let impl := "PILean.Text.TeX.setImpl LeAnTeX.Fonts.builtinFigure .roman \"x\" { size := 10 }"
    IO.FS.writeFile (dir / "src" / "Foo" / "A.lean")
      s!"import PILean\n/-- A theorem on the implementation. -/\n\
        theorem Foo.bad : {impl} = {impl} := rfl\n"
    IO.FS.writeFile (dir / "src" / "Foo" / "Clean.lean")
      "import PILean\n/-- A theorem on the engine. -/\n\
        theorem Foo.good : PILean.TextEngine.tex.id = PILean.TextEngine.tex.id := rfl\n"
    for (m, f) in [("A", "B"), ("Clean", "C")] do
      IO.FS.writeFile (dir / "src" / "Foo" / s!"{f}.lean")
        s!"import Foo.{m}\nimport PILean.Trust.Opacity\n#assert_typesetter_opaque Foo\n"
    let run := fun (args : Array String) => IO.Process.output
      { cmd := lean, cwd := dir / "src", env, args := dyn ++ #["--root=."] ++ args }
    let a ← run #["-o", (dir / "out" / "Foo" / "A.olean").toString, "Foo/A.lean"]
    let b ← run #["Foo/B.lean"]
    let c0 ← run #["-o", (dir / "out" / "Foo" / "Clean.olean").toString, "Foo/Clean.lean"]
    let c ← run #["Foo/C.lean"]
    return #[("opacity: a theorem of another package on the implementation of the measure is \
        reported when that package runs the check",
        a.exitCode == 0 && b.exitCode != 0 && has b.stdout "the statement Foo.bad depends on"),
      ("opacity: a theorem of another package on the engine passes the check",
        c0.exitCode == 0 && c.exitCode == 0)]
  finally
    IO.FS.removeDirAll dir

/-- Every check of this module with effects (the goldens updated with `update`). -/
def ioChecks (update : Bool) : IO (Array (String × Bool)) := do
  let g ← goldenChecks update
  if update then return g
  return g ++ (← pinChecks) ++ (← fontChecks) ++ (← packageChecks) ++ (← boundChecks)

end PILeanTest.TeX
