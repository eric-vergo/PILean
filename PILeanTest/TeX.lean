/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Text.TeXFull
import PILean.Picture
import PILean.Trust.Figure
import PILeanTest.Bounds
import PILeanTest.SpecMutations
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
  fonts, each with the SHA-256 of LeAnTeX's manifest, and the license texts.
* **the pin** (`pinChecks`): `leantexRevision` is the revision of `lake-manifest.json` and
  `lakefile.lean`.
* **bounds** (`boundChecks`): hostile labels drawn by `pilean-tex-probe` in child processes under
  a CPU limit, a wall-clock limit and a memory bound.
* **the specification** (`planeMutations`): each change to `planeDisks` breaks `planeDisks_spec`.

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
| the `%` warning is dropped; Unicode scripts are not made formulas; a missing glyph is drawn as a box | `engineChecks` |
| the measure is not the engine's box; the box is not divided by `65536` | `engineChecks` |
| `Text.TeX.set` is a definition; an engine calls `setImpl`; a theorem uses `setImpl` | `#assert_typesetter_opaque` (`PILeanTest.Axioms`) |
| `@[figure]` accepts every `@[implemented_by]` constant | the fixtures of `PILeanTest.TrustBoundary` |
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

/-- All pure checks. -/
def checks : Array (String × Bool) := engineChecks ++ errorChecks ++ widthChecks ++ trustChecks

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

/-- Changes to `planeDisks` that `planeDisks_spec` must catch. -/
def planeMutations : Array PILeanTest.SpecMutations.SpecMutation :=
  let file : System.FilePath := "PILeanTest" / "TeXExamples.lean"
  let anchor := "def planeItems : Array Plane.Item :="
  #[{ file, anchor, what := "the point E is not drawn", spec := "planeDisks_spec",
      edits := [("pointE, pointNegE,", "pointNegE,")] },
    { file, anchor, what := "the label $E$ is at -E", spec := "planeDisks_spec",
      edits := [("Plane.Exact.label \"$E$\" chordEnd", "Plane.Exact.label \"$E$\" (-chordEnd)")] },
    { file, anchor, what := "the radius from -1 to E is not dashed", spec := "planeDisks_spec",
      edits := [("|>.faint |>.dashed", "|>.faint")] },
    { file, anchor := "def pointNegE : Plane.Item :=", spec := "planeDisks_spec",
      what := "the point -E records being on the left circle",
      edits := [("\"the right circle\"", "\"the left circle\"")] },
    { file, anchor := "def planeDisks : Plane.Figure", spec := "planeDisks_spec",
      what := "the figure is drawn 520 pixels wide",
      edits := [("width := 480", "width := 520")] },
    { file, anchor := "def planeDisks : Plane.Figure", spec := "planeDisks_spec",
      what := "the figure gains a title",
      edits := [("items := planeItems }",
        "items := planeItems, info := { title := \"Two disks\" } }")] }]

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
    let notice ← try IO.FS.readFile (dir / "NOTICE.txt") catch _ => pure ""
    return #[("fonts: pilean-info --fonts prints the notice of the fonts",
        r.exitCode == 0 && has r.stdout "New Computer Modern, version 8.1.1" &&
          has r.stdout "GUST Font License" && has r.stdout "LaTeX Project Public License"),
      ("fonts: pilean-info --fonts DIR writes each font with its SHA-256, the license texts \
        and the notice", same && licenses && notice == fontNotice)]
  finally
    IO.FS.removeDirAll dir

/-- Every check of this module with effects (the goldens updated with `update`). -/
def ioChecks (update : Bool) : IO (Array (String × Bool)) := do
  let g ← goldenChecks update
  if update then return g
  return g ++ (← pinChecks) ++ (← fontChecks) ++ (← boundChecks) ++
    (← PILeanTest.SpecMutations.checkAll planeMutations)

end PILeanTest.TeX
