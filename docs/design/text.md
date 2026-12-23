# Text in figures: LeAnTeX, measured boxes and what a theorem can say

Every text of a figure (the text of a node, a label, a title, an axis label, a tick label, a
legend entry, a caption) is a short text of LaTeX with formulas in `$…$`. PILean sets it with
LeAnTeX by default and draws the outlines of its glyphs. This note gives the design, the rules for
widths and errors, and the limits of the theorems about text.

## The engine

`PILean.TextEngine` is the interface of a typesetter. It has two kinds of implementations:

| | Typesetter | Estimator |
|---|---|---|
| Engine | `TextEngine.tex` (default), `texSans`, `texFull` (`PILean.Text.TeX`, `PILean.Text.TeXFull`) | `TextEngine.lettering` (single-stroke lettering) |
| Box | exact: LeAnTeX's box in scaled points divided by `65536` (`TextEngine.set?`) | `measure`, and `ascent` and `descent` as fractions of the size |
| Failure | a text can be refused, with LeAnTeX's reason | never |
| Pieces | named glyphs and groups (`TextEngine.pieces?`) | none |
| Strings | LaTeX | plain text (`plainText` reads simple LaTeX as plain text) |

The lettering stays selectable: put `engine := .lettering` in the options of a picture
(`Picture.DrawOptions`) or `text := .lettering` in the style of a plot, plane figure, graph,
explorer, animation or motion (`Style.text`).

### The fonts

`TextEngine.tex` uses LeAnTeX's fonts for figures (`LeAnTeX.Fonts.builtinFigure`: the roman faces
of New Computer Modern in the 8-point and 10-point designs, the sans-serif faces and the math
fonts, 15 files). The bytes of the files are part of the program, checked against the SHA-256 of
LeAnTeX's manifest when they are first read. A figure needs no font file, and its SVG, PDF and PNG
files have the glyphs as outlines: they need no font either. Typewriter text needs the
typewriter faces: `TextEngine.texFull` (`import PILean.Text.TeXFull`, `LeAnTeX.Fonts.builtinFull`).

**Packages that precompile their modules.** LeAnTeX's library `LeAnTeXFonts` has every module
below `LeAnTeXFonts` (its lakefile's `globs`), so its shared library holds the code of every font
module, the fonts for figures and the full set included. A package that precompiles its modules
and imports PILean (Verso Blueprint, in `verso/`) loads that library with PILean's; PILean links
no font module itself.

The identity of an engine (`TextEngine.id`, which the fingerprint of every output covers through
`Trust.rendererWith`) names the LeAnTeX revision, the identity of the build's record of LeAnTeX
(`Trust.leantexIdentity`: the SHA-256 of its sources, fonts and `.olean` files, computed from the
bytes when PILean is built), and the name and SHA-256 of each font file as that record gives it. It
is computed without reading the fonts at run time: the fonts that set a text are the bytes of
LeAnTeX's manifest, or no text is set, and a font whose recorded hash differs from the manifest's is
named `unchecked`.

### Size, bold, width

A text at the size `s` (points in a picture, pixels in the other kinds) is set in the font of the
size `s` points: `65536 s` scaled points, rounded. A weight above `TextEngine.boldWeight` is bold,
and its width is measured in the bold face (`TextEngine.width`), as it is drawn.
Without a width, the lines end only at forced breaks (`\\`, `\break`) and at the ends of
paragraphs; `\hsize`, `\parshape` and a hanging indentation do not break lines and give one
overfull line with a warning. With a width (`StyleDelta.textWidth` in a picture), the text is a
paragraph of that width and its box has that width.

### What LeAnTeX's text layer changes in a text

* A run of Unicode superscript or subscript signs outside a formula (`10⁻³`, as tick labels of
  logarithmic axes write) is set as a script of a formula (`Text.TeX.scriptsAsFormulas`); the
  fonts of the text have glyphs for few of these signs. Inside a formula (`$x²$`, `$a₁$`) the math
  layout reads them itself.
* A `%` after an even number of backslashes (none, or `\\`, a line break) starts a comment: the
  rest of the line is not set. Such a text has a warning (`Text.TeX.commentWarning`). Write `\%`
  for a percent sign.
* The commands that write a link, a class, a style or an image into the output (`\href`, `\url`,
  `\includegraphics`, `\htmlClass`, `\htmlStyle`) are errors: LeAnTeX refuses them after it
  expands the macros (`LeAnTeX.Settings.refuseUntrusted`, `Text.TeX.labelSettings`), so a macro
  (`\def`, `\newcommand`, `\let`) or a group does not hide them. `\htmlId` and `\htmlData` name
  pieces and are accepted. `\class`, `\cssId` and `\style` are not commands of LeAnTeX: they are
  errors as any undefined command is.
* `_`, `^`, `&`, `#` and `\` have their meanings of LaTeX: `x_1` outside a formula is refused
  ("Missing $ inserted"). Write `$x_1$`.

## Widths: zero and negative

LeAnTeX sets a text at its natural width, which can be zero (`\hspace{0pt}`, an empty text) or
negative (`a\hspace{-2em}b` is `-618660` sp wide at ten points): the ink is then outside the box.
The measure of a picture keeps that width (`Theme.measure`). Every reader of a width takes a
negative width as zero:

| Reader | Behavior with a width `w < 0` |
|---|---|
| `TextEngine.width` (the width that the figure kinds read) | `0`; also for a width that is not a number |
| `Picture.nodeBox` | the box of the node is that of a text of width `0`, never narrower than its inner separations |
| `Picture.Impl.Cx.textBox` (the drawing of a picture) | `0` |
| `Canvas.anchorOffset` | `0` for every anchor: the text starts at its point, never on the wrong side |
| `Plane.labelBox` | a box of width `0` about the point, never inverted |
| `Plane.titleFit` | the title fits at the size of the style when the room is not negative; no division by a width that is not positive |
| `Plot.legendRows`, the tick labels of plots | `0` |
| `Graph.nodeSize`, `Graph.plateSize`, the room of a cluster's name (`Graph.Layered`) | `0`, so the least size or the padding |
| `Trust.wrapText` (captions of a contact sheet) | a word that would make the line narrower starts a new line: the measure of a line never falls as it grows |

`PILeanTest.TeX.widthChecks` tests each row with an engine whose every width is `-50`.

## Errors and warnings

A text that the engine cannot set is an error, never a text that is left out:

* a picture: an error of the drawing (`Drawing.errors`), so `Picture.toSvg`, `toPdf` and `toPng`
  give the error and no file. Its texts are those of its nodes, its labels, its decorations (a
  text along a path, the texts of markings) and its small pictures (`Impl.markTexts`), each with
  the width of its lines; a width that is not positive is an error too;
* a plot, plane figure, diagram, graph, explorer, animation and motion: every output of the figure
  is an error (`Trust.textChecked`), so `pilean-build` and the pages do not write the figure. A
  graph is checked at the size of its SVG and at that of its PNG; a motion at every key, a still
  or not, and on its contact sheet;
* the functions without errors (`Figure.toSvg`, `Graph.toSvg`, …) draw such a text with the
  lettering, so a program that calls them directly sees the text, not a gap.

Some reasons: a source that is longer, deeper or costlier than the limits of
`LeAnTeX.Label.settings`; a line at or beyond `\maxdimen`; a formula that breaks lines with `\\`
outside an environment (`$x\\y$`); typewriter text with the fonts for figures; text with
`_` outside a formula; fonts whose bytes are not those of the manifest.

A character that no font has is an error too, as for the lettering: no box is drawn in its place.

Warnings (an overfull line, a `%` comment) are the problems of the SVG output of plots, plane
figures, diagrams, graphs, explorers (the poster), animations and motions (the animated SVG),
which `pilean-build` reports. A picture has them in its drawing (`Drawing.warnings`); pictures
have no outputs of a build yet (package T1), so nothing reports them there.

## Pieces

`TextEngine.pieces?` gives the pieces of a text (`LeAnTeX.Label.pieces`): each glyph (a leaf, with
its outline) and each group of a formula (a fraction, a base with its scripts, a number, a tag),
with an id, the index of its group, its source text and its box, in the unit of the size with
`y` down from the baseline origin. Ids are `#name` for `\htmlId{name}{…}`, the source text (`x`,
`x#2` for the second `x`), or `@path` for a position. A tag is the only id that no other edit of
the formula changes; a symbol that a macro builds (`\neq`) has a source text, the pieces inside it
have positions only. The animation of formulas uses the pieces (part id to box and outline); this
package does not animate them.

## What a theorem can and cannot say about text

Resolution takes the measure as a parameter (`Picture.Measure`). The theorems of the picture core
and of the figure kinds hold for every measure: they say where a node is, what its text is, which
anchors its edges use, for any box that a typesetter gives.

The measure of LeAnTeX is opaque to the kernel. `Text.TeX.set` and `Text.TeX.pieces` are opaque
constants (`implemented_by` LeAnTeX in compiled code), so:

* a proof cannot unfold them: no `rfl`, `decide` or `simp` can compute a box of LeAnTeX, and no
  proof makes the kernel run the typesetter;
* a theorem can mention them (a theorem for every measure, applied to the measure of a theme with
  `TextEngine.tex`), but it learns nothing about the boxes from them;
* `#assert_typesetter_opaque PILean PILeanTest` (in `PILeanTest.Axioms`, from
  `PILean.Trust.Opacity`) fails the build if one of them is not opaque, if a default engine
  reaches LeAnTeX other than through them and the reading of its fonts, or if a statement of the
  modules named depends on any constant of LeAnTeX other than its types and the identity data of
  its fonts (`leantexAllowed`), in its type or its proof, through definitions to any depth. A
  statement is a theorem (a private one too) or a definition whose type is a proposition (an
  instance of a class of propositions too). The search follows every module that imports LeAnTeX,
  so a theorem of another package is found; it stops at the opaque constants and the default
  engines. The Mathlib package runs it on its own modules, and so must every package that wants
  the guard for its theorems.

So a theorem can state:

* the text of a node or a label, as written (`Picture.textOf?_resolve`);
* positions that hold for every measure (a node placed at a point is there);
* positions as functions of the measured boxes (a node right of another is at the other's border
  plus the boxes' half widths), with the box left as a variable.

A theorem cannot state:

* the size of a box of LeAnTeX, or a position that depends on one with its value;
* that a text is set without error, or without warning;
* anything about the glyphs, their outlines, the fonts, or the pixels.

The standing of a figure is about its data and its positions; its glyphs are an illustration.

## Costs

LeAnTeX sets a short label in about half a millisecond to two milliseconds of compiled code; the
fonts are read once per process (about a quarter to a half of a second). A figure sets each of its
texts once: a picture and a graph prepare a table of their texts before their layout
(`TextEngine.prepare`, `Picture.Impl.preparedEngine`, `Graph.prepared`), and the measure, the
shapes, the anchors and the checks read it. Plots, plane figures, explorers, animations and
motions do not prepare a table: their texts are few, and are set again by each reading.

Large graphs, measured on an Apple M2 Ultra (`pilean-probe`; the lettering for comparison):

| Graph | LeAnTeX | Lettering |
|---|---|---|
| 20,000 nodes, 40,000 edges | 14.3 s, 0.92 GB, SVG 115 MB | 6.2 s, 0.21 GB, SVG 24 MB |
| 60,000 nodes, 120,000 edges | 39.3 s, 3.0 GB, SVG 392 MB | — |
| DOT, 200,000 isolated nodes (the reader's cap) | 150 s, 15.2 GB, SVG 2.16 GB | 9.4 s, 0.70 GB, SVG 105 MB |

The SVG holds the outline of every glyph, which makes it about five times as large as the
lettering's. The engine is the caller's choice: for large or untrusted graphs, such as a DOT file
from elsewhere, select the lettering (`text := .lettering`). `lake test` bounds the default engine
on the graph of 20,000 nodes (`PILeanTest.Bounds`).

## Workspaces

Each Lake workspace of the repository (`manual`, `verso`, `verso/manual`, `verso/example`,
`with-mathlib`) builds its own copy of LeAnTeX in its `.lake/packages/leantex`. Their `.olean` files
are equal, but their shared libraries are not (they hold the path of their folder), and Lake counts
the shared libraries of LeAnTeX, which are precompiled, in the trace of each module of PILean that
imports LeAnTeX. PILean's build folder is shared by the workspaces, so a build in another
workspace builds those modules (about 80) again. Sharing one copy of LeAnTeX between the
workspaces would avoid it; Lake gives each workspace its own folder of packages.

## What a project that uses PILean needs

1. A `leantex` entry in its `lake-manifest.json` (`lake update pilean`). A workspace has one
   LeAnTeX: PILean requires the revision that its `lakefile.lean` names, and Verso Blueprint
   requires `be3eb1be…`; choose deliberately (PILean's workspaces take PILean's). PILean's build
   fails when LeAnTeX's folder is at another commit than the manifest names (`leantexBuild`).
2. Every text is LaTeX: `_ ^ & # \ $ { }` have their meanings, and a wrong use is an error; a `%`
   cuts the rest of its line (with a warning). A project that must keep its pictures byte for byte
   sets `text := .lettering` in its styles and `engine := .lettering` in the options of its
   pictures.
3. The reader's audit reads the project's own copy of LeAnTeX as `not used`, as its copy of PILean.
4. `#assert_typesetter_opaque` on its own modules, for the guard of its theorems.
5. A program that it gives to other people holds 15 to 19 font files and must show their notice
   (`Text.TeX.fontNotice`, `writeFonts`; `THIRD-PARTY.md`).
6. A `lean` process that it starts itself (`lean --run`) loads LeAnTeX's precompiled libraries
   (`--load-dynlib`), or reads the fonts in the interpreter for tens of seconds.
7. Fingerprints change (the engine is in the renderer's identity), so manifests, records of figure
   statements and goldens are written again.
8. `toWebSvg` with the default style: the titles of clusters and the plates of edge labels are
   measured by LeAnTeX, and the page draws the text in its own font.
9. Captions with formulas, and Unicode scripts inside formulas, work.
