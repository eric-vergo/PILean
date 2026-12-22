# PILean

PILean is an image library written in Lean 4, in the role that Pillow has in Python. It draws
plots, plane figures, graphs, diagrams of algebra and combinatorics, and animations, and it
writes them as SVG, PNG, animated PNG, GIF and PDF, and animations also as video: a QuickTime
file with exact frames and an MP4 player copy. Every picture is the value of a Lean
declaration, and each file that a build writes records that declaration, so a picture can be
traced back to the Lean that made it. Some kinds of pictures also come with a theorem about the Lean object
they show.

`import PILean` depends only on Lean's `Init` and `Std` and on
[LeAnTeX](https://github.com/eric-vergo/LeAnTeX) at a fixed revision (no Mathlib), so any Lean
program can use it. LeAnTeX sets every text of a figure as LaTeX, with formulas in `$…$`, and
PILean draws the glyphs of New Computer Modern as outlines: the fonts are part of the program, and
no output needs a font. The built-in single-stroke lettering is selectable
(`text := .lettering`). Each program built with PILean holds the font files; `THIRD-PARTY.md`
gives their license, and `lake exe pilean-info --fonts` prints their notice.

**Manual:** <https://eric-vergo.github.io/PILean/>. It has a getting-started page, a guide with a
chapter for each kind of picture, chapters on trust and proofs, and an API reference with a page
for each module.

| | | |
|---|---|---|
| ![Two circles about ±1 with their lens shaded and a chord in three colored pieces](examples/plane-reference.svg) | ![A layered graph of a compiler's modules](examples/graph-compiler.svg) | ![Three functions plotted on one panel](examples/function-plot.svg) |

More pictures: [`examples/`](examples/README.md) (the gallery) and
[`mathlib/`](mathlib/README.md) (certified plots and figures stated against Mathlib).

## Quick start

Add PILean to a Lake project at a commit (a full commit hash;
`git ls-remote https://github.com/eric-vergo/PILean refs/heads/main` prints the newest one):

```lean
-- lakefile.lean
require pilean from git "https://github.com/eric-vergo/PILean" @ "<commit>"
```

The project's `lean-toolchain` must be the one in this repository (now
`leanprover/lean4:v4.36.0`). Then, in a Lean file of the project:

```lean
import PILean
open PILean PILean.Plot

def fig : Figure where
  title := "Trigonometric functions"
  panels := #[{
    x := { label := "x" }, y := { label := "y" },
    series := #[.function "sin x" Float.sin (-3.14) 3.14,
      .function "cos x" Float.cos (-3.14) 3.14] }]

#eval IO.FS.writeFile "sin.svg" fig.toSvg
#eval IO.FS.writeFile "sin-dark.svg" { fig with style := Style.dark }.toSvg
#eval match fig.toPng with
  | some png => IO.FS.writeBinFile "sin.png" png
  | none => pure ()
```

These files are plain exports: they have no source record. `lake exe pilean-info sin.svg` says
`pilean-info: sin.svg: the SVG file has no pilean:source element` and exits with 1.

A recorded export writes each file with a source record and a manifest beside them. Mark the
declaration with `@[figure]` and build the figures of the file with `PILean.Trust.build`:

```lean
import PILean
import PILean.Trust.Attr
import PILean.Trust.Build
open PILean PILean.Plot

@[figure]
def fig : Figure where
  title := "Trigonometric functions"
  panels := #[{
    x := { label := "x" }, y := { label := "y" },
    series := #[.function "sin x" Float.sin (-3.14) 3.14,
      .function "cos x" Float.cos (-3.14) 3.14] }]

#eval PILean.Trust.build figures% "figures"
```

In a file `Quick.lean`, this writes `figures/Quick/fig.svg`, `fig.png`, `fig.pdf` and
`figures/manifest.json`. Then:

```
$ lake exe pilean-info figures/Quick/fig.svg
module: Quick
decl: fig
file: Quick.lean
line: 6
column: 0
version: 0.1.0
fingerprint: <64 hexadecimal digits>
record: pilean-record-6
checker: <64 hexadecimal digits> (recorded by the build, not checked here)
standing: illustration (recorded by the build, not checked here)
$ lake exe pilean-verify figures
ok: Quick/fig.pdf [Claimed by the build: illustration] (PILean checker of the build: "<64 hexadecimal digits>")
ok: Quick/fig.png [Claimed by the build: illustration] (PILean checker of the build: "<64 hexadecimal digits>")
ok: Quick/fig.svg [Claimed by the build: illustration] (PILean checker of the build: "<64 hexadecimal digits>")
```

The checker line names the checker that the build says it used (`PILean.Trust.checkerId`); like
every value of the record, it is what the build wrote. The fingerprint covers the drawing and its
declaration, so it changes with them. The record has
the repository and the commit only when the build is given them
(`PILean.Trust.build figures% "figures" { repo := some URL, commit := some SHA }`, or
`lake exe pilean-build --repo URL --commit SHA` for a project's driver). The standing tells what
was proved. This plot samples a floating-point function, so no theorem is linked to it, and its
standing is `illustration`. A figure linked to an unconditional equation by `figure_links`
records `standing: linked` and the theorem's name. `figure_links_weak` links any other proved
theorem that names the figure, and the check gives it a weaker standing: `standing: partial` when
no hypothesis is in front of its statement and one part of it names the figure in a form that
PILean reads as free of hypotheses, and `standing: conditional` otherwise: a hypothesis is in front
of the statement, or each part that names the figure is outside those forms
([`docs/TRUST.md`](docs/TRUST.md), "Standing" and "The binders and the parts").

A standing in a record or on a page is what the build claims, and whoever controls the build can
make it false. A reader establishes it with `pilean-audit`, run from a PILean of their own, never
from the project. For the quick start, with the project in the folder `project`:

```
$ git clone https://github.com/eric-vergo/PILean ~/PILean && cd ~/PILean && git checkout REV
$ lake build pilean-audit
$ cd ~/project && lake build Quick
$ ~/PILean/.lake/build/bin/pilean-audit --project ~/project --module Quick \
    --manifest ~/project/figures/manifest.json > audit.txt
$ less -S audit.txt
```

Build the project in a sandbox that cannot read your private files: its build runs its author's
code as you. Keep the project outside `Documents`, `Desktop`, `Downloads` and your other private
folders, which the audit refuses to read: move or clone it to another folder. The audit runs none
of the project's code. It reads the project's `.olean` files in a second process. On macOS, the
system sandbox prevents that process from writing files, connecting to a network and starting
processes; on other systems the audit runs only with `--unconfined`, without this protection. A
crafted `.olean` file can still take control of that process and make it print a false `ok`.
Building the project yourself does not prevent this: the build runs the author's code, and that
code can write any `.olean` file. Before it starts the second process, the first one walks every
folder that it gives it and refuses a symbolic link, a FIFO, a socket, a device, a file with more
than one name, and a file of a module that it cannot read. A build folder keeps the files of
earlier builds: when the audit names a file that another version of Lean wrote, delete that build
folder, build the project again, and run the audit again. `--project` takes the build folders of
the project and of the packages in its `.lake/packages`, also a package in a folder below its
repository (it reads the project's `lake-manifest.json` as data); give the folder of a package that
the project names by a path with `--lib`, and name the modules of the figures with `--module` when
two folders hold a module of one name, such as `Main`. When a signal asks the audit to end
(Ctrl-C), it stops its second process and prints a refusal; when the first process is gone, the
second one ends by itself. The audit reads Lean's libraries and
PILean's library only from its own build, classifies every figure again, sends every declaration
that a standing rests on to the kernel again, and compares the result with the manifest and the
files. PILean has no tagged releases: use the newest commit of the branch `main` of this
repository for the audit, not the revision that the project names: an
audit whose first line names no layout of figure records is older than the minimum and establishes
nothing, and an audit refuses a project whose records have another layout than it reads. It prints
its identity first (`pilean-audit --identity`), the folders and files that its
second process may read (`reads:`), then `ok:` for each figure whose standing it established, with
each theorem's statement as it prints it (the statement of the declaration that it classified and
that the kernel checked, under its full name), one line for each difference, and last a line
`summary:`
that counts the lines of each kind and gives the exit code (`exit=`): read the exit code there, as
a pager hides the program's. The first process prints the second one's lines only after that
process has ended and all of its output follows the grammar; otherwise it prints one refusal and
none of them. Every name and every other text of the project, in a line of either process, is a
quoted field. The audit's code writes nothing to the standard error; only Lean's runtime and the
system can, with fixed words (a stack overflow, a lack of memory, a panic of the runtime). Read the
output with line wrapping off (`less -S`) or with a script that reads it line by line: a terminal
wraps a long line, and the part after the wrap is not a line. For each page, find the line `ok:` of
its figure: the word after the name must be the label on the page, and the theorems that the page
names must be those on the audit's line `figure:`; any other outcome means that the audit does not
establish the label. A name of printable ASCII is the same inside the audit's quotes; any other
character is written `\u{H}`, and the page shows the audit's quoted form too. Exit code 2, a line
`nothing established:`, or `self-check=yes` in the summary means that the run establishes nothing.
Start the program that you built directly, from a clean shell, not through Lake, elan or a script of
the project: such a wrapper runs the author's code before the audit and can load code into it (for
example with `DYLD_INSERT_LIBRARIES`), which no check of the audit can prevent; the audit refuses to
start when it finds a variable whose name starts with `DYLD_`, or a variable of Lean, Lake or elan.
The kernel checks each proof and its axioms; that a statement has no hypothesis, that each variable
in front of it ranges over a type with an element, that the value is not built from the figure and
that the statement has the form of its label are checks by PILean's own rules. The audit does not
yet check the pictures, the pages, or the statements that the pages show
([`docs/TRUST.md`](docs/TRUST.md), "Establish a label yourself").

The manual's [Getting Started](https://eric-vergo.github.io/PILean/Getting-Started/) page
continues with a PNG and a whole program, and its guide has a chapter for each kind of picture.

## What is in it

- **Drawing.** Colors (sRGB, linear light, OKLab and OKLCH, gamut mapping, WCAG contrast),
  geometry, Bézier paths, a canvas with groups, clips, gradients, text and per-shape metadata,
  images with Pillow-style operations, and an anti-aliased rasterizer that computes coverage in
  integer arithmetic.
- **Formats.** SVG; PNG (with its own DEFLATE and zlib), APNG and GIF, each with a writer and a
  reader; one-page vector PDF with a structural checker. All are written in Lean.
- **Video with exact frames.** `FrameSeq.toMov` and `Animation.toMov` write a QuickTime `.mov`
  file with no outside encoder: every pixel is stored without loss (Apple's Animation codec, one
  PNG for each frame, or 32-bit pixels with no compression), every frame has its exact rational
  time, and the same input gives the same bytes. A reader written from the format reads the
  files back. The files are not yet tested in players. Apple's present system decoder reads
  only the files with no compression, and those only at a width that is a multiple of 8, which
  is the only width that the writer accepts for them; see [`docs/DESIGN.md`](docs/DESIGN.md).
- **Player copy.** `FrameSeq.toMp4` and `Animation.toMp4` write an MP4 file of H.264 (High
  4:4:4 Predictive, CAVLC, intra and motion-compensated prediction) of the frames converted to
  Y′CbCr of ITU-R BT.709 in integer arithmetic. The H.264 coding is lossless in Y′CbCr; the
  conversion is the only loss: after the documented inverse, each RGB component is within 1 level
  of 255 (full range, the default) or 2 (limited range). As measured, not by the tests: Apple's
  video framework (macOS 26) decodes these files within 2 levels (full range) or 3 (limited
  range), and gives no frame when a side is 48 pixels or less. A decoder written in Lean from the
  standard checks in the tests that the decoded Y′CbCr is the encoded Y′CbCr exactly. Not yet
  tested in players; see [`docs/DESIGN.md`](docs/DESIGN.md).
- **Plots.** Panels, linear and logarithmic axes, lines, scatter, steps, areas and bands, bars,
  histograms, adaptively sampled functions, error bars, light and dark styles.
- **Plane figures and motions.** Points, lines, circles, disks, arcs, polygons, angle marks and
  labels that are placed automatically; exact points over ℚ, ℚ(√d) and ℤ[ζ₅]; layout and contrast
  checks; looping animations of plane figures between exact key frames (animated SVG with SMIL,
  no script); explorers for web pages.
- **Graphs.** Layered (Sugiyama) layout with spline, orthogonal or bundled edges, circular and tree
  layouts, nested clusters, and a bounded DOT reader and writer.
- **Diagrams.** Commutative diagrams, Cayley tables and graphs, quivers, Hasse diagrams, Young
  diagrams and tableaux, permutations, trees, Venn diagrams, lattice paths, polyominoes, plots of
  sequences, the Ulam spiral, lattices of the plane, zeros and poles, and domain coloring.
- **The picture core.** `Picture K`, a general picture over a field of numbers: named elements,
  coordinates given by other elements, paths with Boolean operations, scopes with exact
  transformations, styles as data. `Picture.plan` resolves a picture to marks with exact
  positions for every measure of its labels, and lists each part that is not exact with the
  reason. `Picture.toSvg`, `Picture.toPdf` and `Picture.toPng` draw a picture in a light or a dark
  theme, with arrow tips, decorations, patterns and Boolean operations on paths; the drawing
  starts from the resolved positions, and a picture with a problem gives an error and no file ([`docs/design/picture-core.md`](docs/design/picture-core.md)).
- **Geometry and topology on the picture core.** Constructions of plane geometry (lines, circles,
  triangles, conics) with theorems over every lawful field; convex hulls, Delaunay
  triangulations, Voronoi cells and Newton polygons with certificates that the kernel decides;
  the hyperbolic plane in two models; knots, links, braids, surfaces, cobordisms, coverings and
  simplicial complexes as data, with invariants. The field of the regular polygons
  (`PILean.Exact.RealCyc`) gives their vertices exactly. Panels put several pictures into one, in
  rows, columns and insets, and join them.
- **Scenes.** `Scene K`, an animation as a value: a stage of named elements of a picture and a
  play of clips with exact rational times; rates by polynomials are exact, and rates by CSS
  curves are illustrations. `Scene.at` gives the picture at each rational time, so a theorem can
  state a pose at a time and the kernel checks it; the table of clips says which clips are exact
  and which are illustrations. A scene is written as one animated SVG for a web page, GIF,
  animated PNG, a PNG sequence, a QuickTime movie, MP4 or PDF slides, and a Verso page shows it
  with controls ([`docs/design/scenes.md`](docs/design/scenes.md)).
- **Traceability.** `@[figure]` collects a project's figures; `PILean.Trust.build` and
  `lake exe pilean-build` render them with a manifest of fingerprints, and `lake exe pilean-verify`
  and `lake exe pilean-info` check and read them. Each file that a build writes records its Lean
  declaration, file, line, version, fingerprint and standing, and the repository and commit when
  the build is given them. A file written with `toSvg` or `toPng` alone has no record.

## What is proved, and what is only tested

A theorem about a PILean picture is about the Lean object that the picture is drawn from, never
about its pixels. For these kinds of pictures there are theorems that the drawn marks are exactly
the data:

- a plot of an exact function on the rationals (the points are exactly its values on a stated
  grid; nothing is proved between two samples), and a plot of exact data;
- a graph (the nodes and edges are exactly the relation, and the layout has one route per edge);
- an animation (frame `i` is the drawing at time `i / fps`);
- a plane figure of exact points (each point is drawn at the frame's image of its conversion);
- each kind of combinatorial, algebraic and number-theoretic diagram (every mark is the
  builder's, at its exact position); domain coloring is an illustration and has no theorem.

The step from these exact numbers and lists to pixels is floating point. It is tested, not
proved. The optional package `pilean-mathlib` states several of the diagrams against Mathlib's
objects, and proves bounds over ℝ for plots of the sine, exponential, cosine, logarithm,
arctangent and square root.

[`docs/PROOFS.md`](docs/PROOFS.md) and the manual's chapter
[What a Picture Proves](https://eric-vergo.github.io/PILean/Trust-and-Proofs/What-a-Picture-Proves/)
list each theorem and what it does and does not say.

## Repository layout

| Folder | Contents |
|---|---|
| `PILean/` | the library (`import PILean`); `PILean.Trust.Attr`, which imports `Lean`, is imported separately |
| `PILeanTest/` | the test driver, the gallery's figures and the command-line tools |
| `examples/` | the gallery, written by `lake exe pilean-gallery` and checked byte for byte by `lake test` |
| `manual/` | the manual, a Verso site |
| `mathlib/` | optional package `pilean-mathlib`: statements against Mathlib and bounds over ℝ |
| `verso/` | optional packages `pilean-verso` and `pilean-verso-manual`: PILean figures in Verso Blueprint and Verso manual pages |
| `docs/` | design notes ([`DESIGN.md`](docs/DESIGN.md)), proofs ([`PROOFS.md`](docs/PROOFS.md)), source records ([`TRUST.md`](docs/TRUST.md)) and the checklist of the TikZ and Manim range ([`TIKZ-RANGE.md`](docs/TIKZ-RANGE.md)) |
| `tools/` | Python checks that compare PILean's output with other programs (`sips`, Ghostscript, Chromium, Graphviz), and `range-page.py`, which writes the manual page of the range checklist from `docs/TIKZ-RANGE.md` |
| `scripts/` | `docs-publish.sh`, which publishes the manual |

## Build and test

```
lake build --wfail
lake test
```

`lake test` runs the checks of each part: colors, geometry, paths, the SVG writer, ticks, PNG and
DEFLATE with reader fixtures and mutated files, image operations, the rasterizer, the animated
image codecs, PDF, the graph layouts and the trust layer. It also runs the readers and tools on
hostile inputs in child processes under limits of CPU time and memory, and compares each gallery
file with `examples/` byte for byte. It also runs the quick start above as it is written, and
compares what `pilean-info` and `pilean-verify` print with the lines shown there. `lake exe pilean-test --update` writes those files again
after an intended change.

The scripts in `tools/` compare the output with programs that are already on a Mac, and with
Graphviz, Ghostscript, `qpdf` and Playwright when they are installed:

```
lake exe pilean-test --png-out /tmp/pilean-png && python3 -I tools/png-check.py scratch /tmp/pilean-png
lake exe pilean-test --compare-out /tmp/pilean-cmp && python3 -I tools/compare-render.py /tmp/pilean-cmp
lake exe pilean-test --pdf-out /tmp/pilean-pdf && python3 -I tools/pdf-compare.py /tmp/pilean-pdf --qpdf
lake exe pilean-test --anim-out /tmp/pilean-anim && python3 -I tools/anim-check.py /tmp/pilean-anim
lake exe pilean-test --graph-quality /tmp/pilean-graphs && python3 -I tools/graph-compare.py /tmp/pilean-graphs
lake exe pilean-test --motion-out /tmp/pilean-motion && python3 -I tools/motion-browser-check.py /tmp/pilean-motion
python3 -I tools/anim-browser-check.py
lake exe pilean-test --bench
lake exe pilean-test --graph-bench
```

`tools/site/` checks a published site built with the Verso adapters
([`verso/README.md`](verso/README.md), "Site checks"). The optional packages build and test in
their own folders. `mathlib/` needs a built Mathlib, which takes several gigabytes of disk.

## The manual

The manual is a Lean program in [`manual/`](manual/). Its examples are elaborated, its pictures
are drawn by PILean, and its API pages are read from the library's docstrings, all when it is
built:

```
cd manual
lake exe pilean-manual --output _out
python3 -m http.server --directory _out/html-multi
```

Then open the address that the server prints. The pages use links relative to the page's
`<base>`, so the site also works below a subpath such as `/PILean/`. In `manual/`, `lake test`
checks that each module has its API page, that each public declaration of the library has a
docstring or is on the manual's allow-list, and a generated site.

`scripts/docs-publish.sh` builds the manual on this machine and pushes it to the `gh-pages`
branch, which GitHub Pages serves. There is no CI. Each page shows the full source revision at
the end of its content. The generator records the revision when Lean compiles it and checks the
clean checkout again at run time. A dirty checkout, a source archive or an older generator
produces a labeled local preview without a confirmed revision. The publisher rebuilds the
generator even after a commit that changes no Lean source. It checks all staged pages, figure
metadata and checkout commands against the current checkout before it publishes. It compares
each source link and its line numbers with the compiled declaration locations kept outside the
site in `pilean-locations.json` and with the tracked source text. Each check asks the compiled
generator for `--location-digest` from the manual folder. The answer binds the ordered names,
source ranges and complete declaration hashes to that checkout. The manual package lives in
`manual/`, while examples from `PILeanTest/` live at the repository root. The manual tests
use Python 3 to check these links in a clean checkout.

## Untrusted input

PILean treats its input as untrusted. Text in a figure is escaped before it reaches SVG, and
`Svg.isInert` checks that an SVG runs no script and loads nothing. The PNG, APNG, GIF and QuickTime
readers, the DOT reader and the PDF checker check every length and cap their work and output;
mutated files end in clean errors. The graph layout's work is bounded by budgets. The command-line
tools read only regular files and follow no symbolic link below the folder they are given.
[`docs/DESIGN.md`](docs/DESIGN.md) gives the bounds, and [`docs/TRUST.md`](docs/TRUST.md) describes
the source records and the checkers.

## License

Apache License 2.0 ([`LICENSE`](LICENSE)). PILean follows the shape of Pillow's API in places; it
uses no Pillow code. [`THIRD-PARTY.md`](THIRD-PARTY.md) lists the published methods and values that
PILean uses, and the packages that the optional folders require.
