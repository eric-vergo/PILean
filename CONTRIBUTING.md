# Working on PILean

This page is for people who change PILean itself. To draw pictures, start with the
[README](README.md) and the [manual](https://eric-vergo.github.io/PILean/).

## Repository layout

| Folder | Contents |
|---|---|
| `PILean/` | the library (`import PILean`); `PILean.Trust.Attr`, which imports `Lean`, is imported separately |
| `PILeanTest/` | the test driver, the gallery's figures and the command-line tools |
| `PILeanTestAux.lean` | the root of a second copy of the test modules that must be compiled apart |
| `examples/` | the gallery ([`README.md`](examples/README.md)), written by `lake exe pilean-gallery` and by the updates of `pilean-test`, and checked byte for byte by `lake test` |
| `manual/` | the manual, a Verso site |
| `with-mathlib/` | optional package `pilean-mathlib`: statements against Mathlib and bounds over ℝ |
| `verso/` | optional packages `pilean-verso` and `pilean-verso-manual`: PILean figures in Verso Blueprint and Verso manual pages |
| `docs/` | design notes, proofs, source records and the range checklist; [`docs/README.md`](docs/README.md) is the index |
| `tools/` | checks that compare PILean's output with other programs, and generators of two source files; [`tools/README.md`](tools/README.md) is the index |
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
file with `examples/` byte for byte. It compiles the three examples of the [README](README.md) and
the recorded export of [`docs/TRUST.md`](docs/TRUST.md) as they are written, and compares the files
and the printed lines with those shown there. `lake exe pilean-test --update` writes the files of the
gallery again after an intended change.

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
their own folders. `with-mathlib/` needs a built Mathlib, which takes several gigabytes of disk.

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

The manual does not build Mathlib. It shows examples of `pilean-mathlib` from the files in
`with-mathlib/examples/code/`, which hold the code with its colors and the SHA-256 of each source
file. The program `lake exe pilean-mathlib-export`, run in `with-mathlib/export/`, writes them, and
the list of the examples is `with-mathlib/export/PILeanMathlibExport/Examples.lean`. Run it again
after a change of these source files, of the pictures or of the version of Mathlib. The build of the
manual and `lake test` in `with-mathlib/` stop when a file is out of date.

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

## Conventions

* The core imports `Init`, `Std` and LeAnTeX only. Code that needs `Lean` stays below
  `PILean/Trust/`, and code that needs Mathlib in `with-mathlib/`.
* There is no `sorry`, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and no
  `native_decide`; the tests check this.
* Code, names and docstrings follow Mathlib's style. Every public declaration has a docstring, which
  the manual's API pages show.
* A new module of the core is imported by its umbrella, listed in `PILean/Trust/AuditSources.lean` and
  in the module table of [`docs/DESIGN.md`](docs/DESIGN.md), and gets its API page from
  `lake exe pilean-manual-pages` in `manual/`.
* A new kind of picture comes with a gallery picture, a section of the manual with its code, tests,
  and a statement of what is exact and what is an illustration.
* `manual/PILeanManual/Range.lean` and `PILean/Raster/SrgbTables.lean` are generated
  (`tools/range-page.py`, `tools/gen-srgb.py`): change their sources, not the files.
