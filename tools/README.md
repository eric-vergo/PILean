# Tools

Programs around the library. None of them is needed to use PILean. The head of each file gives its
command line, what it reads and what it checks. Run them from the root of the repository.

**Generators.** These write files that are in the repository.

| File | Writes |
|---|---|
| `gen-srgb.py` | `PILean/Raster/SrgbTables.lean` |
| `range-page.py` | the counts in `docs/TIKZ-RANGE.md`, and `manual/PILeanManual/Range.lean` from that document and the texts in `range-page/` |

**Comparisons with other software.** Each reads a folder that `lake exe pilean-test` writes
([`CONTRIBUTING.md`](../CONTRIBUTING.md) has the commands).

| File | Compares |
|---|---|
| `png-check.py` | the PNG codec with Python's `zlib` |
| `compare-render.py` | the PNG of a figure with macOS's drawing of its SVG |
| `pdf-compare.py` | the PDF files with Ghostscript, Quick Look and `qpdf` |
| `anim-check.py` | the animated PNG and GIF files with decoders in Python |
| `anim-browser-check.py` | the animated SVG files of the gallery, in Chromium |
| `motion-browser-check.py` | the motions of plane figures, in Chromium |
| `scene-browser-check.cjs` | the web files of scenes with their exact pictures, in a browser |
| `graph-compare.py` | the layered layout of graphs with Graphviz |

**Folders.**

| Folder | Contents |
|---|---|
| `site/` | checks of a built Verso site with PILean figures ([`verso/README.md`](../verso/README.md), "Site checks") |
| `webkit/` | the position checks of motions in WebKit, on macOS |
| `fixtures/` | inputs of the tests |
| `range-page/` | the texts of the range page of the manual |

`Consumer.lean` builds a small project that depends on PILean, for the check of LeAnTeX's build record
(`PILeanTest/LeantexTrust.lean` runs it).
