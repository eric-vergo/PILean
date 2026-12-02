# Third-party material

PILean's own code is released under the Apache License 2.0 (`LICENSE`).

## Acknowledgement: Pillow

The shape of PILean's public API is inspired by [Pillow](https://python-pillow.org)'s (an `Image`
with a mode and a size, an `ImageDraw` with drawing operations, `ImageColor`-style colour
parsing). No Pillow code is used.

## Published values and methods

| PILean | What | Source |
|---|---|---|
| `PILean/Color.lean` | OKLab and OKLCH (matrices), CSS Color 4 gamut mapping, WCAG 2 contrast | Björn Ottosson's OKLab post (only the published matrices and reference values are used; no code), W3C CSS Color Module Level 4, W3C WCAG 2.2; carried over from earlier work by the same authors |
| `PILean/Style.lean` | the default palette | Masataka Okabe and Kei Ito, "Color Universal Design" (2008): six published colour values (reordered; the dark style's colours are the same hues stepped for a dark page) |
| `PILean/Plot/Ticks.lean` | the 1-2-5 nice-number rule | Paul S. Heckbert, "Nice numbers for graph labels", *Graphics Gems* (1990): the method, not code |
| `PILean/Png/*.lean` | CRC-32, Adler-32, DEFLATE and zlib, the PNG container and filters | RFC 1950, RFC 1951 and the PNG Specification (W3C, third edition; ISO/IEC 15948): written from the published specifications, no code copied |
| `PILean/Anim/*.lean` | APNG chunks and frame composition, GIF's container and LZW, median-cut quantisation, error diffusion | the APNG Specification (Mozilla, MDN), Graphics Interchange Format version 89a (CompuServe, 1990), Paul Heckbert, "Color image quantization for frame buffer display" (1982), Floyd and Steinberg, "An adaptive algorithm for spatial grey scale" (1976): written from the published descriptions, no code copied |
| `PILean/Raster/Coverage.lean` | scan conversion by signed area accumulated in cells | the published descriptions of the font-rs rasteriser (Raph Levien, 2016) and of FreeType's anti-aliasing rasteriser: the method, not code |
| `PILean/Raster/Stroke.lean`, `Canvas.lean`, `SvgRender.lean` | strokes (caps, joins, miter limit, dashes), Porter–Duff source over, SVG's rendering rules | SVG 1.1 (Second Edition), W3C, and Porter and Duff, "Compositing Digital Images" (1984): the definitions |
| `PILean/Raster/SrgbTables.lean` | the sRGB transfer function, tabulated by `tools/gen-srgb.py` | IEC 61966-2-1 |
| `PILean/Image/Ops.lean` | resampling filters (box, bilinear, Lanczos) | Ken Turkowski, "Filters for Common Resampling Tasks", *Graphics Gems* (1990), and the published definition of the Lanczos kernel: the methods, not code |

## PILean's own designs

The single-stroke lettering (`PILean/Text/Lettering*.lean`) is PILean's own design, drawn for it;
it copies no font's data.

## The package `pilean-leantex` (`leantex/`)

It requires [LeAnTeX](https://github.com/eric-vergo/LeAnTeX) (Apache License 2.0) at a fixed
commit, and reads at run time the New Computer Modern fonts LeAnTeX carries (GUST Font License,
see LeAnTeX's `fonts/README.md`); none of LeAnTeX's code or fonts is copied into this
repository. The images of `leantex/examples/` contain glyph shapes of New Computer Modern drawn
as paths, as any document typeset in a font does.

## The package `pilean-mathlib` (`mathlib/`)

It requires [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache License 2.0) at a
fixed commit; none of Mathlib's code is copied into this repository.

## The packages `pilean-verso` and `pilean-verso-manual` (`verso/`, `verso/manual/`)

They require [Verso](https://github.com/leanprover/verso) and
[SubVerso](https://github.com/leanprover/subverso) (both Apache License 2.0), and `pilean-verso`
also Verso Blueprint (its source files state the Apache License 2.0), each from a fork at a fixed
commit named in the lakefiles; none of their code is copied into this repository.

The published manual (the `gh-pages` branch) also holds the files that Verso adds to each site it
generates. They are not in this repository's tree. *Files on the manual's website* lists them with
their licenses.

## Files on the manual's website

The manual's website, <https://eric-vergo.github.io/PILean/>, is built by Verso: the fork
`eric-vergo/verso` at the commit that `manual/lake-manifest.json` pins. Verso copies the files
below into the site. So the site distributes these files, but this repository does not contain
them. Each license was read from Verso's copy of the file, from the license file beside it, or
from Verso's own record of these licenses
(`src/verso-manual/VersoManual/LicenseInfo/Licenses.lean`). The manual's Licenses page shows the
full license texts.

- `-verso-data/katex/katex.js` and `-verso-data/katex/katex.css`: KaTeX 0.16.22, the script and
  the style sheet (Verso's `vendored-js/katex/katex.min.js` and `katex.min.css`, renamed). MIT
  License, "Copyright (c) 2013-2020 Khan Academy and other contributors". Verso's copy of KaTeX
  has no license file. The text is Verso's record.
- `-verso-data/katex/fonts/` (60 files): the 20 font faces of KaTeX 0.16.22, each as TTF, WOFF and
  WOFF2 (Verso's `vendored-js/katex/fonts/`). SIL Open Font License 1.1. The name table of each
  font gives the copyright of Design Science, Inc. and Khan Academy, and a Reserved Font Name.
  `LICENSE-KaTeX-fonts` holds these lines and the full license.
- `-verso-data/popper.min.js` and its source map: Popper.js 2.11.8. MIT License, "Copyright (c)
  2019 Federico Zivolo" (Verso's `vendored-js/popper/LICENSE.md`).
- `-verso-data/tippy-bundle.umd.min.js` and its source map, and `-verso-data/tippy-border.css`:
  Tippy.js 6.3.7. MIT License, "Copyright (c) 2017-present atomiks" (Verso's
  `vendored-js/tippy/LICENSE`).
- `-verso-search/elasticlunr.min.js`: elasticlunr 0.9.5. MIT License. The file's header reads
  "Copyright (C) 2017 Oliver Nightingale, Copyright (C) 2017 Wei Song, MIT Licensed". Verso's copy
  has no license file. The full text is Verso's record ("Copyright (C) 2017 by Wei Song").
- `-verso-search/fuzzysort.min.js`: fuzzysort 3.1.0. MIT License, "Copyright (c) 2018 Stephen
  Kamenar" (Verso's `static-web/search/licenses.md`, which the site also serves as
  `-verso-search/licenses.md`).
- part of `-verso-search/search-box.js`: code derived from the example "Editable Combobox With
  Both List and Inline Autocomplete" of the W3C ARIA Authoring Practices Guide. W3C Software and
  Document License. Verso's record names it `W3C-20150513`, and `static-web/search/licenses.md`
  gives its text.
- `-verso-search/unicode-input.min.js` and `-verso-search/unicode-input-component.min.js`:
  `@leanprover/unicode-input` 0.1.9, and a component compiled from the vscode-lean4 repository
  (Verso's `static-web/search/README.txt` says how). Verso does not record their licenses, and
  Verso's copy has no license file for them. The license is the Apache License 2.0. Three sources
  state it, checked on 2026-12-01:
  - the npm record of version 0.1.9 (<https://registry.npmjs.org/@leanprover/unicode-input>):
    `"license": "Apache-2.0"`, repository `leanprover/vscode-lean4`, no dependencies;
  - the `license` fields of `lean4-unicode-input/package.json` and
    `lean4-unicode-input-component/package.json` in <https://github.com/leanprover/vscode-lean4>:
    `"Apache-2.0"`;
  - the `LICENSE` of vscode-lean4
    (<https://raw.githubusercontent.com/leanprover/vscode-lean4/master/LICENSE>). The file
    `LICENSE-vscode-lean4` is a copy of it, byte for byte.
- `book.css`, `verso-vars.css`, `theme-toggle.js`, `toc-resize.js`, `-verso-data/katex/math.js`,
  the other files of `-verso-search/`, and the other scripts and style sheets of the site:
  Verso's own files (Verso's `static-web/` and sources). Apache License 2.0, copyright Lean FRO
  LLC (Verso's `LICENSE` and file headers, the same license as `LICENSE`).
- `-verso-data/pilean-explorer.js`, `-verso-data/pilean-figures/` and the pages: PILean's own
  files, under the Apache License 2.0 (`LICENSE`).

## PILean's own test data

`PILeanTest/png/*.png` and `manifest.txt` are PILean's own files, written by
`tools/png-check.py` with Python's standard library.
