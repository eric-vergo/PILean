/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.Meta

/-!
# The licenses page

The license of PILean, the files that the manual's website serves with their licenses, and the
full license texts.
-/

open Verso.Genre Manual
open PILeanManual

#doc (Manual) "Licenses" =>
%%%
tag := "licences"
htmlSplit := .never
%%%

The PILean code is released under the Apache License 2.0. The file {sourceFile}`THIRD-PARTY.md`
lists the other material that the repository uses, and the terms of each item.

# Files That the Website Serves
%%%
tag := "licences-site"
%%%

The website of this manual also serves files that are not in the PILean repository. Verso copies
these files into the site when it builds the manual. They are KaTeX 0.16.22 (its script, its style
sheet and its 60 font files), Popper.js and Tippy.js. They are also the files of the search box and
the files of Verso. The table gives the source and the license of each file. The section "Files on
the manual's website" of {sourceFile}`THIRD-PARTY.md` gives the same information with more detail.

:::table +header
*
  * On the site
  * What
  * License
*
  * `-verso-data/katex/katex.js`, `-verso-data/katex/katex.css`
  * KaTeX 0.16.22, the script and the style sheet
  * MIT License, copyright Khan Academy and other contributors. The text is the record of Verso.
*
  * `-verso-data/katex/fonts/` (60 files)
  * The 20 font faces of KaTeX 0.16.22, each as TTF, WOFF and WOFF2
  * SIL Open Font License 1.1, copyright Design Science, Inc. and Khan Academy
    ({sourceFile}`LICENSE-KaTeX-fonts`)
*
  * `-verso-data/popper.min.js` and its source map
  * Popper.js 2.11.8
  * MIT License, copyright Federico Zivolo
*
  * `-verso-data/tippy-bundle.umd.min.js` and its source map, `-verso-data/tippy-border.css`
  * Tippy.js 6.3.7
  * MIT License, copyright atomiks
*
  * `-verso-search/elasticlunr.min.js`
  * elasticlunr 0.9.5
  * MIT License, copyright Oliver Nightingale and Wei Song
*
  * `-verso-search/fuzzysort.min.js`
  * fuzzysort 3.1.0
  * MIT License, copyright Stephen Kamenar
*
  * Part of `-verso-search/search-box.js`
  * Code from an example of the W3C ARIA Authoring Practices Guide
  * W3C Software and Document License
*
  * `-verso-search/unicode-input.min.js`, `-verso-search/unicode-input-component.min.js`
  * `@leanprover/unicode-input` 0.1.9, and a component compiled from the vscode-lean4 repository
  * Apache License 2.0, as the npm record of 0.1.9, the `package.json` files and the `LICENSE` of
    vscode-lean4 state ({sourceFile}`LICENSE-vscode-lean4`)
*
  * `book.css`, `verso-vars.css`, `theme-toggle.js`, `toc-resize.js`, `-verso-data/katex/math.js`
    and the other files of Verso
  * The files of Verso
  * Apache License 2.0, copyright Lean FRO LLC
*
  * `-verso-data/pilean-explorer.js`, `-verso-data/pilean-player.js`, the figure files of the site,
    and the pages
  * The files of PILean
  * Apache License 2.0
:::

The license texts of the scripts follow. Verso records these texts with the files. The file
{sourceFile}`LICENSE-KaTeX-fonts` (in the next section) contains the SIL Open Font License of the
KaTeX fonts. The file {sourceFile}`LICENSE` (in the next section) contains the Apache License 2.0.
This license is also the license of Verso. The file {sourceFile}`LICENSE-vscode-lean4` (in the
next section) is the license file of vscode-lean4. It holds the same terms of the Apache License
2.0, without the appendix.

{licenseInfo}

# License Texts
%%%
tag := "licences-texts"
%%%

```wholeFileText "LICENSE"
```

```wholeFileText "LICENSE-KaTeX-fonts"
```

```wholeFileText "LICENSE-vscode-lean4"
```
