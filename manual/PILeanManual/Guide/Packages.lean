/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import PILean
import PILeanManual.Meta

open Verso.Genre Manual
open PILeanManual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Optional Packages" =>
%%%
tag := "packages"
%%%

The core library uses LeAnTeX to set the text in figures. Each optional package is in a separate
folder of the repository. It uses the core library from the same repository. To add an optional
package to a project, write its folder after the commit.

```leanText
require «pilean-verso-manual» from
  git "https://github.com/eric-vergo/PILean" @ "<commit>" / "verso/manual"
```

In a `lakefile.toml`, the folder is `subDir`:

```tomlText
[[require]]
name = "pilean-verso-manual"
git = "https://github.com/eric-vergo/PILean"
subDir = "verso/manual"
rev = "<commit>"
```

If the project also requires Verso itself, put that line before every line for PILean. Otherwise, on
a disk that ignores capitals (the usual disk of a Mac), an editor does not find the sources of the
module `Verso` and of the modules below it. Use the version of Verso for the same Lean version. For
`pilean-verso-manual` and Lean 4.36.0, this is the tag `v4.36.0`:

```leanText
require verso from git "https://github.com/leanprover/verso" @ "v4.36.0"
```

If the project also requires Mathlib itself, put that line first too. The tag of Mathlib is also the
Lean version. After `lake update`, `lake exe cache get` downloads the compiled files of Mathlib.

:::table +header
*
  * Package
  * Folder
  * Adds
  * What it is for
*
  * `pilean-verso-manual`
  * {sourceFile}`verso/manual`
  * Verso
  * PILean figures in documents of the Manual genre of Verso. It has the `:::figure` directive,
    references to figures, the figures page, and the generator wrapper. The wrapper renders each
    figure that a document uses, with its source record, fingerprint and manifest, and checks the
    files. This manual is built with it.
*
  * `pilean-verso`
  * {sourceFile}`verso`
  * Verso, Verso Blueprint
  * The same for Verso Blueprint sites.
*
  * `pilean-mathlib`
  * {sourceFile}`with-mathlib`
  * Mathlib
  * Pictures of objects of Mathlib ({ref "mathlib-objects"}[Drawing Mathlib Objects]), and plots of
    real functions ({ref "number-theory-real"}[Plots of Real Functions]).
:::

The `README.md` of each folder tells how to use the package and what its tests check.

# Figures in a Verso Manual
%%%
tag := "packages-manual"
%%%

In a chapter, after `import PILeanVersoManual` and `open PILeanVerso.Manual`, a figure is a
directive that names a declaration with `@[figure]`:

```
:::figure MyManual.Figures.layers (alt := "The layers …") (label := "layers")
The layers of the code and the imports between them.
:::
```

The options are:

* `alt`, which is necessary. It tells what a reader who cannot see the picture must know.
* `label`, for `{figref "…"}[]`
* `title`
* `format`: `svg` by default, `png`, `apng` or `gif`
* `width`, a CSS length
* `backdrop`, a picture of the site that the figure is drawn over
* `links`, a theorem that you attached to the figure
  ({ref "trust"}[Attach a Theorem to a Figure]). The caption then shows the name of the theorem.

An empty body uses the docstring of the declaration as the caption.

A small manual has two files. The first one is `MyManual.lean`, with a figure and a page that shows
it:

```
import VersoManual
import PILeanVersoManual
import PILean.Trust.Attr

open Verso.Genre Manual
open PILeanVerso.Manual
open PILean PILean.Picture

/-- A segment and its middle point. -/
@[figure]
def middle : Picture Rat where
  title := "A segment and its middle point"
  elems :=
    [ segment at(0, 0) at(4, 2),
      dot at(0, 0) |>.label "$A$" .below,
      dot at(4, 2) |>.label "$B$" .above,
      dot at(2, 1) |>.label "$M$" .above ]

#doc (Manual) "My Manual" =>

# The Middle Point

:::figure middle (alt := "The segment from A to B with its middle point M.") (label := "middle")
The point in the middle of a segment.
:::

{figref "middle"}[] shows a segment.

{figure_list}
```

The second file is the generator, `BuildManual.lean`. It wraps `manualMain`, and renders the
document that it gets, with the pages of the figures added:

```leanText
import VersoManual
import PILeanVersoManual
import MyManual

open Verso.Genre.Manual

def main (args : List String) : IO UInt32 :=
  PILeanVerso.Manual.withFigures (%doc MyManual) site_figures% args
    fun doc args => manualMain doc (options := args)
```

In a `lakefile.lean`, add these lines at the end of the file:

```leanText
lean_lib MyManual

lean_exe «my-manual» where
  root := `BuildManual
  supportInterpreter := true
```

In a `lakefile.toml`, add these lines at the end:

```tomlText
[[lean_lib]]
name = "MyManual"

[[lean_exe]]
name = "my-manual"
root = "BuildManual"
supportInterpreter = true
```

Then this command writes the site. Open `_out/html-multi/index.html` in a browser:

```shellText
lake exe my-manual --output _out
```

When the manual is generated, PILean renders each figure that it uses. Each SVG must pass
{name}`PILean.Svg.isInert`. The build fails if a file of the figures folder that the generator
wrote is missing or is different from this render. A leftover file is reported, and
`--strict-figures` makes it fail too.

The stylesheet alone changes between light and dark pictures, with the theme of the page, with no
script. Each figure of this manual is made in this way. Its caption ends with the declaration
that made it, its file and line, and the start of its fingerprint. Then come its theorem, when it
has one, and a link to its page.

Each figure has its own page, below the page that lists the figures. The page has these parts:

* the picture at full size, with its files to download
* its number, its caption and the places that show it
* its standing, which tells if a theorem is attached to it. A figure without a theorem has the words
  "Illustration: it has no theorem". For a theorem, the page shows the statement and the axioms that
  the proof uses.
* the declaration of the figure in full. Also the definitions of the code of the manual that its
  value and the statements of the theorems use. They are highlighted, with their hovers and links
  to their source. For a declaration in a code block of a document, the page shows only the
  lines of that declaration. Use `--figure-code required` to publish the site. The build stops
  if the code does not match the source recorded when you built the generator. In a local
  preview, the page shows a signature and a note if it cannot confirm the source.
* the fingerprint, the renderer, the text engine and the `pilean-verify` verdict of each file
* the toolchain, the packages, the commit and the continuous-integration run
* the commands that build the files again and check them.

After the site is written, the generator checks each page against the files, the manifest and
`pilean-verify`. It fails when a page is different. Two links go to a page: the "code, standing and
provenance" link of the caption, and the link of the list. They go to an empty anchor at the
start of the page. The anchor takes no space and is never highlighted. Thus the reader arrives at the top
of the page with its title in view.

The `README.md` of the Verso Blueprint adapter has the caps and the exact rules.
`lake exe pilean-site-links
SITE` (from `pilean-verso-manual`) checks each link that PILean writes into a built site. Each
link must go to its file and to the element that its fragment names. `--all` applies that rule to
all links of the site.
