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
  * A specification over the real numbers of what it means for a plotted polyline to be near the
    graph of a function. It also has a general theorem about exact plots, and certified plots with
    their bounds ({ref "proofs-real"}[Plots Against the Real Numbers]). It also states the diagrams of
    the gallery against the objects of Mathlib.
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
* `links`, a theorem about the figure. The theorem must name the figure
  ({ref "proofs-link"}[Linking a Theorem to a Picture]). A `figure_links` or a
  `figure_links_weak` command must link the two. `proves` is the same option. The
  caption shows the theorem with the words of the figure's standing.

An empty body uses the docstring of the declaration as the caption. The generator wraps
`manualMain`, and renders the document that it gets, with the pages of the figures added:

```leanText
def main (args : List String) : IO UInt32 :=
  PILeanVerso.Manual.withFigures (%doc MyManual) site_figures% args
    fun doc args => manualMain doc (options := args)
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
* its standing, which is one of five:
  * "Linked theorem, an unconditional equation of the figure: T", for a theorem that is an
    unconditional equation of the figure
  * "Linked theorem with floating parts: an unconditional equation of the figure, and the renderer
    places some parts in floating point: T", for such a theorem of a picture that has parts that
    the renderer places in floating point. The page names these parts.
  * "Partial statement about the figure, linked by the author: T", for a theorem with nothing in
    front of its statement that is not such an equation
  * "Theorem under hypotheses, linked by the author: T", for a theorem with a hypothesis in front
    of its statement
  * "Illustration: it has no theorem".

  PILean gives the standing, not the author. The two weaker standings have a dashed rule and
  their words in italics. For a theorem T, the page also shows the statement of T as Lean, the
  axioms that it uses and what PILean checked of it. The generator gets the standing when it is
  built, from the links that PILean examines again there.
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
