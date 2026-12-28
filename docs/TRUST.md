# Records, builds and the audit

PILean can write into each file of a picture which Lean declaration made it, check a folder of such
files, and record a theorem that an author attached to a figure. This page describes these tools:

* `pilean-build`, `pilean-verify` and `pilean-info` write, compare and print the files and their
  records.
* `@[figure]`, `figure_links` and `figure_links_weak` attach a theorem of an author to a figure.
* `pilean-audit` checks the attached theorems of another person's project.

PILean records that the theorem exists and that Lean checked it. PILean does not say that the
statement says enough about the picture: a reader must judge it. PILean's own pictures are tested,
not proved. The code is in `PILean/Trust/`.

## A recorded export

`Figure.toSvg`, `Picture.toPdf` and the other writers give plain exports: these files have no source
record. For such a file, `lake exe pilean-info sin.svg` says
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

The fingerprint covers the drawing, its declaration and the place of the declaration in the project
(module, file, line and column), so it changes with them. The record has the
repository and the commit only when the build gets them (`PILean.Trust.build figures% "figures"
{ repo := some URL, commit := some SHA }`, or the options `--repo` and `--commit` of a driver). The
standing tells if a theorem is attached to the figure ("Standing"). Each value of a record is what
the build wrote. Nothing is signed.

## The record

`PILean.Trust.Source` has these fields. The keys are the same in each format.

| Key | Meaning |
|---|---|
| `module`, `decl` | the Lean module and the declaration |
| `file`, `line`, `column` | where the declaration starts, with the file relative to the repository |
| `repo`, `commit` | the repository's URL and the commit, when the build got them |
| `version` | the version of PILean |
| `fingerprint` | a SHA-256 of the drawing and its declaration ("The fingerprint") |
| `record` | `pilean-record-6`, the format of the record |
| `checker` | the identity of the checker that gave the standing ("The checker's identity") |
| `standing` | `linked`, `linked-floating`, `partial`, `conditional` or `illustration` |
| `theorems` | the names of the theorems of the standing |
| `trusted` | the libraries that the author chose to trust for these theorems |
| `refused` | `true` when theorems are attached and PILean accepted none of them |
| `motion` | for a file of a motion: the numbers of its keys and captions, its cycle and its check level |

`module`, `decl`, `file`, `line`, `column` and `version` are always there. A value has at most 4096
bytes. A name must have the form in which Lean writes it. Two figures of one build whose names are
written alike are an error.

An SVG file holds the record in an element `pilean:source` inside `metadata`, a PNG or APNG in
`iTXt` chunks, a GIF in a comment, and a PDF in its information dictionary. The record does not
change the pixels, the frames or the pages. `Source.read?` reads the record of each format. It
treats a file as untrusted: it reads at most 64 MiB, accepts each key once, and executes nothing. A
record or a manifest of an older format is read too, and its standings with a theorem read as
`unchecked`.

`lake exe pilean-info FILE` prints one line for each field. The exit code is 0; 1 if the file cannot
be read or has no valid record; and 2 for a wrong command line.

### Inert SVG

`Svg.isInert` tells whether an SVG document has no script, no event handler and nothing that it
loads from outside. `Svg.inertProblem?` gives the first reason if not. It is a strict scan: it
accepts a fixed list of elements and attributes, links only to a place in the same document, and
animations that start on the clock. It is tested against hostile documents written by hand. A build
writes no SVG file that is not inert. The rules of a `style` element of an inline SVG apply to the
whole page, as for each inline SVG.

## `pilean-build`

A type with an instance of `ToOutputs` can be a figure: `Picture`, `Plot.Figure`, `Plane.Figure`,
`Diagram`, `Graph`, `Explorer`, `Scene`, `Animation`, `Plane.Motion` and others. `@[figure]` on a
definition registers it, and `figures%` is the table of all registered figures. A project's driver
is three lines. Here the figures are in `MyFigures.lean`, and the driver is `BuildFigures.lean`:

```lean
import MyFigures
import PILean.Trust.Build
def main (args : List String) : IO UInt32 := PILean.Trust.buildMain figures% args
```

The lakefile names both, a `lakefile.lean` with the first block and a `lakefile.toml` with the
second:

```lean
lean_lib MyFigures

lean_exe «my-figures» where
  root := `BuildFigures
```

```toml
[[lean_lib]]
name = "MyFigures"

[[lean_exe]]
name = "my-figures"
root = "BuildFigures"
```

`lake exe my-figures` then takes these options:

```
lake exe my-figures [--out DIR] [--repo URL] [--commit SHA] [--check] [--require-standing]
                    [--require-checked] [--allow-unchecked]
```

* Without `--check`, it renders each figure and writes the files and `DIR/manifest.json`. The same
  figures, options and library give the same bytes. It writes nothing if a figure has an error.
* With `--check`, it renders in memory, compares each byte with `DIR`, and prints `stale:`,
  `missing:` or `extra:` for each difference.
* `--require-standing` fails for a figure without a theorem that is not marked
  `@[figure illustration]`.
* A motion must pass its checks at the strict level. `--allow-unchecked` builds it without them and
  records what they found. `--require-checked` is the default.
* The exit code is 0 on success, 1 for a difference or an error of a figure, and 2 for a wrong
  command line.
* A build has at most 4096 figures and 65,536 files, and a file at most 64 MiB.

### The manifest

`DIR/manifest.json` is one JSON object, `{"format":"pilean-manifest-9","files":[ ... ]}`, with one
line for each file:

| Key | Meaning |
|---|---|
| `path` | the file below `DIR`, `/` as separator |
| `format` | `svg`, `png`, `apng`, `gif` or `pdf` |
| `bytes` | the size of the file |
| `sha256` | the SHA-256 of the file's bytes |
| `fingerprint` | the fingerprint recorded in the file |
| `module`, `decl`, `file`, `line`, `column`, `version` | the source record |
| `checker` | the checker's identity recorded in the file, when it records one |
| `repo`, `commit` | only if the build was given them |
| `darkColours`, `darkOpacities` | for a file a page can put inline: the theme's color pairs |
| `standing`, `theorems` | the standing recorded in the file, and its theorems as a JSON array of strings ("Standing") |
| `trusted`, `refused` | the trusted roots recorded in the file, each with its package, as a JSON array of strings, and `true` for a refused illustration; only when the file records them |
| `warnings` | the warnings that the build printed for the file's figure (`Output.problems`: the problems of its checks that do not stop it, and the warnings of its text engine, such as those of a picture's drawing, `Drawing.warnings`), at most 64, each at most 4096 bytes; only when there are some, and not in an older format |
| `kind`, `keys`, `cycle`, `captions`, `checks`, `errorsLeft`, `narrow` | only for a file of a motion, the record its source record holds: `kind` is `motion`, `keys` the number of key frames (at least one), `cycle` the length of one cycle in seconds, exactly, as a string `n` or `n/d` in lowest terms, `captions` the number of captions, `checks` the level (`fail`, `warn`, `ignore`), `errorsLeft` the number of problems the strict level treats as errors that did not stop it (`0` at `fail`), `narrow` a boolean, whether it has a narrow rendition ("Motions") |

### The fingerprint

`fingerprint spec src` is the SHA-256 of the module, the declaration, the file, the line, the
column, the version of PILean, the identity of the renderer, the hash of the declaration's source
text, and the specification of the drawing. The specification is the SVG document of the drawing
before the record is added. A function that a plot samples is in it by its sampled values only. The
identity of the renderer (`PILean.Trust.rendererId`) is computed from the source files that turn a
figure into bytes and from the text engine. A change of one of them changes each fingerprint.

### The LeAnTeX of the build

LeAnTeX sets the text. The Lake target `leantexBuild` writes `.lake/build/leantex/BUILD`: the
revision of LeAnTeX and the SHA-256 of each of its source files, fonts and compiled files. The
identity of the renderer and that of the audit cover this record. The audit reads the compiled files
of LeAnTeX only if they are the recorded ones. If Lean finds another copy of LeAnTeX, look at
`LEAN_PATH` and build PILean again in the project that uses it.

### Motions

Each file of a motion records the motion: the number of its keys and captions, the length of its
cycle, the level of its checks, and the number of errors that did not stop it. The strict level
tests that each declared turn or slide carries its actor onto the next key (within 0.01 px), that
the drawing at each rest is the still (within 0.05 px), and that the written SVG agrees with the
drawing at the middle of each segment. The browser draws the frames between the keys, and
`tools/motion-browser-check.py` measures them in Chromium and Firefox.

What a page that shows a motion must do (a page adapter):

1. reads `Output.motionPage` only from an output whose `renderOutput` succeeded (a stopped or
   refused motion gives no file and must give no page);
2. shows `MotionData.words`, which includes `MotionData.checkWords` whenever
   `MotionData.unchecked` holds;
3. renders the step table with `MotionMoveRow.words` (which name a fade's window), and the rests
   with fades or of keys that are not stills (`MotionData.rests`);
4. escapes every string from the rows, the panel names and the captions (`MotionMoveRow.actor`
   is the author's string as written);
5. extends its site check of inline pictures to motions: skip the motion's own `title` and
   `desc`, then the source record; require the `style` element to be the fixed
   `Animation.reducedMotionStyle`; check the poster group against key `poster`'s still with the
   `poster-` id prefix; compare `live` with the file element for element; name each still's
   files by its key (`MotionData.stillKeys`) and count the stills, not the keys, in its
   captions;
6. asserts the manifest's `checks` and `errorsLeft` (`fail`, `0`) for every motion it shows.

The Verso adapters do so, and `tools/site/` has the checks for a built site.

### In continuous integration

Either build the figures into the site, or keep the folder in version control and run `--check`:

```sh
lake build
lake exe my-figures --out site/figures --repo "$REPO_URL" --commit "$(git rev-parse HEAD)"
lake exe pilean-verify site/figures        # the folder agrees with its manifest
# keeping the folder in version control instead:
lake exe my-figures --out figures --check   # fails on any stale, missing or extra file
```

## `pilean-verify`

`lake exe pilean-verify DIR` reads `DIR/manifest.json` as untrusted input, of at most 16 MiB, and
prints one line for each file:

| Line | Meaning |
|---|---|
| `ok: PATH` | a regular file of the listed size and SHA-256 and of the listed format, inert if it is an SVG, whose source record agrees with the manifest (module, declaration, file, line, column, version, repository, commit, fingerprint, checker, standing, theorems, trusted roots, mark `refused` and the record of a motion); the line ends with the recorded standing, the trusted roots and the checker, if any |
| `missing: PATH` | no file has that path, spelled exactly so (on a file system that ignores case, a file found only under another spelling is `missing`, and listed as `extra` under its own) |
| `changed: PATH` | another size or hash |
| `format differs: PATH` | the bytes are not of the listed format (`svg`, `png`, `apng` with an `acTL` chunk before the image data, `gif`, `pdf`) |
| `not inert: PATH` | an SVG file that is not inert (`Svg.inertProblem?`), which no build writes |
| `not a regular file: PATH` | the file, or a directory on its way below `DIR`, is a symbolic link, a directory, a FIFO or a device (nothing is followed or opened) |
| `source differs: PATH` | the source record in the file differs from the manifest |
| `no source: PATH` | the file has no readable source record |
| `extra: PATH` | a file below `DIR` that the manifest does not list (other than the manifest; a symbolic link counts as a file and is not followed) |

The exit code is 0 only if each line is `ok`, 1 otherwise or for an invalid manifest, and 2 for a
wrong command line. `pilean-verify` renders nothing.

### What the answers establish

* `pilean-info` prints what a file says about itself. A source record is written by whoever
  wrote the file; nothing is signed, so the record alone establishes nothing.
* `pilean-verify` exiting 0 establishes that the directory and its manifest agree: every listed file
  is there under exactly its listed name, with the listed size, SHA-256 and format, is inert if it
  is an SVG, and carries the listed source record, and there is no other file (a folder too deep or
  too large to list completely is an error, not a pass; directories that hold no file are not
  compared). It does not establish where either came from. Someone who can write both the files and
  the manifest can make a directory that passes, with any source record; the fingerprint is compared
  with the manifest's, not recomputed.
* `pilean-build --check` exiting 0 establishes that the directory holds, byte for byte, what
  the driver that was run renders now from the declarations compiled into it, and nothing else.
  That ties the files to the Lean source to the extent that the driver was built from that
  source by a toolchain you trust, on the checkout you mean. It is the only one of the three
  that looks at the Lean declarations.
* None of them says that a picture is correct: the fingerprint identifies a drawing and its
  declaration, and not what the picture shows.
* The file checks are made with `lstat` before each open; a folder that another process changes
  during the check is outside what they defend against (`PILean/Trust/Files.lean`).

## Attaching a theorem

An author attaches a theorem to a registered figure with one of two commands:

* `figure_links fig thm` accepts only a theorem of the class `linked`, and is an error otherwise.
* `figure_links_weak fig thm` accepts each theorem that has a class.

`figure_proves` and `figure_links_under_hypotheses` are other names for them. Each command can end
with a clause `trusting A, B`, which names libraries that PILean does not look into, such as
`trusting Mathlib`. PILean chooses the class, not the author:

* `linked`: the statement has an equation `fig = …` without a condition ("The unconditional
  equation").
* `partial`: the statement names the figure, no hypothesis is in front of it, and one part that
  names the figure has a form that PILean reads as free of hypotheses.
* `conditional`: a hypothesis is in front of the statement, or PILean cannot read the parts that
  name the figure.

A theorem has a class only if its proof uses no `sorry` and no axiom other than `propext`,
`Classical.choice` and `Quot.sound`, its statement names the figure, and the picture is drawn from
the value that the kernel checked.

A link is a pointer from a picture to a statement to read, not a certificate that the picture is
correct. The class is about the form of the statement. A theorem that repeats the definition of the
figure is `linked`, `fig = fig` is `partial`, and a theorem under hypotheses can say much.

### The unconditional equation

A theorem is `linked` when all of this holds:

1. No hypothesis is in front of the statement. Each variable there ranges over a type with an
   element.
2. One conjunct is `fig = t`, `t = fig`, or `∀ x, fig x = t` for a figure that is a function. The
   value `t` does not mention a variable of the statement.
3. The value `t` is not built from the figure, also not through other definitions.
4. The statement also gives the value of each definition outside the trusted libraries that `t`
   uses.
5. For a picture, the rules of "What a picture can hide" find nothing.

`figure_pins% fig` writes the equations of rule 4, and the tactic `figure_pins` proves them:

```lean
theorem fig_spec : fig = … ∧ figure_pins% fig := ⟨rfl, by figure_pins⟩
```

`#assert_figures_pinned M` checks rule 4 for all linked figures of the modules `M`.

### The trust boundary

PILean does not look into these libraries: Lean's own, PILean's, LeAnTeX, the renderer of a site
adapter, and those of a clause `trusting`. It decides by the Lake package that built a module and by
the folder of its file, not by the name of the module. A name of a clause must be the root of one
Lake package that is not the author's. The record and the pages show it with this package, as
`Mathlib (package mathlib)`. PILean cannot tell the real Mathlib from another package with this
name.

Outside these libraries, a figure must not use code that differs from the value that the kernel
checked: an unsafe or `partial` definition, an opaque constant, `@[implemented_by]`, `@[extern]`, or
a `@[csimp]` theorem that puts such code in place. If it does, `@[figure]` or the link is an error.

The author of a figure controls the project and its build. Code that runs during the build can write
a false word, and so can a changed copy of PILean. So a page puts "Claimed by the build:" in front
of the word.

## Standing

The table `figures%` gives each figure one of five words from the classes of its theorems:

| Word | When | On a page |
|---|---|---|
| `linked` | a theorem has the class `linked` | Linked theorem, an unconditional equation of the figure |
| `linked-floating` | the same, and the renderer places some parts of the picture in floating point | Linked theorem with floating parts: an unconditional equation of the figure, and the renderer places some parts in floating point |
| `partial` | otherwise, a theorem has the class `partial` | Partial statement about the figure, linked by the author |
| `conditional` | otherwise, a theorem has the class `conditional` | Theorem under hypotheses, linked by the author |
| `illustration` | otherwise | Illustration: it has no theorem |

The table is not an order of strength. A figure records the theorems of its own word only. If
PILean accepted none of the attached theorems, the label is "Illustration: PILean refused every
theorem that the author linked to it". A record of an older format gives "Theorem linked by the
author, unchecked under the present rules". `@[figure illustration]` marks a figure as an
illustration, and both commands refuse it.

What a linked theorem says is in its statement, which its author wrote. PILean does not say that the
statement says enough about the picture: a reader must judge it. The statement does not say how text
is rendered, which color values a style gives, how numbers become pixels, or how a function given in
floating point is sampled.

Under the label, a page names the libraries of the clauses `trusting`:

The author chose to trust these libraries: L₁, L₂.

In the following quotations, R is the LeAnTeX revision in the Lake manifest.
A linked figure's page says of each of its theorems T:

PILean checked that T has a proof from the standard axioms and no hypothesis in front of its
statement. Each variable in front of its statement ranges over a type with an element. T states this
figure as an equation, figure = value. The value is not built from the figure, directly or through
other definitions. T also states the value of each definition that the value uses, directly or not,
except the definitions of trusted libraries. The trusted libraries are Lean's own libraries,
PILean's libraries and LeAnTeX at revision R, which sets the text. Definitions that Lean makes from
a declaration need no statement. The build claims that PILean's renderer drew the picture from that
value. If this figure is not a PILean.Picture, its value can hold numbers that are computed in
floating point, such as the samples of a plot, and this label does not tell it. PILean did not check
the rest of T. The build that made this file claims this label. Someone
who controls that build can make a false label. To establish it, get PILean yourself and run its
audit on this project. The audit checks the theorem and its proof. For a PILean.Picture with a
linked or linked-floating label, the audit checks the floating parts and hiding rules with the
kernel. It rebuilds the picture from the kernel term and checks ink placement and visibility in
both themes at native and quadruple resolution. These samples are not a proof of readability. The
audit does not check other renderings, this page or the statement that this page shows.

When a link of the figure names trusted libraries, the page says instead:

PILean checked that T has a proof from the standard axioms and no hypothesis in front of its
statement. Each variable in front of its statement ranges over a type with an element. T states this
figure as an equation, figure = value. The value is not built from the figure, directly or through
other definitions. T also states the value of each definition that the value uses, directly or not,
except the definitions of trusted libraries. The trusted libraries are Lean's own libraries,
PILean's libraries and LeAnTeX at revision R, which sets the text, and the libraries that the author
chose to trust. Definitions that Lean makes from a declaration need no statement. The build claims
that PILean's renderer or a library that the author chose to trust drew the picture from that value.
If this figure is not a PILean.Picture, its value can hold numbers that are computed in floating
point, such as the samples of a plot, and this label does not tell it. PILean did not check the rest
of T. The build that made this file claims this label. Someone who controls that build can make a
false label. To establish it, get PILean yourself and run its audit on this project. The audit
checks the theorem and its proof. For a PILean.Picture with a linked or linked-floating label, the
audit checks the floating parts and hiding rules with the kernel. It rebuilds the picture from the
kernel term and checks ink placement and visibility in both themes at native and quadruple
resolution. These samples are not a proof of readability. The audit does not check other renderings,
this page or the statement that this page shows.

The definitions that Lean makes from a declaration are matchers, projections, constructor indices
and the other constructions of an inductive type. The declaration fixes them, and PILean finds each
of them by its value ("Compiler-made constants" above).

A partial figure's page says of each of its theorems T:

PILean checked that T has a proof from the standard axioms and no hypothesis in front of its
statement. Each variable in front of its statement ranges over a type with an element. One part of T
names this figure and has only forms that PILean reads as free of hypotheses. These forms are
equations, order relations, membership and inductive propositions built from them. They can be
joined by “and”, “or”, and by “there is” and “for all” over types with an element. “Not” can be in
front of equations and relations, and of “or” between them. PILean did not check what T states about
the figure. The statement can be trivially true. The build that made this file claims this label.
Someone who controls that build can make a false label. To establish it, get PILean yourself and run
its audit on this project. The audit checks the theorem and its proof. For a PILean.Picture with
a linked or linked-floating label, the audit checks the floating parts and hiding rules with the
kernel. It rebuilds the picture from the kernel term and checks ink placement and visibility in
both themes at native and quadruple resolution. These samples are not a proof of readability. The
audit does not check other renderings, this page or the statement that this page shows.

A conditional figure's page says of each of its theorems T:

PILean checked only that T has a proof from the standard axioms and that T names this figure. T has
a hypothesis or a form that PILean does not read, in front of its statement or in each part that
names this figure. A variable whose type PILean could not show to have an element counts as a
hypothesis. A form that PILean does not read can be free of hypotheses, but PILean then gives this
label. The hypotheses can be false, or the type can be empty, and then T says nothing about the
figure. The build that made this file claims this label. Someone who controls that build can make a
false label. To establish it, get PILean yourself and run its audit on this project. The audit
checks the theorem and its proof. For a PILean.Picture with a linked or linked-floating label,
the audit checks the floating parts and hiding rules with the kernel. It rebuilds the picture
from the kernel term and checks ink placement and visibility in both themes at native and
quadruple resolution. These samples are not a proof of readability. The audit does not check
other renderings, this page or the statement that this page shows.

Each page ends its standing with the section "Establish a label yourself", which says:

1. Get PILean at a revision that you choose, and build its program pilean-audit.
2. Get this project at its commit and build it in a sandbox that cannot read your private files. The
   build runs the author's code as you, so without such a sandbox that code can read your files.
   Keep the project outside Documents, Desktop, Downloads and your other private folders: the audit
   refuses to read them. Move or clone the project to another folder.
3. Run pilean-audit from your PILean on the project's .olean folders. It runs none of the project's
   code. Start the program that you built directly, from a clean shell, not through Lake,
   elan or a script or command of the project. Such a wrapper can load code into the audit before it
   starts, for example with the variable DYLD_INSERT_LIBRARIES, and the audit cannot prevent that.
   Read its output with line wrapping off, for example in a file through less -S, or with a script
   that reads it line by line. A wrapped line can look like two lines.
4. The audit reads the .olean files in a second process. On macOS, the system sandbox prevents that
   process from writing files, connecting to a network and starting processes. On other systems the
   audit runs only with --unconfined, without this protection. A crafted .olean file can still take
   control of that process, and then its lines “ok” can be false. Building the project yourself does
   not prevent this: the build runs the author's code, and that code can write any .olean file.
5. Each line “ok” names a label that the audit established, and the last line counts the lines of
   each kind and gives the exit code (exit=). Read each difference and each library that it takes as
   given. If the exit code is 2, if the last line says self-check=yes, or if a line “nothing
   established” is printed, the run establishes nothing.
6. Find the line “ok” of the figure of this page. The word after the figure's name must be the label
   on this page, and the theorems that this page names must be the theorems on the audit's line
   “figure” of the figure. Otherwise, or if no line “ok” names the figure, the audit does not
   establish the label on this page. The audit writes the figure's name in quotes, with each
   character other than printable ASCII as an escape; this page shows that form under Provenance.
   The word illustration means that the audit found no theorem that is linked to the figure.
7. The Lean kernel checks each proof and the axioms that it uses. PILean's own rules check the rest:
   that a statement has no hypothesis, that the type of each variable in front of it has an element,
   that the value is not built from the figure, and that the statement has the form that its label
   needs. The kernel does not check these rules.
8. For a PILean.Picture with a linked or linked-floating label, the audit checks the floating
   parts and hiding rules with the kernel. It rebuilds the picture from the kernel term and
   checks ink placement and visibility in both themes at native and quadruple resolution.
   These samples are not a proof of readability. The audit does not check other renderings,
   this page or the statement that this page shows. Compare the statement that the
   audit prints with this page.

### The checker's identity

`checkerId` is the SHA-256 of the source files of the checker. Each record holds it, and
`pilean-info` and `pilean-verify` print it. It names the checker that the build says it used, and
the author of the build can write any value.

### Pictures

For a `PILean.Picture`, the kernel computes two lists from the value. `Picture.inexact` lists the
parts that the renderer places in floating point, such as an intersection of curves, a square root
that the field does not hold, or the end of a line that is drawn in part and whose lengths the field
does not hold. It does not list what the renderer adds to an exact line: rounded corners, tips and
decorations. If it is not empty, the word is `linked-floating`, and the page names
the parts. `Picture.hidden` lists the features of the next section. If it is not empty,
`figure_links` refuses the theorem, and `figure_links_weak` gives it the class `partial`.

### What a picture can hide

A mark can be under another one, in the color of the page, too small, or outside the view. The rules
of `PILean/Picture/Hiding.lean` find such features. They are conservative: a feature is refused
where it can hide or add something, also when it does not do so in the picture at hand.

| Route | Refused |
|---|---|
| `clip` | every clip of a scope |
| `clipOut` | every inverse clip |
| `opacity` | an opacity of a line, a fill or a text below 1/4, where the opacity is the product of the opacities of the scopes around the mark, its `opacity` and its `strokeOpacity`, `fillOpacity` or `textOpacity`; a scope of an opacity below 1/4 |
| `pageInk` | an ink that differs too little from the page: the difference of luma (`(299 r + 587 g + 114 b) / 1000`, values 0 to 255) of its color and of the page, times its alpha and its opacity (a fill that is not solid is the theme's tint, a fifth, of its ink over the page), below 80 for a line, a text or a tip, or below 16 for a fill, a pattern or a stop of a shading, on the light or the dark page; a role that a theme names (its color is the site's) |
| `thin` | a line width below 1/10 pt (TikZ's `ultra thin`); a path that is neither stroked nor filled; a text size below 4 pt |
| `dash` | a dash pattern whose gaps are more than three times its dashes, with a gap longer than 10 pt, without a dash, or with a phase |
| `covers` | a filled mark (not a dot or a point) drawn after another mark, unless it is a path of exact points, of straight segments and Bézier curves only, and every location of the other mark is an exact point outside the box of those points; a line wider than 2 pt, a double line, or a text larger than 12 pt drawn after any other mark; a dot or a point with a least size above 10 pt |
| `cut` | a `trim` that keeps less than half of the path or reaches outside it; a `shorten` longer than 5 pt at an end, either way |
| `lineless` | a decoration that replaces the line by marks (`waves`, `expandingWaves`, `crosses`, `triangles`, `shapes`, `text`), and markings without a marking |
| `raise` | a decoration raised off its path, or of an amplitude above 10 pt either way |
| `shadow` | every shadow |
| `double` | a double line whose two lines are more than 3 pt apart |
| `halo` | every halo |
| `rounded` | rounded corners of a radius above 10 pt, as a style or a node shape; rounded corners of a path that leave less than half of a straight side between two of them (a side shorter than four times the radius), when the picture fixes the length of its unit and the ends of the side are exact points. The render check applies the same rule to each drawn path |
| `view` | with a view, a location of a mark not shown to lie in it (an exact point whose offset on the page is a constant, turned into units by the length of a unit that the picture fixes); a unit below 1 pt, given or as the width over the view's width; a page below 12 pt high; sides of the page whose ratio is above 40; a width below 36 pt |
| `miter` | a miter limit above 10 |
| `pic` | a small picture as a pattern tile or as a marking |
| `shapeOffset` | a node shape of the picture with an offset in points |
| `tip` | a tip longer or wider than 10 pt or of a negative length or width, of a scale not above 0 or above 3, or reversed |
| `labelDistance` | a label farther than 10 pt from its element on either side, or a pin longer than 30 pt |
| `frame` | a frame of the picture with a fill |
| `collapse` | a mark whose scopes' transformations may make it smaller than 1/10 of its size in some direction: a lower bound of the square of the least singular value of the composed linear map (the product over the steps of the lesser square factor of a scaling, of `det M ^ 2 / ‖M‖ ^ 2` for a matrix, and of 1 for a translation, a rotation or a reflection) below 1/100 |
| `text` | a text of a node, a label or a pin with a control word outside `Hide.textCommands` (symbols, fonts, fractions, roots, accents, delimiters, `\htmlId`), a control symbol outside `Hide.textSymbols` (`\!` is not in it), `^^`, or more than 8 spaces (`\,`, `\;`, `\:`, `\ `, `~`); so no `\rule`, `\kern`, `\hspace`, `\mkern`, `\mskip`, `\quad`, `\raisebox`, `\phantom`, `\smash`, lap, color, size or definition command, and no macro that stands for one |
| `wide` | a line wider than 4 pt, or than a fortieth of the picture's width |
| `glyph` | a text larger than 30 pt; a text with a character of the Box Drawing, Block Elements or Geometric Shapes blocks (U+2500 to U+25FF) or U+2B1B, U+2B1C |
| `under` | a line, a text, or the fill of a mark without a line, drawn on the fill of an earlier mark (one that may cover it) in a color whose contrast with that fill, as route `pageInk` computes it against the page, is below its threshold, in either theme; the text of a node on the node's own fill likewise |

### The render check

A picture with the word `linked` or `linked-floating` is also drawn and tested
(`PILean.Picture.visibility`), in the light and the dark theme, at its own size and with four
samples for each pixel along each axis. For each mark, the test compares the picture with and
without this mark. A mark that changes too few pixels, or too little of them, is an error. So is a
path whose rounded corners leave less than half of a straight side between them. The build
does this test with the project's code, and the audit does it with its own code from the kernel's
term of the value.

This is a test of samples. It does not tell that a picture can be read at each size, that a label is
right, or which part of a mark is important. It does not apply to plots, diagrams, animations and
other figures that are not a `PILean.Picture`. The library `PILeanTest.Publication` has tests for
these, at the sizes at which a page shows them.

## Establish a label yourself

The author of a project controls its build, so a word in a record or on a page is a claim. You can
check it with your own copy of PILean:

1. Get PILean at a revision that you choose, not at one that the project tells you, and build the
   audit there with `lake build pilean-audit`. Its `lean-toolchain` must name the Lean that built
   the project.
2. Get the project at the commit that its pages name, in a new folder outside your private folders,
   and build it in a sandbox or a container: the build runs the author's code.
3. Run the program directly, from a new terminal:

   ```
   ~/PILean/.lake/build/bin/pilean-audit --project PROJECT --manifest PROJECT/figures/manifest.json > audit.txt
   ```

4. Read `audit.txt` with line wrapping off (`less -S audit.txt`). Compare the word and the theorems
   of the line `ok:` of a figure with its page, and compare the statement that the audit prints with
   the statement on the page.
5. Read the statement, and judge what it says about the picture. No program does this for you.

If the first line of the output names no layout of figure records, that PILean is too old to rely
on. Do not run `lake exe pilean-audit` in the project: this builds the project's own copy of PILean,
which its author controls. The steps that a figure's page shows are quoted in "Standing" and say
more about the risks.

## The audit

```
pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE]
  [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--wall SECONDS]
  [--self-check] [--unconfined]
pilean-audit --identity
```

| Option | Meaning |
|---|---|
| `--project DIR` | the build folders of the project and of the packages in its `.lake/packages`, without its copies of PILean and LeAnTeX |
| `--lib DIR` | one more folder of `.olean` files (it ends in `lib/lean`), such as that of a package that the project names by a path |
| `--module M` | import only this module; the audit names the other ones as `not audited:` |
| `--manifest FILE` | compare the result with this manifest and with the records in its files |
| `--trust ROOT=PACKAGE` | take a library as given, without the kernel; needed for each library of a clause `trusting` and for each library that it imports |
| `--timeout`, `--heartbeats`, `--wall` | bounds for one figure, in seconds and in thousands of heartbeats, and for the whole run, in seconds (600, 4000000 and 3600 by default) |
| `--self-check` | allow a run with the project's own copy of PILean, which establishes nothing for a reader |
| `--unconfined` | run without a sandbox, on a system without `/usr/bin/sandbox-exec` |

For Mathlib, the flags are `--trust Mathlib=mathlib --trust
ImportGraph=importGraph --trust Batteries=batteries --trust Qq=Qq --trust Aesop=aesop --trust
ProofWidgets=proofwidgets --trust Plausible=plausible --trust LeanSearchClient=LeanSearchClient`.

**What it does.** The audit reads the compiled files (`.olean`) of the project and runs none of the
project's code. It takes Lean's library, PILean's and LeAnTeX's from its own build. It classifies
each figure again with its own rules, sends to the kernel again each declaration that the word rests
on, collects the axioms, and prints each theorem's statement. For a picture it decides again the two
lists of "Pictures", and it runs the render check. With a manifest, it compares its result with the
manifest and with the record of each file.

**Confinement.** The audit reads the `.olean` files in a second process. The sandbox of macOS lets
this process read only the folders and files on the lines `reads:`, and does not let it write, use a
network or start a program. The audit refuses private folders such as `Documents` and `Desktop`,
symbolic links and files with more than one name, and a start with variables of Lean, Lake, elan or
the dynamic loader. Lean reads an `.olean` file without a check of its structure. So a crafted file
can take control of the second process and make it print a false `ok`. Your own build of the project
does not prevent this, because the build runs the author's code.

**The output.** Each line starts with a tag, and each text of the project is in quotes, with each
unusual character as an escape. The most important tags are `figure:` (the word that the audit
gives), `ok:` (established, and equal to the manifest), `statement:`, `axioms:`, `not established:`,
`difference:`, `not registered:` (in the manifest and not in the build), `not listed:` (in the build
and not in the manifest) and `refused:`. The last line counts them:

```
summary: figures=F ok=O established=E not-established=N differences=D not-registered=R not-listed=L refused-links=K not-classified=C refusals=X subset=S self-check=Y exit=Z
```

The exit code is 0 when each word is established and nothing differs; 1 when no figure was found or
a word is not established, differs or is missing; and 2 when the audit refuses the run. A run with
the exit code 2 or with `self-check=yes` establishes nothing. `PILean/Trust/AuditOutput.lean` has
the grammar of the lines.

**What it does not do.** The audit does not judge a statement. It does not compare the pixels of a
file with the figure, and it does not read the pages. The rules that find the class of a theorem are
PILean's code: the kernel does not check them.

PILean's tests run the audit on the figures of PILean's own gallery, as a self-check:

```
lake build pilean-audit pilean-build
.lake/build/bin/pilean-audit --lib .lake/build/lib/lean --module PILeanTest.Build --self-check
```

### The audit's identity

The first line of the output has the audit's identity: a SHA-256 of the version of Lean, of the
source files of PILean and of the build's record of LeAnTeX (`auditIdentity`).
`pilean-audit --identity` prints it alone. Two persons who build the same revision with the same
Lean get the same identity. The audit refuses to run if the source files of its folder changed after
its build.
