/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanManual

#doc (Manual) "Builds, Fingerprints and Checks" =>
%%%
tag := "trust-build"
%%%

A build renders the figures of a project. Nobody commits them by hand. This chapter tells how a
build finds the figures, what it writes, how the files are identified, and what the two checkers
answer. The full specification is in `docs/TRUST.md`.

To use the Lean code of this chapter, start your file with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Trust
```

```lean -show
namespace PILeanManual.Builds
```

# Renderable Figures
%%%
tag := "trust-outputs"
%%%

A type with an instance of {name}`PILean.Trust.ToOutputs` can be rendered to files. Each
{name}`PILean.Trust.Output` has these parts:

* a suffix for the file name
* a {name}`PILean.Trust.Format`: SVG, PNG, APNG, GIF or PDF
* its bytes, calculated only when they are necessary
* its *specification*, which is the bytes that the fingerprint covers.

These types have an instance. A type with an instance of your own is also permitted.

:::table +header
*
  * Type
  * Outputs
*
  * {name}`PILean.Picture`, over each field that PILean can draw
  * SVG; PNG; PDF
*
  * {name}`PILean.Scene`, or {name}`PILean.Trust.SceneFigure` (scene, options of the web file)
  * animated SVG; the same without its still for a page with a player (suffix `-live`); a still SVG
    of the poster (`-poster`) and of each pause point (`-key-0`, `-key-1`, …), each also in the
    dark theme (`-poster-dark`, `-key-0-dark`, …)
*
  * {name}`PILean.Plot.Figure`
  * SVG; PNG; PDF
*
  * {name}`PILean.Plane.Figure` and {name}`PILean.Diagram.Diagram`
  * SVG; PNG; PDF; with a narrow width, also the SVG and the PNG of that width (`-narrow`)
*
  * {name}`PILean.Graph` (default layered layout, light style, PNG scale 2), or
    {name}`PILean.Trust.GraphFigure` (graph, layout options, style, PNG scale)
  * SVG; PNG; PDF
*
  * {name}`PILean.Explorer`
  * SVG, PNG and PDF of its poster; an SVG of each frame (`-frame-0`, `-frame-1`, …)
*
  * {name}`PILean.DomainColouring`
  * PNG; PDF. There is no SVG.
*
  * {name}`PILean.Plane.Motion` and {name}`PILean.Plane.MotionPanels`, or
    {name}`PILean.Trust.MotionFigure` (motion, if the APNG and the GIF are written, frames in a
    second)
  * animated SVG; PNG and PDF of the poster (`-poster`); SVG, PNG and PDF of the sheet with all key
    frames (`-keys`); SVG and PNG of each key still (`-key-0`, …). A motion with a narrow
    rendition also has its animated SVG and its stills (`-narrow`, `-narrow-key-0`, …).
*
  * {name}`PILean.Animation`
  * animated SVG; APNG; GIF; PNG and PDF of the poster frame (`-poster`)
:::

A build does not write the GIF, the video or the slides of a scene. Write them with a program
({ref "scenes"}[Scenes]).

The specification of an output is an SVG document, but for a domain coloring it is the size and the
samples of its picture. The deterministic writer of PILean makes this document from the drawing of
the figure, before it adds any source information:

* For an SVG output, it is the document itself.
* For a PNG and a PDF, it is the SVG with text drawn as shapes. The PNG is rasterized from this
  drawing, and the PDF is written from it.
* For the APNG and the GIF of an animation or a motion, it is the animated SVG.

The specification covers what is drawn: the sampled values of a function (the points that the
figure takes), data, colors, sizes, text and layout. It does not cover the code of the function,
or anything that does not change the drawing.

The rasterizer is not part of the specification. A change to its source text changes the
fingerprint through the identity of the renderer (below). Nothing here checks that it rasterizes
correctly.

# `@[figure]` and `figures%`
%%%
tag := "trust-attr"
%%%

{api}`PILean.Trust.Attr`, the modules of the checks that it imports and the audit's modules are the
parts of PILean that import `Lean`. Put `@[figure]` on a
definition whose type has a `ToOutputs` instance. The attribute then records these values in an
environment extension that is exported with the module:

* the module and the declaration
* the file: the name of the module with `/` for `.`, never an absolute path
* the line and the column where the declaration starts. When the declaration has a doc comment,
  this is the start of the doc comment.
* the SHA-256 of the source text of the declaration.

The attribute is an error on a type without an instance, and on a private declaration.

Where you use the term `figures%`, it becomes an array of {name}`PILean.Trust.FigureEntry`. The
array has one entry for each registered declaration of the environment, sorted by module and then
by name. This example prints the entries of the file. In your file, the name has no namespace, and
the file and the line are those of your file:

```lean (name := attrEx)
open PILean.Plot in
/-- A small plot for the example. -/
@[figure]
def tiny : Figure :=
  { panels := #[{ series := #[.line "y" #[⟨0, 0⟩, ⟨1, 1⟩]] }] }

#eval (figures% : Array FigureEntry).map
  fun e => (e.decl, e.file, e.line)
```

```leanResult attrEx
```

# A Project That Builds Its Figures
%%%
tag := "trust-project"
%%%

The figures of a project are in a module, and a program of four lines builds them. Put these two
files into the folder of a project that has PILean ({ref "install"}[Adding PILean to a Project]).
The first file is `MyFigures.lean`:

```leanText
import PILean
import PILean.Trust.Attr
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
```

The second file is `BuildFigures.lean`:

```leanText
import MyFigures
import PILean.Trust.Build
def main (args : List String) : IO UInt32 :=
  PILean.Trust.buildMain figures% args
```

Lake must know the module and the program. In a `lakefile.lean`, add these lines at the end of the
file:

```leanText
lean_lib MyFigures

lean_exe «my-figures» where
  root := `BuildFigures
```

In a `lakefile.toml`, add these lines at the end:

```tomlText
[[lean_lib]]
name = "MyFigures"

[[lean_exe]]
name = "my-figures"
root = "BuildFigures"
```

Then this command writes `figures/MyFigures/middle.svg`, the PNG and the PDF of the figure, and the
manifest:

```shellText
lake exe my-figures
```

If a project already has a library with the figures, you need only the program, and its first line
imports the module of that library.

# The Fingerprint
%%%
tag := "trust-fingerprint"
%%%

{name}`PILean.Trust.fingerprint` is the lowercase hexadecimal SHA-256 of a byte string. The string
starts with the header `PILean fingerprint 2` and a line feed. Then come nine fields. Each field
is its length in eight bytes (big-endian), followed by its bytes. The fields are:

* the module, the declaration and the file
* the line and the column
* the version of the library ({name}`PILean.version`)
* the renderer
* the SHA-256 of the source text of the declaration
* the specification.

The renderer is {name}`PILean.Trust.rendererId`. It is the SHA-256 of the version of the Lean
toolchain and of the source text of some library modules. These are the modules that change a
figure into bytes: pictures, scenes, plots, plane figures, motions, explorers, graphs, diagrams and
animations, the SVG writer, the rasterizer, the lettering, the PNG, APNG, GIF and PDF writers, and
the source records. The hash is taken when the library is
compiled. Thus each change to that code changes all fingerprints, even a change to a comment. An
output drawn with a different text engine records the identity of that engine. Its renderer field
is {name}`PILean.Trust.rendererWith` of that identity.

```lean (name := rendererEx)
#eval rendererId
#eval rendererSources.size
#eval (fingerprint "spec".toUTF8
  { module := "M", decl := "M.f", file := "M.lean", line := 1, column := 0,
    sourceHash := String.ofList (List.replicate 64 '0') }).length
```

```leanResult rendererEx
```

Thus a change to the specification, the source text, the position, the library version or the
renderer changes the fingerprint. The repository and the commit are not part of it. The same
figure built at two commits has the same fingerprint if its drawing, its declaration and its place
in the file did not change, and the library and the toolchain are the same. A figure that only moves
to a different line gets a different fingerprint. The output formats of one animation have one
fingerprint, because they have the same specification. The manifest has the SHA-256 of each file.

# `pilean-build`
%%%
tag := "trust-pilean-build"
%%%

A program that calls {name}`PILean.Trust.buildMain` is a `pilean-build`. The program `my-figures` of
{ref "trust-project"}[A Project That Builds Its Figures] is one, and these are its options:

```shellText
lake exe my-figures [--out DIR] [--repo URL] [--commit SHA] [--check] [--require-standing]
                    [--require-checked] [--allow-unchecked]
```

`--require-standing` refuses an illustration that is not marked as an illustration. By default,
`pilean-build` and all site builds refuse a motion that was not checked strictly. Such a motion
was built at a check level other than `fail`, or with errors left. `--allow-unchecked` builds such a
motion, and records what its checks found. `--require-checked` is accepted, and it is the default.

Without `--check`, the build renders each output of each entry. It writes the source record into
the output, with the fingerprint, and with the repository and the commit if you give them. The
file goes to `DIR/<module with / for .>/<declaration without the module prefix><suffix>.<extension>`.
The default of `--out` is `figures`. Then the build writes `DIR/manifest.json`. The same entries,
options and library give the same bytes.

The build applies these rules:

* Nothing is written if a figure cannot be rendered.
* File names have only `[A-Za-z0-9._-]`. A path component that is empty, `.` or `..` is refused.
  Thus nothing is written outside `DIR`.
* `--repo` must be an `http` or `https` link, and `--commit` must be 4 to 64 lowercase
  hexadecimal digits.
* A build has 4096 figures and 65,536 files or fewer, which is the maximum that a manifest can
  list.
* Each file, with its source record, is 64 MiB or less. This is the maximum from which
  `pilean-verify` reads a source record. The build checks this on the finished file.
* A file whose bytes are not of the format of its output is refused. An SVG that is not inert is
  also refused.

Thus `pilean-verify` can check each file that a build writes.

With `--check`, the build renders the output in memory and compares it byte for byte with `DIR`.
For each difference, it prints `stale: PATH`, `missing: PATH` or `extra: PATH`. If there is no
difference, it prints `ok: N files match`.

The listing of the folder stops at 32 levels of directories and 100,000 entries. Directories
count, also empty ones. A folder past one of these limits gets the line `cannot check:
REASON`, not a partial listing. The exit status is:

* 0 on success
* 1 if a file is stale, missing or extra, if the folder cannot be listed completely, or if a
  figure cannot be rendered
* 2 on an incorrect command line.

## The Manifest
%%%
tag := "trust-manifest"
%%%

`DIR/manifest.json` is one JSON object, `{"format":"pilean-manifest-9","files":[…]}`, with one line
for each output, sorted by path. Each line has the path, the format, the size and the SHA-256 of the
bytes of the file. It also has the fingerprint recorded in the file, and the fields of the source
record. It also has the repository and the commit when the build got them. The standing (`standing`)
tells if the author attached a theorem to the figure ({ref "trust"}[Attach a Theorem to a Figure]).
A figure without a theorem has the word `illustration`. The names of the theorems are a JSON array
of strings. Thus a name written with `«` and `»` that holds a space or a quote is read back without
change. `trusted` is the array of the roots of the libraries that PILean trusted for those theorems,
each with its Lake package, when the links named some. `refused` is `true` for an illustration whose
linked theorems PILean did not accept. `checker` is the identity of the checker that gave the
standing. `warnings` is the array of the warnings that the build wrote for the figure, when there
are some. The files of one declaration must all record the same standing, theorems, libraries, mark
and checker.

Each file of a motion records the motion, in its source record and here, with these keys:

* `kind` is `motion`.
* `keys` is the number of key frames.
* `cycle` is the length of one cycle in seconds, exactly (`n` or `n/d` in lowest terms).
* `captions` is the number of captions.
* `checks` is the level at which its checks were applied (`fail`, `warn`, `ignore`).
* `errorsLeft` is the number of problems that the strict level treats as errors, which did not
  stop the motion.
* `narrow` tells if the motion has a narrow rendition.

The files of one declaration must all record the same motion. They must list exactly the key
stills that it counts. An entry with a key that this format does not have is refused.

The readers also read the earlier formats:

* `pilean-manifest-8`, before the standing `linked-floating`
* `pilean-manifest-5`, before the standing `partial`
* `pilean-manifest-4`, before the checks of `figure_links` of version 5
* `pilean-manifest-3`, before motions
* `pilean-manifest-2`, with one string of names separated by single spaces
* `pilean-manifest-1`, the same as version 2 under the key `proves`.

The writers of the earlier formats knew no standing `linked-floating`, and some knew no standing
`partial`. They checked other things than PILean checks now. Thus a reader reads their standings
`linked` and `conditional` (and `partial` in `pilean-manifest-8`) as `unchecked`, and marks the
entry as of an older format. A reader refuses `linked-floating` in an earlier format.
`pilean-verify` says "(an older format)" for such an entry. A source record of this writer has the
key `record` with the value `pilean-record-6`. A record with `pilean-record-5` or `pilean-record-2`,
or without the key, is of an older format, read in the same way. `pilean-info` says so after its
fields.

# `pilean-verify`
%%%
tag := "trust-verify"
%%%

```shellText
lake exe pilean-verify DIR
```

reads `DIR/manifest.json` as untrusted input. The manifest must be a regular file (not a link,
FIFO or device) of 16 MiB or less. A small bounded JSON reader reads it. The manifest is rejected
as a whole, before any file is touched, if one of these is true:

* A path is malformed: empty, absolute, with `..`, `.`, an empty component, a backslash, a colon,
  or a character outside `[A-Za-z0-9._/-]`.
* A path is listed two times.
* The format is unknown.
* A hash is malformed.

Then the folder is listed, to 32 levels of directories and 100,000 entries or fewer. A folder past
one of these limits is an error (exit status 1 and a message, no line about any file), never a
partial listing. Then each listed file gets one line, and after them each file that is not
listed:

:::table +header
*
  * Line
  * Meaning
*
  * `ok: PATH`
  * a regular file of the listed size, SHA-256 and format, whose source record agrees with the
    manifest
*
  * `missing: PATH`
  * no file has that path, spelled exactly so. A file system can ignore case. On such a file
    system, a file found only under another spelling is `missing`, and `extra` under its own.
*
  * `changed: PATH`
  * another size or hash
*
  * `format differs: PATH`
  * the bytes are not of the listed format (`svg`, `png`, `apng` with an `acTL` chunk before the
    image data, `gif`, `pdf`)
*
  * `not inert: PATH`
  * an SVG file that is not inert (`PILean.Svg.isInert`), which no build writes
*
  * `not a regular file: PATH`
  * the file, or a directory on its way below `DIR`, is a symbolic link, a directory, a FIFO or a
    device. Nothing is followed or opened.
*
  * `source differs: PATH`
  * the source record in the file differs from the manifest
*
  * `no source: PATH`
  * the file has no readable source record
*
  * `extra: PATH`
  * a file below `DIR` that the manifest does not list
:::

After the path of an `ok` line come the standing that the file records, its theorems, the trusted
libraries and the checker. The words "Claimed by the build" stand before them, because
`pilean-verify` does not check them.

A path with only the permitted characters is printed as it is. All other text of the manifest or of
a file is printed between quotes, with each quote, backslash and unusual character as an escape
({name}`PILean.Trust.Untrusted.quoted`). Thus the manifest cannot forge or hide a
line. The exit status is:

* 0 only if each line is `ok`
* 1 if a line is not `ok`, or if the manifest is missing or invalid
* 2 on an incorrect command line.

`pilean-verify` renders nothing.

# What the Answers Establish
%%%
tag := "trust-check"
%%%

This list is quoted from `docs/TRUST.md`, without change:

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

# Use in CI
%%%
tag := "trust-ci"
%%%

There are two possible configurations:

* *Build into the site.* CI runs the build driver of the project, and the site uses the folder,
  which is not in version control.
* *Keep them committed and check them.* The folder is in version control, and only the driver
  writes it. CI runs `--check` with the same `--repo` and `--commit`, or with none if the
  committed files were built without them. The check fails when a committed file is not what the
  build makes: edited by hand, out of date, missing, or left over.

```shellText
lake build
lake exe my-figures --out site/figures --repo "$REPO_URL" --commit "$(git rev-parse HEAD)"
lake exe pilean-verify site/figures        # the folder agrees with its manifest
# keeping the folder in version control instead:
lake exe my-figures --out figures --check   # fails on any stale, missing or extra file
```

This manual is built in the first way. Its generator renders the figures that its pages use, and
writes them with their records and a manifest. It fails if a file of that render is missing from
the folder that it wrote, or is different from the file there. A file left from an earlier build
is reported. It makes the build fail only with `--strict-figures`.
