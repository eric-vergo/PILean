# Source information in images

An image can say which Lean declaration made it. PILean writes this into SVG, PNG, APNG, GIF and
PDF files and reads it back; `lake exe pilean-info FILE` prints it. The code is in
`PILean/Trust/Provenance.lean`; the SHA-256 used for fingerprints is `PILean/Trust/Sha256.lean`.
The sections from "Renderable figures" on say how a build produces the files with their source
record, a fingerprint and a manifest, and how to check them. What a picture's theorems say about
the Lean object it shows, and what stays tested or trusted, is on
[`PROOFS.md`](PROOFS.md) ("What an image proves").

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
("Standing" and "The binders and the parts" below).

A standing in a record or on a page is what the build claims, and whoever controls the build can
make it false. A reader establishes it with `pilean-audit`, run from a PILean of their own, never
from the project ("Establish a label yourself").

## The record

`PILean.Trust.Source` has these fields; the keys below are used in every format.

| Key | Meaning | Required |
|---|---|---|
| `module` | the Lean module of the declaration | yes |
| `decl` | the declaration's name | yes |
| `file` | the file, relative to the repository | yes |
| `line`, `column` | where the declaration starts (decimal numbers, at most nine digits) | yes |
| `repo` | the repository's URL | no |
| `commit` | the commit the image was built from | no |
| `version` | the version of PILean (`PILean.version`) | yes |
| `fingerprint` | 64 lowercase hexadecimal digits (a SHA-256) | no |
| `record` | `pilean-record-6`, the format of the record (`sourceRecordFormat`); every record this writer makes has it. A record with `pilean-record-5` or `pilean-record-2`, or without the key, is of an older format: its standings `linked` and `conditional` (and `partial` in `pilean-record-5`) read as `unchecked` | no |
| `checker` | 64 lowercase hexadecimal digits: the identity of the checker that gave the standing (`checkerId`, "The checker's identity" below); only in a record of the present format | no |
| `standing` | `linked`, `linked-floating`, `partial`, `conditional` or `illustration`: the figure's standing as the build recorded it ("Standing" below; `proved` reads as `unchecked`, and so do `linked` and `conditional`, and `partial` in `pilean-record-5`, in a record of an older format). The readers compare the whole word: `linked-floating` is never `linked` | no |
| `motion` | for a file of a motion, its record as one value: `keys=N;cycle=C;captions=N;checks=L;errorsLeft=E;narrow=yes|no`, with the cycle in seconds as `n` or `n/d` in lowest terms (at most 18 digits each), the level `fail`, `warn` or `ignore`, the number of problems the strict level treats as errors that did not stop the motion (`0` at `fail`), and whether it has a narrow rendition (`MotionSummary.text`; "Motions") | no |
| `theorems` | for a figure with linked theorems, the theorems of its standing, by full name, as a list: `[`, the names separated by `,`, `]`, each name with `%`, `,`, `[`, `]`, the backslash and the control characters (those below U+0020, and U+007F to U+009F) written `%XX` (two uppercase hexadecimal digits), such as `[A.b,C.«d e»]` (`theoremsText`, `escapedInList`); a reader also takes a character of U+007F to U+009F that is written as it is, as earlier writers wrote it; a value that does not begin with `[` is read in the earlier form, names separated by single spaces, and so is the earlier key `proves` | with `standing` `linked`, `partial` or `conditional` only |
| `trusted` | the libraries that PILean trusted without checking their code for the theorems of the standing, the roots that their links name, each with its Lake package as `Root (package P)`, and with the package's source as the workspace's manifest records it when it does (`trustedRootText`, "The trust boundary"), as a list in the form of `theorems` | no; with `standing` `linked`, `partial` or `conditional` only |
| `refused` | `true` for an illustration to which theorems are linked when the check accepted none of them ("Standing") | no; with `standing` `illustration` only |

A record can be written only if every value is at most 4096 bytes of UTF-8 and has only
characters XML 1.0 can carry (so no NUL and no other control character except tab, line feed and
carriage return), a fingerprint has the form above, and the standing is well formed: none,
`illustration` without `theorems` or `trusted` (with `refused` or not), or `linked`,
`linked-floating`, `partial` or `conditional` with a non-empty list of distinct names, without `refused`, and with
`trusted` absent or a non-empty list of distinct libraries (`Source.validate`, `standingOk`; the
readers refuse anything else, after reading `proves` as `theorems`, and refuse a record with both
`theorems` and `proves`). The module, the declaration and each theorem must have the shape of a
name as Lean writes it (`nameShaped`): components separated by single dots, each of them an
identifier, a number, or a text between `«` and `»` that is not empty and has no `»`. Each trusted
library must have the shape `R (package P)` or `R (package P, source S as the build recorded it,
not checked)` (`trustedRootShaped`), with `R` such a name, `P` such a name or a text of ASCII
letters, digits, `-`, `_` and `.`, and `S` without a control character and without white space
other than single spaces. The writers and the readers of records and manifests apply these shapes.
So a program that shows a name beside words of its own shows no free text: words with spaces can be
only between `«` and `»`, which mark them as part of the name, and a program must show those marks.
The shape is a property of the text. Lean writes a component that holds `»` as it is, without
guillemets, so a name with such a component can be written with this shape too: the name whose last
component is the text `«x y»`, guillemets included, is written like the name with the component
`x y`, and `«?a».b` is written like `«?a.b»`. Two different declarations can thus be written alike.
PILean refuses two registered figures that are written alike (`figuresAlike?`): the table of figures
fails, with it the build, and the audit refuses the run. Two linked theorems of one figure that are
recorded alike are refused in the same way ("Standing"). The
readers refuse a `record` other than `pilean-record-6`, `pilean-record-5` and `pilean-record-2`. A
record with `pilean-record-5` or `pilean-record-2`, or without `record`, is of an older format
(`Source.olderFormat`). Its writers knew no standing `linked-floating` and did not refuse the
features that hide a mark ("What a picture can hide"), and those of `pilean-record-2` knew no
standing `partial`, so the record does not say which of the present standings its theorems have.
Its standings `linked`, `conditional` and `proved`, and `partial` in `pilean-record-5`, read as
`unchecked` (`readStanding`); it cannot carry `linked-floating`; a record of `pilean-record-5` can
carry `trusted`, `refused` and `checker` (`richSourceRecordFormats`), one of `pilean-record-2`
cannot carry `partial`, `trusted`, `refused` or `checker`; and `pilean-info` ends its lines with one
that says so. A record of the present format cannot carry
`unchecked` or `proved`. The writer refuses a record of an older format. A
name may hold any character a record can carry, a space or a quote included (Lean writes a name
whose component needs it between `«` and `»`); the list's escapes make every list of names one
text and read it back exactly, and refuse an escape that is malformed or not needed and a special
character written as it is; a control character of U+007F to U+009F is the one exception: the
writer escapes it, and the readers take both forms. The list has no backslash, which an inert SVG
may not carry in an
attribute. A name as Lean writes it never begins with `[`, so a value in the earlier form is never
taken for a list.

## Writing

The writers of images are unchanged: an image without a source is byte for byte what it was
(the gallery in `examples/` is compared with its files on every test run). The source is added to
a finished file:

* `withSourceSvg (svg : String) (s : Source)`, `withSourcePng`, `withSourceGif`,
  `withSourcePdf`, or `withSource`, which finds the format by the file's signature. Each returns
  `Except String ByteArray` (the SVG one a `String`), and fails if the file already has a
  source.
* For an SVG built from nodes, `Source.svgNodes` gives the three elements to put first among the
  children of `Svg.document`.

### SVG

Three elements, the first children of the root `<svg>` (after the root's own leading `title` and
`desc`, when it has them, so that its own title stays the picture's accessible name):

```xml
<title>Module.decl</title>
<desc>Generated by Module.decl in path/File.lean:59 with PILean 0.1.0</desc>
<metadata>
  <pilean:source xmlns:pilean="https://github.com/eric-vergo/PILean/ns/source/1"
      module=".." decl=".." file=".." line=".." column=".." repo=".." commit=".."
      version=".." fingerprint=".."/>
</metadata>
```

Absent optional fields are left out. Values are escaped with the writer's attribute escaping
(`&amp; &lt; &gt; &quot; &#39;`, tab, line feed and carriage return as character references).

### PNG and APNG

One `iTXt` chunk per field, uncompressed, UTF-8, with the keyword `PILean:` followed by the key
(`PILean:module`, `PILean:decl`, `PILean:file`, `PILean:line`, `PILean:column`, `PILean:repo`,
`PILean:commit`, `PILean:version`, `PILean:fingerprint`), directly after `IHDR`, so before `IDAT`
and, in an APNG, before `acTL` and every `fcTL`. The chunks have correct CRCs. The pixels and the
frames are not touched.

### GIF

One comment extension (`0x21 0xFE`) directly after the global colour table, so before the first
image and before any application extension. Its text is UTF-8 lines: `PILean source 1`, then
`key=value` for each field (the value is everything after the first `=`), each line ended by a line
feed, in sub-blocks of at most 255 bytes. A GIF comment is line based, so a value with a line
feed or a carriage return is refused (SVG and PNG carry them). The file must be a GIF89a file.

### PDF

The document information dictionary, added to the finished file by an incremental update
(ISO 32000-1, 7.5.6): after the file's `%%EOF` come one new object (numbered by the trailer's
`/Size`), a cross-reference section with that object alone, and a trailer with `/Size`, `/Root`,
`/Info` (the new object), `/Prev` (the earlier section) and `/ID` (the first string kept, the
second the first 16 bytes of the SHA-256 of the file and the new object), so the bytes of the
file before it are unchanged. The dictionary has one key per field, `/PILean:` followed by the key
(`/PILean:module`, `/PILean:decl`, …), each value a text string written as a hexadecimal string
of UTF-16BE with its byte order mark, and `/Title` (the declaration) and `/Producer`
(`PILean` and the version) beside them. The file must have a classic cross-reference table
(PILean's writer writes one), not a cross-reference stream.

## Reading

`Source.read? : ByteArray → Except String Source` finds the format by signature (PNG; `GIF8`;
`%PDF-`; otherwise UTF-8 text with an `<svg` tag) and treats everything as untrusted:

* The input must be at most 64 MiB (`maxInput`); each value at most 4096 bytes (`maxField`).
* Each key at most once (a repeat is an error); a value with a character XML 1.0 cannot carry is
  an error; unknown keys are ignored; the required keys
  must be there; `line` and `column` must be numbers; a fingerprint must have the form above.
* Nothing is executed or followed. A `repo` value is returned as text.
* SVG: a small bounded scanner over the bytes skips comments, processing instructions and CDATA
  sections, and reads only the attributes of the one `pilean:source` element, which must declare
  the namespace above (a second element, an unknown entity, a `<` in a value or a character
  reference to a character XML cannot carry is an error). The five XML entities and numeric
  character references are unescaped. There is no general XML parser.
* PNG and APNG: the chunks before the first `IDAT` are walked; the CRC of a source chunk must be
  right and it must be uncompressed. The image is not decoded.
* GIF: the extensions before the first image are walked; the comment that starts with
  `PILean source 1` is read; a larger one than 64 KiB, a second such comment or a carriage
  return in it is an error.
* PDF: the bounded reader of `PILean/Pdf/Read.lean` finds the last `startxref` in the last
  1024 bytes (followed by `%%EOF`), reads the cross-reference sections back through `/Prev` (at
  most 32, none twice, at most a million entries, sorted in `O(n log n)`), takes the newest
  trailer's `/Info` and parses that one object: nesting at most 32, strings at most 64 KiB,
  dictionaries at most 4096 keys, no key twice. Its keys `/PILean:…` must hold text strings
  (UTF-16BE with the byte order mark, no lone surrogate, or ASCII); other keys are ignored. No
  stream is decoded.
* What the readers accept is what the writers write: a value with a character XML cannot carry
  (NUL, say) is refused in every format, as the writers refuse it. One difference is kept on
  purpose: the APNG reader treats a frame delay with denominator 0 as a denominator of 100, as
  the APNG specification says; the writer never writes one.

### Links

`safeLink? : String → Option String` answers a URL only if it starts with `http://` or
`https://` (lowercase), has something after that, is at most 4096 bytes and has only printable
ASCII without `"`, `'`, `` ` ``, `<`, `>`, `\` and white space. Anything else (`javascript:`,
`data:`, `file:`, a non-ASCII character) gives `none`; a program that shows a link should use
only what this returns.

`escapeControl` writes control characters and the backslash of a string as escapes (`\n`, `\t`,
`\u{1b}`), for showing untrusted text on one line.

### Inert SVG

`Svg.isInert : String → Bool` answers whether an SVG document can be shown in a web page without
running script, loading anything from outside the document, or carrying event handlers;
`Svg.inertProblem?` gives the first reason it is not. It is a small bounded scan over the text,
not an XML parser, and it is strict: it accepts the SVG PILean writes (figures, graphs,
animations, and files with a source record) and refuses anything else that could be active.

* A document above 64 MiB is refused without being read; the work is linear in its size.
* The only markup is one `<?xml ...?>` declaration at the very start (with no `<` or `>`
  inside it), comments (without `--` inside, not starting with `>` or `->` and not ending with
  `-`, so that an HTML parser and an XML parser end them at the same place), and elements
  from a fixed list: `svg g path rect circle ellipse line polyline polygon text tspan title desc
  metadata pilean:source defs clipPath linearGradient radialGradient stop animate
  animateTransform set style`. `script`, `foreignObject`, `image`, `use`, `a`, any unknown
  element, a document type, an entity declaration, a CDATA section, any other processing
  instruction, and a tag or comment that is not closed are refused.
* Attribute names have ASCII letters, digits and `- _ : .` only, and values are quoted. Names
  starting with `on` (in any letter case) are refused, as are `style` attributes and `xml:base`.
  `href`, `xlink:href` and any name ending in `:href` are accepted only with a value that starts
  with `#`. A `url(` in a value must be followed by `#`. `javascript:` and `data:` are refused
  in any value, also with white space inside, as are the CSS image functions `image(`,
  `image-set(`, `cross-fade(` and `src(`. A backslash in a value is refused. An animation
  (`animate`, `set`, `animateTransform`) of `href`, a name ending in `:href`, or a name starting
  with `on` is refused (`attributeName` is recognised in any letter case, as an HTML parser
  reads it). An animation starts and ends on the clock only: its `begin` and `end` (in any letter
  case) must be lists, separated by `;`, of `indefinite` and clock values or offsets (an optional
  sign, digits, `:` and `.`, an optional unit `h`, `min`, `s` or `ms`); an event (`click`,
  `a.mouseover`, `accessKey(x)`), another element's timing (`a.end+1s`, `a.repeat(2)`) or the
  wall clock is refused, so no animation waits for the reader to do anything.
* Values are decoded before they are checked: the five XML entities and numeric character
  references are decoded, any other `&name;` is refused, so a reference cannot hide a word.
* The text of a `style` element may not contain `@import`, `@font-face`, `url(` that is not
  followed by `#`, `image(`, `image-set(`, `cross-fade(`, `src(`, `expression`, `binding`,
  `behavior`, `javascript:`, a backslash, a character reference, or any `<` other than the
  closing `</style>`. Text in other elements is not examined; a raw `<` always starts a tag.
* Elements are closed and nested properly, at most 256 deep; there is exactly one root element,
  `svg`, and nothing but white space and comments after it.

An SVG that passes can be placed in a page as an image or inline; the check says nothing about
whether the figure is the right one (see the fingerprint for that). Placed inline, the rules of
its `style` element apply to the whole page, as those of any inline SVG do: they cannot run
script or load anything, but they can restyle what is around the picture. The check is tested
against hand-written hostile documents; it is not proved, and no browser is part of the tests of
the core.

## `pilean-info`

```
lake exe pilean-info FILE
```

prints one `key: value` line per field, in the order of the table above, values with control
characters escaped. Exit status 0 on success; 1, with a message on standard error, if the file
cannot be read, is larger than 64 MiB, or has no valid source information; 2 on a wrong command
line. The function behind it is `PILean.Trust.infoLines`.

## Renderable figures

`PILean/Trust/Figure.lean`. A type with an instance of `ToOutputs` can be rendered to files:
`ToOutputs.outputs : α → Array Output`, each `Output` with a file-name suffix (`name`: `""`,
`"-dark"`, `"-poster"`), a `Format` (`svg`, `png`, `apng`, `gif`, `pdf`), the bytes (a function of
`Unit`, so nothing is computed before it is called; it can fail with a message) and `spec`, the
canonical encoding of what is drawn. An SVG output can also give the same picture as nodes for a
page that puts it inline (`inline`), and the problems the figure's checks report (`problems`;
see "Checks" below). The outputs of a motion also record the motion (`motion`) and its animated
SVG what a page needs to show it (`motionPage`; see "Motions" below).

| Type | Outputs |
|---|---|
| `Plot.Figure` | SVG; PNG; PDF |
| `Plane.Figure` | SVG; PNG; PDF; and, with a narrow width, SVG and PNG with the suffix `-narrow` |
| `Explorer` | the poster's SVG (with every frame for a page that shows them inline), PNG and PDF; then each frame `k` (from 0, in the order of `Explorer.frames`) as an SVG with the suffix `-frame-k`; at most `Explorer.maxFrames` frames and `Explorer.maxBytes` bytes of frames' SVG, or no output renders |
| `Graph` (default layered layout, light style, scale 1), or `GraphFigure` (graph, layout options, style, PNG scale) | SVG; PNG; PDF |
| `Animation` | animated SVG; APNG (file extension `png`); GIF; poster frame (PNG and PDF, suffix `-poster`) |
| `Plane.Motion`, `Plane.MotionPanels`, or `MotionFigure` (a motion, whether to write the APNG and GIF, frames a second) | animated SVG; the poster key's still (PNG and PDF, suffix `-poster`); the contact sheet (SVG, PNG and PDF, suffix `-keys`); each key `k`'s still (SVG and PNG, suffix `-key-k`); with a narrow rendition, the animated SVG and the stills with the suffix `-narrow`; the APNG and the GIF only with `MotionFigure.rasters` (see "Motions") |
| `Diagram.Diagram` | those of its plane figure (`Diagram.toPlane`) |
| `Picture K` (`PILean.Picture`, over a field with PILean's `Scalar` and `Approx`) | SVG; PNG; PDF, from one drawing (`Picture.drawing` with the light theme and LeAnTeX); a drawing with an error gives an error for every output and no file; the drawing's warnings are the problems of the SVG; every output carries the picture's floating parts (`Output.floating`, from `Picture.inexact`) for its page |

### Checks

A plot's labelling checks (`PILean.Plot.Check`) and a plane figure's layout checks
(`PILean.Plane.Check`) report problems at the level of the figure's `checks` field: as warnings,
which `pilean-build` prints and the Verso adapters report (the `problems` of the first SVG output
of the figure), or, at the level `fail`, as errors: every output of the figure fails, and
`pilean-build` exits with status 1. An explorer, and an animation made from plane figures
(`Plane.animation`, `Explorer.toAnimation`), carry the problems of their frames' figures, named by
frame, at the same levels.

### Inline pictures

A page may put a picture inline instead of linking its file. For every output whose `inline` is
a picture `i`, `i.document` (`Svg.document` of its size and nodes) is byte for byte the output's
bytes before the source record is added, and so exactly what the output's `spec` covers; this
holds for plots, plane figures (and their narrow renditions) and every frame of an explorer, and
the tests check it for every picture of the gallery. Each frame of an explorer is a file of its
own, with its manifest entry, SHA-256 and fingerprint, so a site check can compare every inline
`svg` element of a page with the file it was made from (after taking off what the page adds: the
theme `style` element, the id prefix, declaration links and the page's root attributes) and that
file with the manifest. The theme rules a page adds are keyed on the picture's light colours
(`InlineSvg.darkColours`), which the manifest entry records with the dark ones
(`ManifestEntry.darkColours`, `darkOpacities`, from `Output.theme`); a plane figure or a plot
whose colours that keying would get wrong is reported by its checks (`darkThemeClash`), and so is
every explorer frame drawn from one.

### The specification encoding

The specification of an output is the SVG document that PILean's deterministic writer
(`Svg.render`) makes from the figure's drawing, as UTF-8, before any source information is added:

* SVG outputs: the SVG document of the output itself, with text as shapes when the text engine's
  strings are not plain text (LeAnTeX's, the default) and, by default, for plane figures
  (`Plane.Figure.textAsShapes`); with the lettering selected, other SVG outputs have text as
  `<text>`.
* PNG and PDF outputs of a figure or a graph: the SVG document with text drawn as shapes, which
  is the drawing the PNG is rasterised from and the PDF is written from (the rasteriser and the
  PDF writer are not part of the specification; they are covered by the renderer's identity, see
  "The fingerprint"), so a figure's PNG and PDF share a fingerprint.
* An animation's APNG and GIF: the animated SVG document, which holds every frame; the poster
  (PNG and PDF): the SVG document of the poster frame.
* An explorer: the poster's SVG, PNG and PDF as for a figure; each frame's SVG, the SVG document
  of that frame.
* A picture: the SVG document of its drawing, with every text as outlines, for its SVG, PNG and
  PDF.
* A motion: the animated SVG and, when written, the APNG and the GIF: the animated SVG document of
  the checked route; each key still and the poster: those of the key figure, as for a plane
  figure; the contact sheet as for a frame of an explorer.

The specification covers what is drawn: the sampled values of a function (the points the figure
takes), data, colours, sizes, text and layout. It does not cover the function's code, nor
anything that does not change the drawing. The declaration's source text is covered separately,
by the source hash.

### Motions

A motion of plane figures (`PILean.Plane.Motion`), or a picture of several motions as panels on
one clock (`PILean.Plane.MotionPanels`), is a figure of the build like any other
(`PILean/Trust/Motion.lean`). Its outputs read the motion checked once (`CheckedMotion`): a
checked motion is made only from a motion or a picture of panels (`Motion.checked`,
`MotionPanels.checked`), which compute the report of its checks themselves; its constructor is
private and no function takes a report, so a report with its problems removed cannot be turned
into one, and an instance of `ToCheckedMotion` for another type goes through one of the two (the
tests check that the forgeries do not compile). The animated SVG is the checked route's (`svg?`),
never one of the routes that end in `Unchecked`.

* **Check levels.** A motion's checks apply at its `checks` level. Under `fail` (the default) an
  error stops it. Under `warn` its errors are warnings on the animated SVG; under `ignore` they
  are not reported. In both, a move that misses its key is drawn as a crossfade, and the files
  are written. Whatever the level, a motion is stopped when it is not well formed (a caption per
  key, one step fewer than keys, the poster among the keys), when its written picture has an id
  twice (actor ids that differ but are written alike, such as `a b` and `a_b`), when its poster
  is a key that is not a still (`MotionKey.still`), when PILean's writer divides a segment of its
  timeline into parts whose ends are not sound (`unsoundSegments`: a fault of the writer, not of
  the motion), and, for a picture of panels, when its panels use different text engines. A
  stopped motion renders no
  file: every output fails with the messages of what stops it and has no inline picture, theme or
  page data, and `pilean-build` exits with status 1 having written nothing. A narrow rendition is
  also stopped by its own errors under `fail`. The direct outputs of a motion or a picture of
  panels (`svg?`, `animation?`) stop at every level for a motion that is not well formed and for
  segments divided unsoundly, as the checked route does. A poster that is not a still is an
  error of the motion: under `fail` it stops the direct outputs too, at `warn` and `ignore` only
  the checked route. An id written twice and the panels of a picture drawn with different text
  engines are not errors of the motion: they stop the checked route (`ToCheckedMotion`, the one
  builds use) at every level and the direct outputs at none.
* **What is recorded.** Every file of a motion has its own manifest entry with SHA-256 and
  fingerprint, and records the motion, in its source record (the key `motion`) and in its
  manifest entry (the keys `kind` … `narrow`), which `pilean-verify` compares: the number of key
  frames, the length of the cycle in seconds, exactly, the number of captions, the check level
  (`fail`, `warn`, `ignore`), the number of problems that the strict level (`fail`) treats as
  errors and that did not stop it (`errorsLeft`; the motion is checked as at `fail` to count them,
  whatever level it was built at, so a problem `warn` turns into a note still counts; the errors
  of a rendition that is stopped are not left), whether it has a narrow rendition (`narrow`), and,
  when some key is not a still, the keys that are (`stills`: `;stills=0,1,3` at the end of the
  source record's value, `"stills": [0, 1, 3]` in the manifest; written for no other motion). A
  `pilean-verify` older than this key refuses such a manifest and such a record (an unknown key,
  a record of seven fields): it fails safe.
  Reading the manifest also requires that the files of a motion list exactly the animated SVG and
  the stills it counts (the SVG and PNG of every key, or of exactly the keys `stills` lists, each
  named by its key), at each width the record says it has (`motionKeyProblem?`), so a folder
  without the narrow rendition its motion records, or with a still of a key the record does not
  count as one, is refused. Its standing is recorded as
  for any figure.
* **Strict by default.** `renderOutput`, which `pilean-build` and the Verso adapters' site builds
  both use, refuses every output of a motion that was not checked strictly (built at a level
  other than `fail`, or with errors left), unless the build is given `--allow-unchecked`
  (`BuildOptions.allowUnchecked`); `pilean-build` also refuses such a motion before rendering
  anything. `--require-checked` is accepted and is the default. A figure's standing is not
  enforced by default: `--require-standing` stays an option, as the existing sites use it.
* **Inline in a page.** The animated SVG's output carries `MotionData` (`Output.motionPage`): the
  record; the moving picture without the file's `title`, `desc`, reduced-motion `style` element
  and poster group (`live`, with the theme's colour pairs, which the manifest records as for any
  inline picture), so that a page's own rules decide what is shown under reduced motion; the
  stills with their captions and the poster's position among them (`stills`, a `FrameSet` whose
  picture `i` is the file `-key-k`'s picture, `k` the key `stillKeys` gives for it); the table of
  the steps (`MotionStepRow`: per step its duration, whether it is idle, and each move with its
  panel, actor, kind, centre and exact fraction of a turn or vector, the window of a fade in part
  of its step, and what the animation draws for it: the move, or `crossfade` when it does not
  land); and every rest (`MotionRestRow`: its key, its duration, whether the key is a still, and
  the fades during it with their windows).
  The file's root holds, in order, the title and description, that `style` element, the nodes of
  `live`, and the poster group, so a site check can rebuild the file from what the page shows; the
  tests check this for every golden motion.
* **What a page may say.** The standing ("Illustration." or the linked theorem), then
  `MotionData.words`: "An animation drawn from N key frames; the stills are the key figures as
  drawn." (with ", S of them shown as stills" after "key frames" when some key is not a still),
  then what the browser does between key frames, built from the moves the animation
  draws (`MotionData.betweenWords`: it turns drawn items about the stated centres, slides them
  along the stated vectors, fades items in or out, changes the outlines of drawn items,
  crossfades items whose declared move does not land, crossfades items that change without a
  declared move, or nothing moves), and, for a motion not
  checked strictly (`MotionData.unchecked`, which a page must show), what that means
  (`MotionData.checkWords`: the level it was built at, and how many problems the strict level
  treats as errors did not stop it, or that the strict level finds none). Whether the key figures'
  data is exact is the author's to say, in the figure's description: a key may be drawn from
  floating-point data. The step table goes with it. A motion is marked `@[figure illustration]`
  unless a theorem is linked to it; `figure_links` works for a motion as for any figure, and its
  rule is the same: the theorem's statement names the motion's constant. What a theorem about a
  motion can state is its key figures and its declared moves (`motionLinkedWords`); the frames the
  browser draws between the keys are not part of any statement.
* **What is verified, at each level.** At every level: each still is, byte for byte, the key as
  drawn (the plane figure `Motion.keyFigure k` as the plane figures' pipeline draws it; the
  picture's key `MotionPanelsReport.keyStillSvg k` and `keyStillPng k`), and the record says the
  level and whether errors were left. At `fail` with no error left: each declared turn or slide
  carries its actor onto the next key (within 0.01 px), the whole baked drawing is within 0.05 px
  of the still at every rest (in the part of the rest after its fades), and the written SVG read
  back agrees with the baked drawing in every actor's position and opacity at the middle of every
  segment of the timeline, the parts of a divided step or rest included (`Motion.problems`; for
  panels, the same for every panel and for the composed picture). A key that is not a still is
  checked as every key is (its arrival, its rest, the writer at its rest); only its still is not
  written, and nothing of it is recorded but its place in the record's count of keys. Every fade
  declared in a rest or in part of a step is checked against its keys (an appearance's actor in
  its key and not in the one before, a disappearance's the other way round, the actor not moving
  in the step before a rest it fades in, one fade per actor, its window inside its rest or step,
  the rest going on after its last fade, the windows of one rest apart or the same, no window in
  a step sampled for a morph, in a picture of panels by any panel), and every step cut at the ends
  of windows keeps its easing exactly at every boundary (`Easing.part`, a refused part halved,
  `easedParts`) or the motion has an error. The segments of the timeline written tile its cycle
  (`Motion.timeline_tiles`, `MotionPanelsReport.timeline_tiles`, theorems). At
  `warn` or `ignore`, none of that holds for the steps the strict level's errors name: the record
  says the level and the number of such errors (`errorsLeft`), the step table marks each move
  drawn as a crossfade, and the page must say so; by default no build writes such a motion. The
  browser's drawing between the keys is not part of the build at any level:
  `tools/motion-browser-check.py` measures it in Chromium and Firefox (and
  `tools/webkit/webkit_check.py` the positions and opacities in WebKit), outside `lake test`:
  positions at every rest and through every turn and slide, and the opacity of every appearance and
  disappearance before, in and after its window. Pixels are compared with the stills at the rests
  only: an item drawn where it should not be, visible only in the middle of a step (a layer left at
  some opacity between two rests that show it at none, or drawn in the wrong place between two
  places that are right), is not seen by a pixel comparison; the writer-against-baker check holds
  every marked actor's position and opacity at the middle of every segment, and the opacity samples
  hold each declared fade, but an item that is no actor is held only at the rests. An illustration
  carries no theorem, and a linked theorem says what its statement says.
* **What a page that shows a motion must do.** A page adapter:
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

  The Verso adapters do so (`docs/DESIGN.md`, "A motion shown in a page"). (1) The site's build
  renders every output through `renderOutput` and keeps a motion's page data
  (`SiteFile.motion`) only from an output that rendered; by default `renderOutput` refuses a motion
  not checked strictly, and the build fails (`--figure-allow-unchecked`,
  `SiteOptions.allowUnchecked`, builds one for a draft). (2), (3) The figure's page shows
  `MotionData.words` and the table of the steps with `MotionMoveRow.words`, with the panel's name
  for a picture of panels and a crossfade marked. (4) Every string is text of the HTML writer,
  which escapes it; the moving picture is written by the SVG writer, which escapes its attributes
  and text. (5), (6) PILean's site checks (`tools/site/`) do the rest for any site built with the
  adapters: `inline_check.py` holds every moving picture of a page to its file so, with the page's
  prefix also taken off every `data-pilean-actor`, takes the poster key from the page
  (`data-pilean-poster`) and that still's file from the manifest with its SHA-256, holds the still
  over the picture and the list of stills to the motion's key files, holds the player's times, marks
  and captions to the manifest's cycle and the stills, and refuses a motion the
  manifest does not record at `fail` with no error left; `markup_check.py` finds nothing active
  in a motion but the page player's controls, exactly the ones it has and hidden until its script
  runs, and in a caption nothing but text and formulas made of the parts that the document's
  typesetter writes (no script, event attribute, link, other form control, embedded content, animation started
  by anything but the clock, or tab stop but the picture's own); `page_check.py` finds the
  motion's words, its steps and its captioned stills on its page; `motion_browser.py` checks what
  the reader sees in Chromium against expectations written from Lean, and `player_browser.py` that
  the player stops at the steps' pictures and shows their captions. A scene's picture is held to its
  file `-live`, and its stills and captions to its poster and pause points, by `inline_check.py`; no
  record of the manifest holds the player's times of a scene. A site that shows motions
  runs PILean's site check (`verso/README.md`, "Site checks").
* **Accessible names.** The animated SVG's own `title` (the motion's title) is the first `title`
  child of the root; the build writes the source record after it and the `desc`, so the record's
  title (the declaration's name) does not become the picture's accessible name. The contact
  sheet's SVG, whose text is drawn as shapes, has a `title` and a `desc` listing the captions.
* **Inertness.** Every SVG a build writes passes `Svg.isInert` (the build refuses one that does
  not, and `pilean-verify` reports one as `not inert`); a motion's animations start on the clock
  (`begin="0s"`), and an animation started or ended by an event or by another element's timing is
  refused.

## The attribute `figure` and `figures%`

`PILean/Trust/Attr.lean`, the modules of the checks that it imports (`PILean/Trust/Opacity.lean`,
`PILean/Trust/Decode.lean`) and the audit's modules are the parts of PILean that import `Lean`; the
library proper does not. `@[figure]` on a definition whose type has a `ToOutputs` instance records
the figure in an environment extension, which is exported with the module. It is an error for a
private declaration, for a `noncomputable` one (no code draws its picture), and for a type without
such an instance.

It is an error too when the picture would not be drawn from the value that the kernel checked
(`figureCodeProblem?`). The check walks the declaration and every constant of the figure's own Lake
package that its value uses, directly or through other values. It refuses a constant that is
unsafe, a `partial def`, opaque, or has `@[implemented_by]` or `@[extern]`. The code that runs for
such a constant is not the value that theorems about the figure describe. A link walks further: it
walks every constant outside the trusted libraries ("The trust boundary" below). `figures%` checks
the figure again and fails on such a figure.

The check of the code reads declarations; it cannot see the compiled code itself, which a module
stores in its `.olean` file apart from the declarations. A command of the module can replace it
(`Lean.IR.declMapExt`), so that the code that runs for a figure gives another picture than the value
that the kernel checked. So for a picture (`PILean.Picture`) of the standing `linked` or
`linked-floating`, `figures%` and `site_figures%` also rebuild the picture from the kernel's term of
its value (`PILean.Trust.Decode`, as the audit does) and run its compiled code, and fail when the
two pictures differ (`compiledPictureProblem?`). The build then draws by compiled code that gives
the picture that the audit draws. The attribute records:

* the module, the declaration's name, and the file (the module's name with `/` for `.` and
  `.lean`: `PILeanTest/Examples.lean`; never an absolute path);
* the line (from 1) and column where the declaration starts, taken from the range Lean stores for
  it: the start of its doc comment when it has one;
* the SHA-256 (hexadecimal) of the declaration's source text, the text of that range, taken from
  the file being elaborated.

Lean stores the range only after the attributes are applied. Thus the attribute adds a command
elaborator for declarations and `attribute` commands that mention `figure`. It elaborates the
command as usual and then records its figures.

The term `figures%` becomes an `Array FigureEntry` where it is used. It has one entry for every
registered declaration of the environment (imported modules included, and the declarations above
it in the same module), sorted by module and then declaration name. Each entry holds the recorded
data and the figure's outputs, drawn by the instance of `ToOutputs` that Lean finds there. That
instance is written into the term, so the instance that the check saw is the instance that draws.

### The typesetter

LeAnTeX's code sets the texts of a figure: compiled code runs it for two opaque constants of
PILean's library, `PILean.Text.TeX.set` and `PILean.Text.TeX.pieces` (`implemented_by` their
implementations). The code walk accepts these two and no others (`runProblem?`): the constant must
be declared in `PILean.Text.TeX`, a module of PILean's own Lake package loaded from the folder of
the module of the check (`isLibraryModule`), and implemented by its implementation of that module
(`opaqueImplementations`). A constant of another package or folder with one of these names, or one
with another implementation, is refused as any opaque constant. A figure's own code may not use
them (`typesetterUseProblem?`): their result is what LeAnTeX's compiled code gives, not a value
that the kernel checked. `#assert_typesetter_opaque` checks that no theorem depends on their
implementations.

The limit: a figure's value can still use PILean's functions that measure or set a text
(`TextEngine.measure`, `TextEngine.width`, `TextEngine.set?`, `TextEngine.pieces?`), which reach the
typesetter inside PILean's library. Such a value names the function in its statement, and the
kernel cannot evaluate it; what it gives is LeAnTeX's, as the boxes and glyphs of every text are. A
picture (`PILean.Picture`) whose value uses one of them cannot have the standing `linked` or
`linked-floating`: its value does not rebuild from the kernel's term, so the build refuses it and
the audit does not establish it ("The render check").

### Compiler-made constants

Lean makes some constants from a declaration. The checks accept these by their structure, not by
their names, and not by a flag of the environment. Meta code can set the flags
(`markAuxRecursor`, `Match.Extension.addMatcherInfo`, `addProjectionFnInfo`, `markNoConfusion`), so
a flag is no evidence. The pins of the class `linked` (`needsPin`) spare these definitions only:

* The definitions that Lean's constructions derive from an inductive type: `casesOn`, `recOn`,
  `ctorIdx`, `ctorElim` and each constructor's `elim`, `noConfusionType`, `noConfusion` and each
  constructor's `noConfusion`, `below` and `brecOn` (`isDerivedConstruction`). The check declares
  a copy of the type's group under new names on a scratch environment, runs Lean's own
  constructions on it in the order of Lean's elaborator, names the results back and compares the
  values, up to the names of the universe parameters (`rebuiltConstructions`). The scratch
  environment is discarded. A nested or unsafe type is not rebuilt, so its definitions need pins.
* Projections: a definition whose value is `fun ps self => self.i` for a structure-like inductive
  type, with `self` of type `S ps` and `i` a field of its constructor (`isStructureProjection`).
* Matchers of constructor patterns that do not overlap (`isPlainMatcher`). The type must be that of
  a matcher, with the motive a bound variable, and each alternative's result `motive t₁ …` with
  patterns of constructors and of the alternative's variables, each variable once (a variable of
  type `Unit` or a proof can occur nowhere). Natural number literals up to 64 count as their
  constructors. No two alternatives match a common value. The value is a tree of `casesOn` of
  derived constructions whose leaves apply alternatives to variables, fields, `Unit.unit` and
  proofs, with no literal and no other constant. Then the kernel accepts the value only if each
  case gives the alternative of that case with the fields in their places. A `match` with a final
  `_`, with other literals, or with dependent elimination needs a pin; `figure_pins%` writes it.
* Constructor indices, as below.

Any other definition needs a pin: one marked by meta code, a private one, or one named `proof_1`,
`eq_2` or `helper.match_3`.

* The constructor index `I.ctorIdx` of a type with two or more constructors has
  `@[implemented_by I.ctorIdx._impl]`, an unsafe function that reads the constructor's tag. Derived
  `BEq`, `DecidableEq` and `Ord` reach it. The check accepts it only as Lean makes it
  (`isLeanCtorIdx`). `I`, `I.ctorIdx` and `I.ctorIdx._impl` are in one module. `I` is safe, and the
  runtime does not represent it in its own way. The value of `I.ctorIdx` is the `casesOn` term that
  `Lean.mkCtorIdx` builds: PILean builds it again and compares. `_impl` is unsafe, with the value
  `fun … x => getObjTagNat x`. A hand-written `@[implemented_by]` named like it is refused.
* A derive handler writes a `partial def` for `Ord` on a recursive type, and for `BEq`, `Repr`,
  `Hashable` and `Ord` on mutual types. The kernel sees an opaque constant, so no kernel-checked
  equation says what runs. These stay refused. The message names the derive handler and asks for an
  instance by structural recursion, or for a value without it.
* `@[computed_field]` puts `@[implemented_by]` on `casesOn`. It stays refused.
* A `@[csimp]` theorem makes the compiler run another function in place of one. Its equation is
  proved, but the function that it swaps in is what runs. The walk follows the function that a
  `@[csimp]` theorem swaps in for each constant that it meets. It also follows every function that
  such a theorem swaps in for a function of a trusted library, because the compiled code of a
  library's instance can be inlined into the figure's code. A module with such a swap to
  `@[implemented_by]` code thus has no link at all.

### The trust boundary

A check trusts the code of these modules only, and walks every other constant (`trustedModules`):

* Lean's own libraries: the modules of the roots `Init`, `Std`, `Lean` and `Lake` that no Lake
  package built and whose `.olean` file, as Lean finds it on the search path, is in the library
  folder of the
  toolchain that runs (`isToolchainModule`).
* PILean's library: the modules of the root `PILean` in PILean's own Lake package, the package of
  the module that holds the check, loaded from the folder that module was loaded from
  (`libraryRoots`, `pileanPackage?`). PILean's tests (`PILeanTest`, `PILeanTestAux`), its examples
  and its other packages are not trusted.
* LeAnTeX, PILean's typesetter: the modules of the roots `LeAnTeX` and `LeAnTeXFonts` that the
  Lake package `leantex` built, loaded from the folder of its module `LeAnTeX`, which is not the
  toolchain's, PILean's or the figure's folder (`leantexLibraryRoots`, `trustedModules`). PILean
  names it with the revision of the build's record of it (`builtinLibraries`, "The LeAnTeX of the
  build" below), and the checked texts name it. A clause `trusting LeAnTeX` is refused: PILean
  trusts it without one.
* The renderer of a site: for `site_figures%`, the modules of the Verso adapter's package that have
  the root of the module of `SiteOutputs`, loaded from the folder of that module
  (`TrustScope.renderer`).
* The libraries that a link names: `figure_links fig thm trusting Mathlib, LeanTeX` also trusts the
  modules of the roots `Mathlib` and `LeanTeX`, for this link only. With no clause, nothing else is
  trusted.

The module of the figure and the current module are never trusted.

Trust is decided by the module's package of origin, as the `.olean` file records it, and by the
file of the module. Lean records in each `.olean` file the Lake package that built it, and
`modulePackage?` reads it. The check finds the file of each module as Lean finds it when it
imports by name: `findOLean` on the search path of the process, with every symbolic link resolved
(`moduleLibDir?`). Lake also hands Lean the files of the modules that it builds itself
(`importArts`); these are the files in the packages' build folders, which are on the search path.
A module of the toolchain is not among them, so Lean finds it on the search path. Then these rules
apply to every trusted module (`originProblem?`):

* The folder that the file is in holds the files of modules of one Lake package only, or of none.
* When the workspace's `lake-manifest.json`, in the current folder, names the package, the folder
  is inside that package's folder. The folder of a package that Lake clones is the folder of the
  package's name, without the guillemets that the manifest writes around a name such as
  `«my-package»`, in the workspace's folder of packages, and the folder below it that the manifest
  records as `subDir`, when it records one (`clonedPackageDir`, `workspacePackagesIn`). The manifest
  is read as data; nothing is run.
* A module of Lean's own libraries has no package and is in the toolchain's library folder.
* A module of PILean's library is in the folder of the module that holds the check.
* The modules of a named root are all in one folder, which is not the toolchain's, PILean's or the
  figure's (`namedTrustProblem?`).

A package can name a module `Std.Evil` or `PILean.Evil`, but that module is not in the toolchain's
folder or in PILean's package. A hand-made `.olean` file of a toolchain module's name, put in a
folder that comes first on the search path, is not in the toolchain's folder, so it is not trusted.
Lake also refuses a workspace with such module names. A package that names a module `PILean.X`
cannot import it, because Lake resolves the root `PILean` to PILean's package.

The limits of this rule:

* It ties trust to the files on disk of this build: which file the search path gives for each
  module, which package that file records and which folder holds it. When Lake hands Lean a file
  from elsewhere, such as a cache of build artifacts, the check reads the search path's file, not
  that one. It does not establish what is in the files. Prebuilt or
  downloaded `.olean` files hold whatever the archive holds, and so does a file that someone
  changed in place.
* PILean's library is the package that holds the check. A project that requires a changed copy of
  PILean gets the labels of that copy.

The author of a figure controls the project and its build: its sources, its meta code, macros,
initializers and options, its lakefile, the packages it names, its build files, records, manifest
and site. Code that runs while the project is elaborated can forge a label, and so can an option.
Examples are a macro that replaces `figures%`, a table of figures made by hand with
`withStandingUnchecked`, meta code that removes an attribute such as `@[implemented_by]` after the
figure is compiled, a theorem that the kernel never checked because the option
`debug.skipKernelTC` was set, changes to the environment by `unsafe` casts, and a changed copy of
PILean. So a label in a record or on a page is the build's claim. A page puts the lead "Claimed by
the build:" in front of it (`claimLead`), and every checked text ends with these sentences
(`claimLimitText`):

The build that made this file claims this label. Someone who controls that build can make a false
label. To establish it, get PILean yourself and run its audit on this project. The audit checks the
theorem and its proof. For a PILean.Picture with a linked or linked-floating label, the audit
checks the floating parts and hiding rules with the kernel. It rebuilds the picture from the
kernel term and checks ink placement and visibility in both themes at native and quadruple
resolution. These samples are not a proof of readability. The audit does not check other
renderings, this page or the statement that this page shows.

A label is established only by `pilean-audit` that a third party runs from a PILean and a Lean that
they got themselves ("Establish a label yourself" and "The audit" below).

A named root must pass these checks (`namedTrustProblem?`):

* It is not a root of Lean's own libraries, of PILean's library or of LeAnTeX, which need no
  clause.
* At least one imported module has it, and all its modules come from one Lake package.
* That package is not the package of the figure's module or of the current module. PILean checks
  the author's own code; it does not trust it.
* Every module of that package in the environment has a named root.

So a module `Mathlib.Evil` in the author's package makes the root `Mathlib` come from two packages,
and the clause is refused. The limit: PILean cannot tell the real Mathlib from another package
that calls its modules `Mathlib.…`. It records and shows each root with the Lake package that its
modules come from, as `Mathlib (package mathlib)`; a fake shows `Mathlib (package fakemathlib)`.
When the workspace's manifest records the package's source (a URL and a revision), it is shown too,
as `Mathlib (package mathlib, source URL at REV as the build recorded it, not checked)`
(`trustedRootText`, `trustedRootTexts`). PILean does not check that source. The reader judges it.

For every link, PILean records the named roots (`LinkRecord.trusts`). The table of figures puts
the roots of the theorems of a figure's standing, with their packages, on its outputs
(`Output.trusted`). A build writes them into each file's source record (`trusted`) and into the
manifest. A figure's page says, directly under the label and with the same weight:

The author chose to trust these libraries: L₁, L₂.

The audit takes such a library as given only when the auditor asks for it (`--trust`, "The
audit").

What the boundary covers, for a link:

* The walk of the picture check (`pictureProblem?`, `codeProblem?`) follows every constant outside
  the trusted modules that the figure's value uses, through other values. Instances inside the
  value (`OfNat`, `ToString`, `Decidable`, coercions) are constants of the value and are walked.
* The pins of the class `linked` (`figurePinProblem?`) are asked of every such definition.
* The instance of `ToOutputs` (or of a site's `SiteOutputs`) that draws the figure must use only
  constants of trusted modules (`rendererProblem?`).
* The instance is found again where the link is made, where `figures%` or `site_figures%` is
  elaborated, and in the Verso adapter. The link records its constants (`LinkRecord.renderer`).
  Where the table is made, another instance (a scoped instance, a local one, one of higher priority,
  or the instance left when `attribute [-instance]` removes PILean's) makes `figures%` fail
  (`figureStandingTrust`).
* `#assert_figures_pinned` asks the pins with the same boundary, with the roots that each link
  names.

### The link commands

Two commands link a theorem to a registered figure. The check classifies each linked theorem
(`linkClass`); the author does not choose the class. A theorem has a class only if it is a
theorem, depends on no `sorry` and on no axiom other than `propext`, `Classical.choice` and
`Quot.sound`, and its statement names the figure itself (`figureTheoremProblem?`, the rule
below). Also, the roots that its link names must pass `namedTrustProblem?`, and the picture of the
figure must be drawn from its value (`pictureProblem?`, item 5 of "The unconditional equation"
below). The classes are `linked`, `partial` and `conditional`. This document names them in this one
order everywhere. It is the order in which a figure's standing is chosen ("Standing"). It is not an
order of strength: a theorem of the class `partial` can say little about the figure, and a theorem
of the class `conditional` can say much. Only the class `linked` says that the statement is an
equation of the figure.

1. `linked`: the theorem is an *unconditional equation* of the figure (`unconditionalProblem?`,
   "The unconditional equation" below).
2. `partial`: the theorem is not an unconditional equation of the figure and does not have the
   class `conditional` (item 3). It has no hypothesis in front of its statement, and a part of it
   names the figure and is in the grammar of parts free of hypotheses ("The binders and the
   parts"). Examples are a statement about `fig.items`, an inequality, a property, an equation the
   rule does not accept, and an equation whose value is not written out.
3. `conditional`: a condition is in front of the statement, or each part of it that names the
   figure is outside the grammar of parts free of hypotheses ("The binders and the parts" below,
   `conditionProblem?`). A condition is a hypothesis, or a variable over a type that the check
   cannot show to have an element.

The commands:

* `figure_links fig thm` (or `figure_proves fig thm`, another name for it) is an error, so the
  module does not build, unless the class is `linked`. Its message names the class that
  `figure_links_weak` would give the theorem. The links are kept in an environment extension
  (`strongLinks`).
* `figure_links_weak fig thm` (or `figure_links_under_hypotheses fig thm`, another name for it)
  is an error only when the theorem has no class. The links are kept in a second extension
  (`weakLinks`).
* Each command takes the clause `trusting A, B, …` after the theorem.

No command links a theorem to a figure whose picture can differ from its value. No label of a
linked theorem would be true of such a picture.

The rule that the statement names the figure, exactly (`statementNamesFigure`, with
`ruleStatement`):

1. The statement of `thm` is taken as Lean elaborates it and reduced, everywhere in the term and
   until nothing is left to reduce, by three steps and no others: a `let` or `have` is replaced
   by its body with the value put for the variable; `letFun v f` (the form `have` took in
   earlier versions of Lean) becomes `f v`; an application of a `fun` to arguments is
   beta-reduced. A declared statement has no metavariables, so none are instantiated.
   Eta-reduction is not applied: it removes a binder and a variable, never a constant, so it
   could not change the outcome. A statement whose reduction runs past Lean's limits
   (heartbeats, recursion depth) is refused with Lean's error.
2. The constant `fig` must occur in the result.

Where `thm` is declared is not part of the rule. It is usually the figure's module. In the
Mathlib package it is a module that imports the figure's: the figure's module imports nothing
from Mathlib, so that the program that draws it does not contain Mathlib, and the theorem needs
Mathlib.

What this means:

* A field of the figure is a projection applied to it, so a statement about `fig.panels`,
  `fig.edges`, `fig.nodes` or `fig.frameSeq` names the figure. The usual shape begins with an
  equation that says what the figure holds, `fig.panels.map (·.series) = #[#[s₁, s₂]]` or
  `fig = builder data`, and goes on about `s₁` and `s₂`, or about `data`.
* No definition is unfolded. A statement about a definition the figure is built from (a series, a
  data list, a relation), or about a term that happens to equal the figure, does not name it and
  is refused: the figure could be changed and leave such a statement true.
* A name that occurs only in the value of a `let` the statement does not use, or only as the
  argument of a `fun` that discards it (`(fun _ => P) fig`, also when the `fun` is passed
  through other `fun`s first), does not count: the reduction removes it.
* The reduction stops at definitions, so a name that a definition would discard still counts.
  These are accepted although the figure plays no part in what they say: a `match` on the figure,
  a projection of a structure or pair built around it (`(fig, P).2`), and a definition that
  ignores an argument (`Function.const _ P fig`).
* The rule is about names; it does not judge what the statement says. A statement that names
  the figure and says nothing of substance about it passes: `fig = fig`, a property that holds of
  every figure, and the shapes of the previous item. What the theorem says is for its reader to
  judge (`docs/PROOFS.md`).

A link is a pointer from a picture to a statement to read, not a certificate that the picture is
correct.

### The unconditional equation

The class `linked` asks seven more things, of the statement as the rule above reduces it and of the
figure (`unconditionalProblem?`):

1. *No hypothesis is in front of the statement* (`leadingBinderProblem?`). The binders in front
   of the statement are its universal quantifiers and hypotheses, with a reducible definition at
   the head unfolded first, so `@[reducible] def Imp a b := a → b` does not hide one. They are
   examined from the left, each in the context of the binders before it only.
   * A binder whose type is a proposition is a hypothesis and is refused: `(h : 2 + 2 = 5) → …`
     and `∀ n : Nat, n < 0 → …` are refused, and so is an instance argument of a class that is a
     proposition.
   * An instance argument whose class mentions a variable before it is a hypothesis about that
     variable and is refused: `∀ (α : Type) [Inhabited α] (x : α), …` assumes that `α` has an
     element.
   * Any other binder is a variable, and its type must have an element for every value of the
     variables before it (`noElementReason?`). The check asks Lean's instance synthesis for an
     instance of `Nonempty T`; an instance of `Inhabited T` gives one. A variable over `Empty`, or
     over a type with no such instance, is refused, also when the type has elements. A failure or a
     timeout of the synthesis refuses the variable.
2. *The instance is checked twice.* Every constant that the instance term uses, directly or
   through the values and types of other constants, must be safe, must depend on no `sorry` and on
   no axiom other than the three standard ones, and must not be a `partial def` outside Lean's own
   libraries (`elementProblem?`). Then the kernel must accept the term as a safe definition of
   type `Nonempty T`, closed over the variables before it, on a copy of the environment that is
   not kept (`kernelAccepts`).
3. *One of its conjuncts states the figure* (`statementPins`, `pinOf?`): `fig = t` or `t = fig`,
   or `∀ x₁ … xₙ, fig x₁ … xₙ = t` for a figure that is a function. The conjuncts are those of the
   statement under the binders in front of it, split at `∧`, with a reducible definition at the
   head of each unfolded. The value `t` must not mention a variable of the statement.
4. *The value is not built from the figure* (`valueReaches?`). No constant that `t` uses,
   directly or through the type or the value of another declaration, may be `fig`. So `fig = fig`,
   `fig = alias` with `def alias := fig`, and `fig = other` for another registered figure defined
   as `fig` are refused.
5. *The picture is drawn from the value that the kernel checked, by a trusted library*
   (`pictureProblem?`). The code walk and the instance check of "The trust boundary" pass. No class
   applies to a theorem of a figure that fails them, so the figure is an illustration.
6. *The value is written out* (`figurePinProblem?`). The statement also pins each definition
   outside the trusted modules that `t` uses, directly or through other such definitions: `c = …`,
   or `∀ x, c x = …` for a function, with a value that is not built from `c`. The trusted libraries
   are vocabulary. So `f39b = f39a` for a figure `@[figure] def f39b := f39a` is not `linked`: its
   value is only the name of another definition, and a page that shows the statement shows
   nothing of the picture. With `f39a = …` written out too, it is. The figure's own equation
   `fig = c` does not also pin `c` as `fig`: for these pins each conjunct is read once
   (`statementPins` with `once`). The definitions that Lean makes from a declaration need no pin
   (`needsPin`, "Compiler-made constants" above). The test is by value, not by flag or name.

`figure_pins% fig` writes the pins (`figurePinTargets`): it is the conjunction `c₁ = v₁ ∧ … ∧ cₙ =
vₙ` of every definition outside the trusted libraries that the figure's value uses, directly or
through other such values, that needs a pin, each with its value as the kernel checked it, in the
order of a walk in breadth from the figure's value. It is `True` when there is none. A clause
`trusting A, B` trusts further roots, as for the link commands; the roots of the figure's own
package cannot be named. An author writes

```lean
theorem fig_spec : fig = … ∧ figure_pins% fig := ⟨rfl, by figure_pins⟩
```

The tactic `figure_pins` proves each pin by `Eq.refl`, which the kernel checks by unfolding the
definition. The statement that the kernel checks holds every pin written out, and the rule of the
class `linked` reads them as it reads pins written by hand. The generated conjunction carries an
annotation (`figurePinsKey`) with the number of pins. A figure's page shows the source, which names
`figure_pins%`, and then the pins folded: "The statement also states the values of N definitions.
figure_pins% writes them into the statement, and the kernel checked them as part of it. Open this
to show them." Opened, it lists each pin as Lean prints it.

7. *A picture hides no mark and adds none* (`pictureHidingProblem?`): for a figure that is a
   picture, the kernel computes that `(Picture.hidden fig).isEmpty` is `true`, with the instance of
   `Scalar` that draws the picture and no instance of the author's ("What a picture can hide",
   "Pictures").

Then the theorem gives `fig = t` without condition, and `t` does not depend on `fig`. The kernel
checked the theorem and the instances. It also checked each constant that they depend on, except
what Lean itself trusts.

The checks look for an instance in the author's environment in three places, and none decides a
standing by itself: the instance of `ToOutputs` (or of a site's class) that draws the figure, whose
constants must all be of trusted modules (`rendererProblem?`), and which must be the same where the
table of figures is made (`figureStandingDecls`); an instance of `Nonempty` for the type of a
variable in front of a statement, which the kernel checks as a definition and which must use no
axiom other than the standard ones (`noElementReason?`); and the instance of `ToOutputs` that a
type needs to be registered at all (`@[figure]`). The decisions about a picture take their instance
of `Scalar` from the accepted instance of `ToOutputs` and synthesize none (`pictureScalar?`).

### The binders and the parts

The class `conditional` applies when one of two things holds (`conditionProblem?`):

* The check of item 1 above finds a condition, with every definition at the head of the statement
  unfolded first (`headForm`, `leadingBinderProblem?` with `unfold`). `headForm` reduces the head
  with `whnf` at every transparency: it unfolds definitions, also irreducible ones, and reduces
  `ite`, `dite`, `cond`, a `match` and a recursor on a literal. It keeps a negation: `¬ p`, and
  `p → False`, is a statement, not a hypothesis `p` in front of `False`. Thus a theorem `Stmt fig`
  with `def Stmt d := ∀ _h : 2 + 2 = 5, d = t` has a hypothesis in front of its statement.
* No part of the statement under those binders names the figure and is in the grammar below
  (`partProblem?`, `plainProblem?`). The parts are the conjuncts and the fields of a structure of
  propositions (an inductive proposition with one constructor, no indices and only propositions as
  fields, such as `Iff`), with the head reduced.

A part counts as free of hypotheses only if it is built from this closed grammar. Each proposition
is taken as it is, with reducible definitions unfolded, and then reduced at its head (`headForm`,
`whnf` at full transparency). The grammar:

1. `True` and `False`.
2. An atom: an equation `a = b` or `HEq a b`, or a relation of `atomInstances` (`≤` and `<` of
   `Nat`, `Int`, `Float`, `Rat`, `Char` and `String`, and `∈` of a `List` or an `Array`). No
   proposition may occur in the atom's terms or type, outside the proofs in them (`propFree`). A
   proposition is `Prop` itself, an implication or universal quantifier of type `Prop`, or a
   constant whose type ends in `Prop`, applied or not.
3. `decide q = true` with `q` in the grammar.
4. `a ∧ b` and `a ∨ b` with `a` and `b` in the grammar.
5. `∃ x : T, b` and `∀ x : T, b` with `T` a type that is not a proposition, has no proposition in
   it, and has an element (`noElementReason?`), and `b` in the grammar.
6. `¬ a` with `a` negatable: `True`, `False`, an atom as in 2, or `a₁ ∨ a₂` with both negatable.
7. An inductive proposition whose parameters and indices have no proposition in them, and whose
   constructors each have only fields that are data with no proposition in their types, or
   propositions in the grammar. A field of the inductive proposition being read counts as in the
   grammar. Examples are `a ∈ l` for a list and `a ≤ b` for natural numbers, read through their
   constructors.

Everything else is outside the grammar, and makes the part not free of hypotheses: an implication,
a universal quantifier over a proposition or over a type not shown to have an element, `↔` (whose
fields are implications), `¬` of a conjunction, an existential quantifier, an implication or
another inductive proposition, a proposition inside a type or a term (`Nonempty (PLift (False →
…))`, `(False → …) = True`), an inductive proposition with a parameter or index that has a
proposition in it (`Acc r x`) or with a field outside the grammar, and anything that cannot be
reduced. After 4096 propositions (`maxScanSteps`), the statement is `conditional`.

The check errs toward the weaker class. A part outside the grammar can be free of hypotheses in
fact, such as `¬ ¬ (fig = t)`, `∀ x ∈ l, P x` or `fig.title = if c then a else b`; such a statement
is `conditional` unless another part qualifies. The texts of both classes say so.

These statements are `conditional` (`PILeanTest/TrustStructure.lean` has these and more):

* `True ∧ ∀ n : Nat, n < 0 → fig = lie` and `(False → fig = lie) ∧ True`
* `HideHyp (fig = lie)`, for a structure with a field `False → P`
* `¬ (False ∧ fig = lie)`, `¬ (True → False ∧ fig = lie)`, `¬ ∃ _ : Empty, fig = lie`
* `Nonempty (PLift (False → fig = lie)) ∨ False`, `∃ _ : PLift (False → fig = lie), True`
* `W fig 0` for an indexed `W` whose constructor has a field `False → d = lie`, and
  `Acc (fun _ _ => False) fig`
* `fig = lie ↔ fig = lie`, `∀ x ∈ [fig], x.title = "q"`, `¬ ¬ (False → fig = lie)`.

These stay `partial`:

* `fig.items.length = 3`, `fig.title = "q"`, `fig.marks.length ≤ 3`, `fig.title ∈ ["q", "r"]`
* `fig ≠ lie`, `¬ (fig = lie ∨ fig.title = "r")`, `fig = lie ↔ False`
* `fig.title = "q" ∧ (False → fig = lie)`: its first part names the figure in the grammar
* a statement that is trivially true without a hypothesis, such as `fig = fig`. The partial text
  says that the statement can be trivially true.

## Standing

A figure is *linked*, *linked with floating parts* (`linked-floating`), *partial*, *conditional* or
an *illustration* (`PILean.Trust.Standing`).
The standing is found again where the build's table of figures (`figures%`) is elaborated
(`figureStandingDecls`). There, each theorem linked to the figure by either command is classified
again (`linkClass`), with the roots that its link names. A theorem that no class applies to there
is left out.

* It is `linked` when at least one theorem has the class `linked` and the figure is not a picture
  with floating parts. It is `linked-floating` when at least one theorem has the class `linked` and
  the figure is a picture (`PILean.Picture`) for which the kernel does not compute that it has no
  floating part (`(Picture.inexact fig).isEmpty = true`, `pictureFloating`; "Pictures" below).
  Either is recorded with the names of those theorems; a private theorem is recorded under the name its declaration gives it
  (`theoremName`), without the prefix that Lean gives a private name.
* Otherwise it is `partial` when at least one theorem has the class `partial`, recorded with the
  names of those theorems.
* Otherwise it is `conditional` when at least one theorem has the class `conditional`, recorded
  with the names of those theorems.
* Otherwise it is an illustration. When theorems are linked to it but none has a class there, it
  is marked `refused`.

The order is `linked`, `linked-floating`, `partial`, `conditional`; it is not an order of strength ("The link
commands"). A figure with theorems of several classes has the
first, and records and shows the theorems of that class only. The theorems are those of
`figure_links`, in the order of its links, then those of `figure_links_weak`. The trusted roots are
those of the links of the recorded theorems.

A record names a theorem by a text, and that text must be the name of one declaration. A private
theorem and a public theorem can have the same recorded name, and so can two private theorems of
two modules. When two different theorems that are linked to one figure have one recorded name,
whatever their classes, the figure gets no standing: the table of figures fails, with it the build,
and the audit does not classify the figure (`sameRecordedName?`). The check also gives the
declarations of the standing's theorems by their full names (`figureStandingDecls`), for the audit
and for a figure's page.

`@[figure illustration]` marks a figure as an illustration openly, and both link commands refuse
a figure so marked.

* `figures%` sets the standing, the trusted roots with their packages and the checker's identity on
  every output of a figure (`Output.standing`, `Output.trusted`, `Output.checker`;
  `FigureEntry.standing`, `FigureEntry.trusted` and `FigureEntry.checker` read them). A build
  writes them into every file's source record (`checker`, `standing`, `theorems`, `trusted`,
  `refused`) and into the manifest. `pilean-info` prints them and adds "(recorded by the build,
  not checked here)" to each. They are not part of the fingerprint, which identifies the drawing and
  the declaration; they are part of the file, so the file's SHA-256 in the manifest covers them.
* `withStandingUnchecked` and the fields of `Output` are public: the terms that `figures%` and
  `site_figures%` make use them. Code can make a table of figures by hand and record any standing in
  it, and nothing in a record tells it from a table that `figures%` made. The program that writes
  the files has no Lean environment, so it cannot classify the links again; it writes the standing
  that the table holds. `pilean-audit` classifies them again from the build's `.olean` files ("The
  audit" below).
* The readers also take the records and manifests of the earlier writers: records of the format
  `pilean-record-2` or without the key `record`, manifests of the formats `pilean-manifest-5`
  (before the standing `partial`), `pilean-manifest-4` (before the checks of `figure_links` of
  `pilean-manifest-5`) and `pilean-manifest-3` (before motions), those of the format
  `pilean-manifest-2`, whose `theorems` is one string of names separated by single spaces, and
  those of the format `pilean-manifest-1` and records that wrote the standing `proved` and the key
  `proves`. In all of them `linked`, `conditional` and `proved` read as `unchecked`, and `proves`
  as `theorems` (`readStanding`). Their writers knew no standing `partial`, and they checked other
  things than the present rules check. Thus such a record does not say which of the present
  standings its theorems have, and `unchecked` claims no check. It is shown as "Theorem linked by
  the author, unchecked under the present rules" (`uncheckedLabel`). A reader marks what it read
  from them as of an older format (`Source.olderFormat`, `ManifestEntry.olderFormat`), and
  `pilean-info` and `pilean-verify` say so where they print it. An older format cannot carry
  `partial`, `trusted`, `refused` or `checker`, and the present format cannot carry `unchecked`.
* `pilean-build --require-standing` (with or without `--check`) fails, before rendering anything,
  if a figure is an illustration without the marking, naming each such figure.
* `pilean-verify` compares the recorded standing, theorems, trusted roots, mark `refused` and
  checker of each file with the manifest, and whether both are of an older format. The manifest
  itself is refused when the files of one declaration (its SVG, PNG and PDF) do not all record the
  same standing, theorems, trusted roots, mark and checker. It ends each `ok` line with the
  standing the file records, after the lead (` [Claimed by the build: linked to T]`, ` [Claimed by
  the build: linked with floating parts, the renderer places some parts in floating point: T]`,
  ` [Claimed by
  the build: partial, a partial statement linked by the author: T]`, ` [Claimed by the build:
  conditional, a theorem under hypotheses linked by the author: T]`, ` [Claimed by the build:
  illustration]`, ` [Claimed by the build: illustration, PILean refused every theorem that the
  author linked to it]`), then ` (the author chose to trust: L)` when the file names trusted roots,
  and ` (PILean
  checker of the build: C)` when it names a checker. It checks no theorem: what it prints is what
  the file and the manifest say.
* What `linked` establishes is the class `linked`. The theorem is free of `sorry` and of
  non-standard axioms, and its statement names the figure. No hypothesis is in front of its
  statement, and its variables range over types with a checked element only. It states `fig = t`.
  The value `t` is not built from the figure, and it is written out down to the definitions of
  trusted libraries. The build claims that a trusted library draws the picture from the value that
  the kernel checked; the audit does not draw it again yet. So `fig = t` holds without condition.
  The class says nothing about the rest of the statement; that is for its reader (`docs/PROOFS.md`).
* What `partial` establishes is a theorem free of `sorry` and of non-standard axioms whose
  statement names the figure. No hypothesis is in front of its statement, also behind a definition
  at its head, and its variables range over types with a checked element only. A part names the
  figure and is in the grammar of parts free of hypotheses. What it states about the figure is not
  checked: it can be a property, a statement about one field, or nothing of substance.
* What `conditional` establishes is a theorem free of `sorry` and of non-standard axioms whose
  statement names the figure. A condition is in front of its statement, or each part that names
  the figure is outside the grammar. The hypotheses can be false, and the type can be empty; then
  the theorem says nothing about the figure. A part outside the grammar can also be free of
  hypotheses in fact: the class errs toward the weaker label.
* A figure whose theorem is in a module the build's driver does not import is an illustration to
  that build.
* The Verso adapters build their own table of figures (`site_figures%`), which sets the standing as
  `figures%` does. A figure with a theorem of a class must be drawn by a `SiteOutputs` instance of
  the trusted modules, and by the `ToOutputs` instance of its links; otherwise `site_figures%`
  fails. Each figure of a site has a page that states its standing, after the lead "Claimed by the
  build:". A linked figure's page says "Claimed by the build: Linked theorem, an unconditional
  equation of the figure: T". A partial figure's page says "Claimed by the build: Partial statement
  about the figure, linked by the author: T". A conditional figure's page says "Claimed by the
  build: Theorem under hypotheses, linked by the author: T". The pages of the two weaker standings
  have a dashed rule and their words in italics, and their source lines have the same words in
  italics; their labels tell them apart. Directly under the label, with the same weight, a figure
  whose links name trusted roots has the sentence on them. Each page gives T's statement and axioms
  and the sentences below on what PILean checked, each followed by a link to the page's section
  "Establish a label yourself" (`establishTitle`, `establishSteps`); a linked figure's page also
  says what a linked theorem covers. The page's provenance shows the checker that the build names:
  "PILean checker of the build: C." (`checkerText`). An illustration's page says "Claimed by the
  build: Illustration: it has no theorem", or "Claimed by the build: Illustration: PILean refused
  every theorem that the author linked to it" when the check accepted none of its linked theorems.
  With
  several theorems, their number follows the label in parentheses. A caption that names a theorem
  without a build of its figure has the words "Theorem linked by the author, unchecked under the
  present rules". The site's build fails when a caption names a theorem (`links :=`, or `proves :=`,
  the same option) that the standing does not record, and when a page's standing differs from the
  files the build wrote.
* Each label and each of the sentences below is defined once, in `PILean/Trust/Figure.lean`
  (`linkedLabel`, `linkedFloatingLabel`, `partialLabel`, `conditionalLabel`, `uncheckedLabel`,
  `illustrationLabel`, `refusedIllustrationLabel`, `claimLead`, `auditedLead`, `auditedText`,
  `linkedCheckedText`, `linkedFloatingCheckedText`, `floatingPartsText`, `partialCheckedText`,
  `conditionalCheckedText`, `claimLimitText`, `trustedRootText`, `trustedLibrariesText`,
  `checkerText`, `establishTitle`, `establishSteps`). The adapters and the tests take them from
  there, and the site checks from `lake exe pilean-info --standing-words`.
* A page or a window wraps a label at any of its spaces. The labels that claim no check
  (`partialLabel`, `conditionalLabel`, `uncheckedLabel`, `illustrationLabel`,
  `refusedIllustrationLabel`) are worded so that no line of a wrapped label begins with words that
  read as a claim of a check, such as "checked", "linked theorem" or "accepted": none of them has a
  negation that a wrap can leave on the line above (`labelTailClaims`; a test holds every label to
  it). A program that shows a label must show all of it.
* On a figure's page, each theorem's name in these texts, each library that the author chose to
  trust, and each axiom are set apart in a `code` element (`nameCode`), whose text the HTML writer
  escapes. A name that holds markup, or the words of these texts ("PILean checked that",
  "Establish a label yourself"), reads as a name in code, not as a sentence of PILean;
  `tools/site/page_check.py` checks that each theorem's name is set apart so.

In the following quotations, R is the LeAnTeX revision in the Lake manifest.
A linked figure's page says of each of its theorems T:

PILean checked that T has a proof from the standard axioms and no hypothesis in front of its
statement. Each variable in front of its statement ranges over a type with an element. T states this
figure as an equation, figure = value. The value is not built from the figure, directly or through
other definitions. T also states the value of each definition that the value uses, directly or not,
except the definitions of trusted libraries. The trusted libraries are Lean's own libraries,
PILean's libraries and LeAnTeX at revision R, which sets the text. Definitions that Lean makes from
a declaration need no statement. The build claims that PILean's renderer drew the picture from that
value. PILean did not check the rest of T. The build that made this file claims this label. Someone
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
PILean did not check the rest of T. The build that made this file claims this label. Someone who
controls that build can make a false label. To establish it, get PILean yourself and run its audit
on this project. The audit checks the theorem and its proof. For a PILean.Picture with a linked
or linked-floating label, the audit checks the floating parts and hiding rules with the kernel.
It rebuilds the picture from the kernel term and checks ink placement and visibility in both
themes at native and quadruple resolution. These samples are not a proof of readability. The
audit does not check other renderings, this page or the statement that this page shows.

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

For step 3, the audit draws a picture that it rebuilds from the kernel's term for the value.
It does not call the project's compiled renderer.

What a linked theorem says is in its statement. The theorems of this library state the figure's
data and, where written, its color roles, texts and title; none says how text is rendered, which
color values a style gives, or how the exact numbers become pixels.

### The checker's identity

`checkerId` (`PILean/Trust/Attr.lean`) is the lowercase hexadecimal SHA-256 of the header `PILean
checker 1` and a line feed, then for each module of `checkerSources`, in order, its path and a line
feed, the length of its text in bytes and a line feed, and the text. The modules are
`PILean/Trust/Attr.lean` (the check), `PILean/Trust/Figure.lean` (the standings and their words),
`PILean/Trust/Fingerprint.lean` (the record of an output) and the Verso adapters' `site_figures%`
(`verso/manual/PILeanVersoManual/Table.lean`). The texts are read when PILean's library is compiled
(`include_str`). `figures%` and `site_figures%` set it on every output, and each record and manifest
entry of a figure holds it (`checker`). `pilean-info` and `pilean-verify` print it, and a figure's
page shows it as "PILean checker of the build: C." The tests check that each text is the file's
current content.

It is information about the build: it names the checker that the build says it used. Someone who
controls the build can write any value, and a copy of PILean with changed code outside these four
modules has the same identity. `pilean-audit` does not compare it with anything. It classifies every
figure again with its own checker, and it adds a note when the build names another one. A reader
who wants to know which code established a label compares the audit's identity ("The audit's
identity" below), which the reader's own audit prints.

### Pictures

A picture (`PILean.Picture`, `docs/design/picture-core.md`) is a figure like any other: its
outputs are its SVG, PNG and PDF ("Renderable figures"). Two rules of the class `linked` read its
value, and the kernel decides both, so neither depends on compiled code:

* **Floating parts.** `Picture.inexact` lists every part that the renderer places in floating
  point (an intersection of curves, a point by a length, a square root that the field does not
  hold, a raster, a scope declared an illustration, floating numbers). Where the table of figures
  is made, and in the audit, the check asks the kernel to accept `Eq.refl true` as a proof that
  `(Picture.inexact fig).isEmpty = true` (`kernelComputesTrue`). The term is built from PILean's
  own constants, the figure and the instance of `Scalar` that draws the picture, taken from the
  instance of `ToOutputs` that the check of the renderer accepted (`pictureScalar?`): no instance
  is looked for in the author's environment, so an instance of `Decidable` that the author
  declares (with an axiom, say) takes no part. When the kernel does not accept it (the list is not
  empty, or the kernel does not finish within the heartbeats), a figure with a theorem of the class
  `linked` has the standing `linked-floating`, never `linked`. Its theorem states how those parts
  are constructed; no theorem states their coordinates or where they are drawn. Its page names
  them, with their reasons (`Output.floating`, `floatingPartsText`).
* **What a picture can hide.** A theorem of a picture whose `(Picture.hidden fig).isEmpty` the
  kernel does not compute to be `true`, in the same way, does not have the class `linked`
  (`pictureHidingProblem?`, item 7 of "The unconditional equation"): `figure_links` refuses it,
  and `figure_links_weak` gives it `partial`.
* **What the value does not show.** The kernel cannot see the boxes that the typesetter gives the
  texts. When the build draws a figure of the standing `linked` or `linked-floating`, the ink of
  each text must lie in the box of its text (a node), within its distance and its size of its
  place (a label or a pin), and in the view (`Drawing.inkProblems`); a figure of the standing
  `linked` must have no part that the renderer places in floating point, and one of the standing
  `linked-floating` must name one (`standingRenderProblems`). Otherwise the output gives an error
  and the build writes nothing (`withStandingUnchecked`).

The page of a `linked-floating` figure says:

Claimed by the build: Linked theorem with floating parts: an unconditional equation of the figure,
and the renderer places some parts in floating point

and of each theorem T the text of `linked` with one sentence more, before the sentences that end
every checked text: "The renderer places some parts of the picture in floating point: T states how
these parts are constructed; no theorem states their coordinates or where they are drawn." Then the
parts: "The renderer places these parts in floating point: P₁ (length); P₂ (meet)." A page of the
standing `linked` names no such part.

### What a picture can hide

A picture with exact marks can still be drawn so that an exact mark is not seen, or so that a thing
is seen that no mark has. `Picture.hidden` (`PILean/Picture/Hiding.lean`) lists every use of a
feature that the rules below find, with its place (a mark's id, a group's id, a named style, a
shape, `picture`) and its route. The rules judge what is drawn: the color of an ink as each of
PILean's two themes gives it, with the page and every opacity on the way to it; the size that the
transformations of the scopes give a mark; the place of every location in the view; the commands of
every text. They are conservative: a feature is refused where it can hide or add something, also
when in the picture at hand it does not. A picture that needs more is an illustration, or its
theorem is linked with `figure_links_weak`.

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
| `rounded` | rounded corners of a radius above 10 pt, as a style or a node shape |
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

The styles checked are the style of every mark (the changes of its scopes and its own, as
resolution merged them), every named style of the picture, the style of its frame and the styles of
the parts of a text. The options of the drawing are fixed: `ToOutputs` draws with the light theme
and LeAnTeX, and a test checks that the named styles of the light and the dark theme use no route
and that every role of the two themes has the contrast of a line, and its tint that of a fill.
An instance of `Scalar` or `Approx` for another field is refused by the check of the instance that
draws the figure (`rendererProblem?`).

### The render check

The rules above judge the value. What they do not find, the drawing can still hide: a mark under
another, a mark too small or outside the page. So a picture of the standing `linked` or
`linked-floating` is drawn and checked (`PILean.Picture.visibility`, `PILean/Picture/Visibility.lean`):

* PILean draws light and dark versions with LeAnTeX. It checks the native canvas and a raster
  with four samples per canvas pixel along each axis. A node outline or a pin line and its text
  supply separate marks. A nonempty label that produces no ink fails. The empty string
  leaves an anchor or a bare pin line without a label. Ink bounds more than half a point beyond a
  view fail before the page clip can reduce the comparison area.
* For each mark the renderer compares the full drawing with one that omits the mark. It also
  compares the mark alone with the empty page. A difference counts from 12 units of luma
  (`(299 r + 587 g + 114 b) / 1000` of the 8-bit channels). Both comparisons need four changed
  pixels. Removing the mark must change at least half as many pixels as drawing it alone.
* On pixels that change in both comparisons, sum the lesser absolute difference at each pixel.
  The sum must reach 255 and 30 percent of the isolated mark's summed differences. This keeps
  a bright fringe from compensating for a hidden interior. On at least one fifth of the
  isolated pixels, removing the mark must also change the pixel by more than the other marks
  together, with two luma units of separation for rounding. This rejects identical hairlines
  that contribute only antialiasing. The renderer refuses a surface above
  16,777,216 pixels or a total of more than 67,108,864 pixels in the comparison boxes.
  A drawing without ink or with more than 4,096 mark slots also fails.
* Each frame and size has its own limits. A comparison tree can have at most 60 nested
  groups or tags, 16,384 nodes and a combined 1,048,576 path commands and bytes of text,
  titles and IDs. A publication frame uses one group for the display scale. A tree with
  59 nested groups fits with that wrapper. For repeated rendering, multiply the sum of
  those counts by two plus twice the number of mark slots. A result over 67,108,864
  fails. This limits traversal
  after layout. It does not bound layout, font shaping, rasterization time or the work
  of a complete animation. Keep an external resource limit and reject incomplete runs.
* Each comparison uses the box of the mark's ink (`Impl.markBox`) with a two-pixel margin
  and includes the marks whose boxes can reach it. The whole-page reference in
  `PILeanTest.VisibilityChecks` compares the two pixel counts within rounding tolerance.
  Points without ink and nodes with neither text nor outline have no pixels to compare.
* The audit repeats the check with its own renderer, for a figure that it classifies as `linked` or
  `linked-floating` (`pictureUnseen`). It runs none of the project's code: the kernel reduces the
  figure's value (`Lean.Kernel.whnf`), one constructor at a time, and PILean's decoder builds the
  picture from the constructors of PILean's types of pictures and of Lean's types of data, with
  their literals (`PILean.Trust.Decode.rebuild`). Any other constant at the head of a term, a term
  that the kernel does not reduce to a constructor, and a value that needs more than four million
  reductions (`Decode.maxSteps`) make the line `not established: … the audit could not rebuild the
  picture from the kernel's term of its value`; the audit's time bound (`--wall`) ends a reduction
  that takes too long, and the run then establishes nothing. The audit draws pictures over `Rat`,
  over `ℚ(√d)` and over the fields of the regular polygons (`PILean.Exact.RealCyc m`, for `m` up to
  1024) with PILean's instances; a picture over another field (`Float`) cannot have one of these
  standings: the build refuses it (below) and the audit does not establish it. Of a field
  `RealCyc m` the audit reads the number `m` and nothing else: it computes the polynomial of the
  field with its own code. It refuses a number of such a picture whose list of coefficients is not
  in normal form (longer than the degree of the field, or with a last coefficient that is zero),
  because the tests for zero and for a positive number are right only for lists in normal form
  (`isZero_iff`, `pos_iff` in `with-mathlib/PILeanMathlib/RealCyc.lean`). A mark that is not seen is
  a line `not established`.
* The build draws by the figure's compiled code, after it checked that this code gives the picture
  that the kernel's term gives (`compiledPictureProblem?`, "The `@[figure]` attribute"), so the
  build and the audit draw the same picture. `pilean-test --visibility-cost` prints the time of
  rebuilding the gallery's pictures from the kernel's terms.

This check is compiled code, not a proof: it is what PILean's renderer draws at that resolution. It
applies to pictures (`PILean.Picture`); the other kinds of figure state their items in their own
statements and are not drawn by it. Its cost on PILean's sample pictures and on a picture of 449
elements is in `pilean-test --visibility-cost`.

What stays open: a location left to the renderer is not judged by `covers` (a filled mark drawn
after a mark with such a location is refused); with a view, such a location is refused by `view`; a
label's place on its element is a convention of drawing; the glyphs of the text engine are judged
only by where their ink lands (above).

The samples do not establish readability at arbitrary sizes, accurate labels or which part
of a partially occluded mark matters to a theorem. `Drawing.displayProblems` tests a specified
width in pixels. Compare the actual files, each rendition, page theme, display size and frame
with the mathematical statement before publication. A successful audit of a theorem about a
different figure type provides no raster evidence for that type.

### Publication samples

Use the separate test library in the consuming package. Import `PILeanTest.Publication` in
a test executable. Do not import it in a figure's theorem module. It runs the project's
compiled code and has no place in the evaluator of the independent audit.

For each theorem-linked entry in the final manifest, match the declaration, theorem, source
revision and every rendition against the built page. Include narrow versions, downloads and
reduced-motion posters. Measure the visible width in CSS pixels at each tested viewport in
both themes. Run `PILeanTest.Publication.check` with the fully qualified figure name, one
`Sequence` per theme, the paired widths and a callback that saves every `Report`. For example,
with the two actual plane figures `light` and `dark` and the measured pairs `widths`:

```lean
open PILeanTest.Publication in
def inspectPlane (name : String) (light dark : PILean.Plane.Figure)
    (widths : Array (Float × Float)) : IO Unit :=
  check name { samples := #[plane light] } { samples := #[plane dark] } widths
    fun theme report => IO.println s!"{theme} {repr report}"
```

Use `picture` with the corresponding `Picture.Theme` on a picture,
`plane` on `Diagram.toPlane`, `plot` on a plot and `graph` on a graph with its output
options. Use `explorer`, `animation`, `motion` or `panels` for a sequence. Pass the frame rate
as `some fps` when a motion exports raster frames. Check each rendition separately. A generic
animation includes all raster frames and the poster. Motion checks add every key, the clock
boundaries and quarter, half and three-quarter samples of each segment. The output lists the
open intervals between clock samples in seconds, including any tail beyond the rounded or
capped raster schedule. Frame roles and gaps must match across themes. Animation settings
include the frame rate, duration, poster, repeat count and SVG key limit. For motion, the
segment roles, start times, durations and easing must match too. Explorer parameters and
poster positions must agree. Sample names must match across all sizes and themes.
The runner stores one name per sample. Save reports as they arrive. For each width
pair expect two reports per sample. Include the poster in the count. The animation
renderer caps raster frames at 10,000. Verify the resulting coverage against the
published clock. A transparent seam, an intentional fade or
a disappearing actor can have too little visible ink. The report retains these findings.
A sample cannot justify a continuous claim. Check the interpolation in the actual file and
browser, including the interval endpoints, before making any claim about the interval.

A marker's halo is part of its mark. For motion the position in the painting order and both
path outlines must match the point in the motion plan. Other paths stay separate.
The plane check accepts the frame ends of infinite lines and plain rays. Finite segments
must fit. Plot series are compared inside their axis clip. Each series or bar group needs
data shapes of its own. Supply exactly one value per category in each bar group. A
single point can supply a visible marker. An unmarked singleton line has no data
shape, even if it has a legend entry.

Each bar series in a panel must use the same distinct, nonempty category names in the
same order. A shared axis must agree with the visible axis on its domain, scale and
declared labels. Check the plotted categories, titles, legend entries and annotation
texts in painting order. Each annotation must produce its own required shapes and
label. For example, a label at a negative coordinate on a logarithmic axis fails even
if the same words appear in a legend.

The plot check compares the count of paths in each data clip with the series output.
It checks projection of finite vertices, counts of markers, error bars and histogram
observations, and the components of areas and bands. Nonfinite coordinates can split
a curve into runs. A finite vertex in an isolated run needs a marker. A path that
crosses the plot boundary can still be intentional. Check its mathematical extent
separately. Function plots use the renderer's adaptive samples. An emitted path cannot
establish complete coverage of a continuous function or the correctness of its values.

Read the contextual measurements in each report. The `grid` array records the gridlines
that match the panel layout and painting order. Each needs measurable ink in isolation.
Bars and axes can cover them. The `obscuredGrid` array lists those that fall below the
contribution limits. Review them against the intended use of the grid. A claim that
relies on seeing a gridline needs separate evidence. Axes, labels, annotations and data
remain subject to the contribution limits. The `anchors` array records empty plain or
point nodes that supply a position. A nonempty label still needs its own ink.

A generic text below 9 display pixels or below a 4.5 contrast ratio against the page
requires review. Use its ink alpha and all enclosing group opacities in the frame's color
space. These are screening limits. Two strokes separated by a fraction of a pixel can
both contribute measurable ink and still look like one stroke. Check actual
label content, surrounding colors, alternate text, typography and geometry independently.
The raster samples do not model browser font substitution, CSS, scrolling or overlaid content.

Block publication on missing evidence, unsupported representations, failed measurements or
unexplained differences. Keep the counts of the expected and observed declarations, files,
widths, themes, frames and clock intervals. No sample of a trusted value establishes that the
site displayed it. Compare rendered SVG, PDF and raster files and inspect the live pages too.

### A page of a release that ran the audit

A page whose release ran PILean's audit on the build's compiled files, and whose label the audit
gave, may show the lead `auditedLead` in place of `claimLead`, with `auditedText` directly under the
label, with the same weight:

Checked by the publisher's audit, if the build's compiled files are well formed:

The release ran PILean's audit (identity I, PILean R, which the publisher chose) on the compiled
files of this build, and the audit gave this label; Lean's kernel checked the theorem and its proof
again. This holds only if every compiled file that the audit read is as Lean writes it: the build
runs the author's code, which can write a malformed compiled file that takes control of the audit
and makes it print a false label. For a PILean.Picture with a linked or linked-floating label,
the audit checks the floating parts and hiding rules with the kernel. It rebuilds the picture
from the kernel term and checks ink placement and visibility in both themes at native and
quadruple resolution. These samples are not a proof of readability. The audit does not check
other renderings, this page or the statement that this page shows. To establish the
label independently, run your own audit.

PILean's adapters write `claimLead`; a release that ran the audit puts these words in its place
(`pilean-info --standing-words` gives them as `auditedLead` and `audited`).

## Establish a label yourself

A label on a page or in a record is what the figure's build claims. Its author controls that build.
A reader establishes a label with this procedure. It needs a PILean and a Lean that the reader gets
independently of the project, and one command.

1. Get PILean at a revision that you choose, for example `git clone
   https://github.com/eric-vergo/PILean` and `git checkout REV`. Its `lean-toolchain` names the Lean
   that it needs; elan installs it. PILean has no tagged releases: use the newest commit of the
   branch `main` of https://github.com/eric-vergo/PILean whose audit reads the records of the
   project, and note its commit beside the result. Do not take the revision from the project: its author would then choose your
   auditor, an old one with known faults included. The first line of the audit's output says which
   layout of records the audit reads ("it reads figure records of layout N", `recordLayout`), and
   the names of PILean's environment extensions hold that number. When a module of the project
   holds records of another layout, the audit refuses the run, names the module, the extension and
   its own layout, and establishes nothing. Then use the newest PILean of the project's layout, if
   that layout is 2 or later, or ask for a build of the project with a present PILean.
   **The minimum audit.** An audit whose first line names no layout of records is older than
   layout 2. It has known faults: it can print `ok` and `established` for a figure whose theorem
   the kernel never checked (two theorems of one recorded name; two figures that are written
   alike). An audit by such a PILean establishes nothing. Do not rely on it, whatever it prints.
   The project's `.olean` files are also made for one Lean: the audit's `lean-toolchain` must name
   the Lean that built the project.
2. Build the audit in that checkout: `lake build pilean-audit`. The program is
   `.lake/build/bin/pilean-audit`. It reads Lean's libraries only from the folder of the Lean that
   built it, and PILean's library only from this checkout's build, fixed when it was built. Lake
   builds the program again when one of its source files changes (each file whose text the program
   holds is an input of its build), and the program refuses to run when the source files in its
   checkout no longer have its identity. `pilean-audit --identity` prints its identity ("The
   audit's identity").
3. Get the project at the commit that its pages name, and build it (`lake build`, or the targets
   that hold its figures). The audit needs the project's `.olean` files: those of the project's own
   library, and those of each package that it requires except PILean. Building runs the author's
   code on your machine, as you: its lakefile, meta code, macros and initializers. Build it in a
   sandbox or a container that cannot read your private files: otherwise that code can read them,
   and it can also give one of them a second name (a hard link) inside a build folder, where the
   audit would let its confined process read it (the audit refuses such a file, "Confinement"). Keep
   the project outside your private folders (`Documents`, `Desktop`, `Downloads` and the others that
   "Confinement" lists): the audit refuses to read them, so move or clone the project to another
   folder. A sandbox does not make the `.olean` files safe to read: the author's code writes them,
   so a file that you built yourself can be crafted as much as a file that the project publishes.
   The audit runs none of the project's code (it draws a picture rebuilt from the kernel's term of
   its value), and it reads the files in a confined process ("Confinement" in "The audit"). Build in
   a new clone, or delete the build folders first (`.lake/build` of the project and of each package
   in `.lake/packages`). A build folder keeps the `.olean` files of modules that an earlier build
   made, also after the project moved to another version of Lean, and the audit reads a folder
   whole: it refuses a folder with a file that another Lean wrote and names the file. The remedy is
   to delete the build folder that holds the file, build the project again, and run the audit again.
4. Run the audit from your PILean, not from the project:

   ```
   ~/PILean/.lake/build/bin/pilean-audit --project PROJECT --manifest PROJECT/figures/manifest.json > audit.txt
   ```

   and read `audit.txt`. The exit code of the audit is the program's exit code and the value
   `exit=` on its last line, which the process that you started prints: read it there. A pipe into
   a pager (`| less -S`) hides the program's exit code.

   `--project` takes the project's build folder and the build folder of each package that Lake
   cloned into `PROJECT/.lake/packages`, and leaves out the project's copy of PILean. For a package
   that the project requires from a folder below its repository (`subDir` in the project's
   `lake-manifest.json`), it takes the build folder in that folder; it reads the manifest as data.
   A regular file in `PROJECT/.lake/packages`, such as the `.DS_Store` that the Finder writes, is
   not a package and is left out. A build
   folder that a symbolic link leads outside the project is refused, unless you give that folder
   yourself with `--lib`. Give the `.olean` folder of a package that the project names by a path
   with `--lib DIR`: `--project` does not look outside the project's folder. Name the modules
   to import with `--module M` when the project is large, and when two of the folders hold a module
   of one name, as two programs that each have a root module `Main`: the audit refuses a run that
   imports such a module, and a run of other modules goes on. Do not run `lake exe pilean-audit` in
   the
   project: that builds the project's copy of PILean, which its author controls, and it establishes
   nothing.

   Start the program that you built directly, from a clean shell (a new terminal, or `env -i
   HOME="$HOME" PATH=/usr/bin:/bin`), not through Lake, elan, a script, or a command line that the
   project supplies. Such a wrapper runs the author's code before the audit starts, and it can load
   code into the audit's first process, which is not confined (for example with the variable
   `DYLD_INSERT_LIBRARIES`). The dynamic loader acts on such a variable before the audit's own code
   starts, so code that it loads can do anything that you can do; no check of the audit can prevent
   that. The audit reads the environment that it was started with, all of it (on macOS with
   `/bin/ps -E` on its own process, because the system's own programs such as `/usr/bin/env` never
   see the variables `DYLD_…`; on Linux from `/proc/self/environ`). It refuses to start when a
   variable whose name starts with `DYLD_`, a variable of Lean (`LEAN`, `LEAN_…`), of Lake (`LAKE`,
   `LAKE_…`) or of elan (`ELAN`, `ELAN_…`) is set, and names it; with `--self-check`, which
   establishes nothing, it allows them all. This finds a careless wrapper, not a hostile one: code
   that a wrapper loads runs before the check. The audit gives the confined process none of its own
   environment but `TMPDIR` and `PILEAN_AUDIT_PROBE_PORT`. Read the output with line wrapping off,
   for example `less -S audit.txt`, or with a script that reads it by the grammar ("The output"): a
   terminal wraps a long line, and the part after the wrap is not a line. To stop a run, press
   Ctrl-C or send the program `SIGTERM`: it stops its confined process, prints one refusal that
   names the signal, and ends with the exit code 2 ("Confinement").
5. Read the output ("The output" in "The audit" gives its grammar). Every line starts with a tag
   from a fixed set, and every text that comes from the project, the file system or a message of
   Lean is a quoted field, `"…"`, in which each character that could start, end, pad or hide a line
   is escaped. Read a name only inside its quotes.
   * the first lines: `pilean-audit:` with the audit's identity and the layout of the records of
     figures that it reads, `self-check:` directly after it
     when the run is a self-check (it then establishes nothing), `lean:` with the Lean that it runs,
     and `pilean:` with the folder of its PILean;
   * `not used:` for a build folder of the project that holds modules of PILean's library and no
     other, or modules of LeAnTeX and no other (the project's copy of PILean or of LeAnTeX, which
     the audit replaces with its own), and `reads:` for
     each folder and file that the confined process may read, printed by the process that you
     started before the confined one starts. A file of a folder that the audit cannot read, an
     entry that is not a regular file or a folder, a file with more than one name, and a folder
     that holds modules of PILean's library and of another library are refusals ("What the audit
     leaves out");
   * `confined:`, which says how the files are read and what a crafted file can still do, then
     `probes:` with the probes that the sandbox denied (with `--unconfined`, the line
     `unconfined:` instead);
   * `folder:` for each folder of `.olean` files that it reads;
   * `not audited:` with the modules of those folders that it did not import because you named
     others with `--module`: it did not look for figures in them;
   * `not run:` for the modules with initializers, which the audit does not run;
   * `trusted:` for each library that you take as given with `--trust`;
   * `figure:` for each figure, with the standing that the audit gives it, its theorems and its
     trusted libraries;
   * `ok:` for each figure whose standing the audit established and found as the manifest and the
     files record it, followed, for a figure with a theorem, by `established:`, each theorem's
     `statement:` as the audit prints it, its `axioms:`, the `trusted libraries:` that the author
     chose, and `not checked:`. The lines `statement:` and `axioms:` name the theorem by its full
     name, the name of the declaration that the kernel checked. For a private theorem that name
     starts with `_private.`, the module and `0`; the line `figure:` names the theorem as the
     records do, without that prefix;
   * one line for each difference: `not established:` for a declaration that the kernel refuses,
     an axiom outside `propext`, `Classical.choice` and `Quot.sound` (also one that a theorem
     reaches through a library that you take as given), or a library that the author chose to
     trust and you did not (with the folder that its modules come from and the package that they
     record); `difference:` for a standing, theorems or libraries that the manifest or a file
     records and the audit does not give; `not registered:` for a figure that the manifest names
     and the build does not register; `not listed:` for a figure of the build that the manifest
     does not list; `refused link:` for a link that the audit refuses; `not classified:` for a
     figure that the audit cannot classify, such as one with two linked theorems of one recorded
     name. The audit does not print a
     filled-in `--trust` flag: the package name is what the author's files record, and that
     package can be the author's own code. Check where its files come from before you take it as
     given;
   * `nothing established:` when the audit found no figure;
   * the last line, `summary:`, which counts the lines of each kind, says `subset=yes` when a line
     `not audited` is above it and `self-check=yes` for a self-check, and gives the exit code.
     Compare it with the lines above it.
6. For each page, find the line `ok:` of its figure. The word after the figure's name must be the
   label on the page, and the theorems that the page names must be the theorems on the audit's line
   `figure:` of that figure (and its lines `statement:`). Any other outcome, or no line `ok:` for
   the figure, means that the audit does not establish the page's label. `ok: "X" illustration`
   means that the audit found no theorem linked to `X`; it establishes only that `X` is a figure of
   the build, and a page that shows a theorem's label for `X` is false. The labels are not ordered
   by what they say: a partial theorem can say little and a conditional one much, so only the same
   word counts. To match names: the page shows a declaration as Lean writes it (Provenance ›
   Declaration), and the audit writes it as a quoted field (`Untrusted.quoted`). A name of printable
   ASCII characters, such as `Fig.circle_spec`, is the same letter for letter inside the quotes. In
   any other name, each character outside printable ASCII is written `\u{H}`, its code point in
   lowercase hexadecimal: the name `Fig.«a b»` is written `"Fig.\u{ab}a b\u{bb}"`, and `Fig.α` is
   written `"Fig.\u{3b1}"`. A page also shows the audit's quoted form of the figure's name under
   Provenance ("In the audit's output"), computed by the same function, so you can compare
   identical strings.
7. The exit code: 0 when every standing is established and nothing differs, 1 when no figure was
   found, something differs, a standing is not established, or a figure is missing from the
   manifest or from the build, 2 when the audit refuses to run (a wrong command line, a variable
   of the environment above, a folder that it does not read, a process that is not confined, files
   that it cannot read as it must, a run with the project's own copy of PILean, a bound that a
   classification, a kernel check or the whole run went past, a confined process that crashed or
   wrote to its standard error, output of the confined process that does not follow the grammar,
   passes the bounds of the output or that its summary does not count, a file of a folder that you
   give that the audit cannot read, an entry of such a folder or of the manifest's files that is
   not a regular file or a folder or that has more than one name, a folder with modules of PILean's
   library and of another library, source files of the audit that changed after its build, a
   signal that asked the audit to end, or an error of the system). A refusal establishes nothing,
   whatever lines and counts are above it.
8. What the audit does not check: the pages, the statements that the pages show, and
   anything that its render check at native and quadruple resolution
   does not see (that check is compiled code, not a proof). Compare the statement that the audit prints, raw, with the statement on the page yourself.
   A page can show a statement through the author's notation and delaborators, and a file can hold
   another picture than the figure's value gives.

A library that the author chose to trust (`figure_links fig thm trusting Mathlib`) is not checked by
the build. The audit accepts it only with `--trust Mathlib=mathlib`, and then takes its declarations
as given, without the kernel. It must then also take as given every library that this one imports
(it names each one and the package that its files record). It still reports every axiom outside the
three above that a theorem reaches through such a library: the classification and the kernel check
both collect the axioms through the declarations of the libraries taken as given too. For Mathlib at
the commit that PILean's `with-mathlib/` package names, these are `--trust Mathlib=mathlib --trust
ImportGraph=importGraph --trust Batteries=batteries --trust Qq=Qq --trust Aesop=aesop --trust
ProofWidgets=proofwidgets --trust Plausible=plausible --trust LeanSearchClient=LeanSearchClient`.
Get such a library's files yourself, for example by building Mathlib at the commit that the
project's `lake-manifest.json` names in your own checkout, and give that folder with `--lib`.

## The audit

```
pilean-audit (--project DIR | --lib DIR)... [--module M]... [--manifest FILE]
  [--trust ROOT=PACKAGE]... [--timeout SECONDS] [--heartbeats N] [--wall SECONDS]
  [--self-check] [--unconfined]
pilean-audit --identity
```

`pilean-audit` (`PILean/Trust/Audit.lean`, `PILean/Trust/AuditReplay.lean`, the program
`PILeanTest/Audit.lean`) establishes the standings of a project's figures again from its `.olean`
files. It is built for a third party, who runs it from a PILean and a Lean that they got
themselves ("Establish a label yourself"). The figure's author controls the project, its build,
its compiled files, its copy of PILean and its pages.

Run from a PILean and a Lean that the reader got themselves, the audit classifies each figure again
with its own code. It runs no code of the project: not the compiled code that the project's `.olean`
files hold, which a command of the project can replace, nor its initializers or extensions (below).
The one known route around this is a malformed `.olean` file, which Lean reads without checks; the
audit reads the files in a confined process, so such a file can at most make that process crash or
print a false result ("Confinement" below). It checks again with Lean's kernel every declaration
that a standing rests on, except those of the libraries given with `--trust`, and it reports every
axiom other than `propext`, `Classical.choice` and `Quot.sound`. For a picture it decides again,
with the kernel, its floating parts and the features that can hide a mark, from the picture's value.
For a picture of the standing `linked` or `linked-floating` it also rebuilds the picture from the
kernel's term of its value and draws it, to check that each mark is seen ("The render check").
Otherwise it does not check the drawings, the pages, or the statements that the pages show.

**Confinement.** The program that the reader starts reads no `.olean` file. It starts itself again
under the macOS sandbox, as `/usr/bin/sandbox-exec -p PROFILE pilean-audit --confined ...`, and that
second process does all the work below. The profile (`confinementProfile`) denies everything by
default. It allows only: running the audit's own program; reading that program, the folder `/`,
`/dev/urandom` and the number of processors, which Lean's runtime needs to start; reading Lean's
library folder, the audit's PILean folder and each folder of `.olean` files that the first process
resolved (below); reading the manifest and each file that it lists, one by one, not their folder
(`manifestFiles`); and reading the metadata, not the contents, of the folders that hold them. The
first process prints these grants, each path quoted, on lines `reads:` before it starts the second
process, so a second process that a crafted file controls cannot hide them. So the second process
cannot write a file, connect to a network or start a process. Before it reads a file of the
project, it tries to write a file in the folder of `TMPDIR`, to bind a socket and connect to
`127.0.0.1`, to start `/usr/bin/touch`, and to read `/etc/hosts` (or `/usr/bin/true` when a folder
above holds `/etc/hosts`) (`confinementProbes`). It goes on only when the sandbox denies each of
them with "operation not permitted" (`EPERM`): another error, such as a connection refused because
nothing listens, does not count. It prints the probes that were denied on the line `probes:`.

The first process reads the command line and the environment that it was started with, resolves
the paths, and reads names and metadata, not the contents of files: the entries of each project's
`.lake/packages`, and every entry of each folder of `.olean` files that it is about to give the
second process (`oleanFilesWith`, strictly, with the bounds of 64 levels and 1000000 entries; every
error, and every bound passed, is a refusal that quotes the path). It reads the manifest, as a JSON
file, with PILean's bounded reader (`Manifest.parse`), to find the files that it lists. It reads no
`.olean` file. Its rules for what the second process may read (`planAudit`, `broadFolder?`,
`folderUse`):

* each folder of `--lib`, resolved, must end in `lib/lean`, the `.olean` folder of a Lake build;
* each folder of `--project` must hold `lakefile.lean` or `lakefile.toml`. Its build folders
  (`.lake/build/lib/lean` and `.lake/packages/*/.lake/build/lib/lean`, `projectLibs`) are resolved,
  and each must lie inside the resolved project folder, or be given with `--lib`. Two build folders
  that resolve to the same folder are read once;
* every entry of each such folder must be a regular file or a folder, and every regular file must
  have one name: a symbolic link, a FIFO, a socket, a device and a file with more than one name (a
  hard link) are refused and named. The project's build runs the author's code as you, and that
  code can give one of your private files a second name inside a build folder on the same volume;
  the sandbox grants a folder with everything in it, so the first process refuses such a file
  before it grants the folder;
* a build folder of a project that holds modules of PILean's library and no other, or modules of
  LeAnTeX and no other, is the project's copy of PILean or of LeAnTeX: it is left out
  (`not used:`); a folder that holds such modules and modules of another library is refused, and so
  is a folder of `--lib` with a module of PILean's library or of LeAnTeX, unless it is the audit's
  own PILean or LeAnTeX folder;
* the manifest must be a regular file with one name, not a symbolic link, and the files that it
  lists must be regular files with one name inside its folder, reached without a symbolic link
  (`listedFile`); a listed path that is a symbolic link, a FIFO, a socket, a device or a file with
  more than one name is refused;
* no folder above, nor the manifest's folder, may be `/`; a folder of the system, such as `/System`,
  `/usr`, `/private` or `/Library`, or one inside `/System`, `/bin`, `/usr/bin` or `/etc`; the
  folder of temporary files (`TMPDIR`) or one that holds it; the home folder (`HOME`) or one that
  holds a home folder; a folder inside the home folder of another user (each other folder in
  `/Users`, and `/var/root`); a private folder, a folder inside it, or one that holds it (in each
  home folder `.ssh`, `.gnupg`, `.aws`, `.config`, `.kube`, `.docker`, `.password-store`, `.Trash`,
  `Library`, `Documents`, `Desktop`, `Downloads`, `Pictures`, `Movies` and `Music`, and
  `/private/var/db`); the root of a volume in `/Volumes`; one that holds the audit's Lean; and,
  without `--self-check`, one that holds the audit's program or its PILean folder. Every path is
  compared resolved, with the protected folders resolved too (`/var/root` is `/private/var/root`).

The folders are walked just before the second process starts, and the grants are to the folders
that the walk accepted. What remains is the time between the walk and the reads of the second
process: no code of the author runs during the audit, and your own other processes are outside
what the audit defends.

It starts the second process with an empty environment but `TMPDIR` and `PILEAN_AUDIT_PROBE_PORT`,
and reads its standard output whole before it prints any of it (`runConfined`, `ChildOutput`,
`childVerdict` in `PILean/Trust/Audit.lean`). A line of the second process is exactly the bytes
from the start of its output, or from after a line feed, up to the next line feed; lines are framed
before any is judged. Each complete line must follow the grammar with a tag of the work ("The
output") and come before the summary; a line longer than 4 MiB is one problem as soon as its
bytes pass that bound, without waiting for its line feed; more than 1000000 lines or 256 MiB are
one problem; bytes after the last line feed are one problem. At the first problem the first
process stops reading and kills the second process. It also kills it after `--wall` seconds
(default 3600), and when a signal asks the first process to end. The second process is the leader
of a session and a process group of its own, and the first process kills it with `SIGKILL` to that
group (`killGroup`). Then it decides: when the output had a problem, the second process wrote
anything to its standard error, ended with an exit code above 2 (a crash), printed no summary, or
printed a summary that does not count its lines or does not give its exit code, the bound `--wall`
passed, or a signal arrived,
the first process prints one refusal, which quotes at most the first 1024 bytes of the line at
fault, and no line of the second process. Otherwise it prints every line of the second process but
its summary, each byte for byte as it was read, and passes on the exit code through its own
summary. So a reader never sees a line of a second process that the first process refused.

The second process does not outlive the first one:

* While the second process runs, the first process watches for the signals `SIGHUP`, `SIGINT`
  (Ctrl-C from a terminal), `SIGQUIT` and `SIGTERM` (`watchSignals`). On one of them it kills the
  second process with its group, prints the refusal "the audit got the signal N, which asks it to
  end, before its confined process had ended", then its summary, and ends with the exit code 2.
  Before the second process starts and after it ended, such a signal ends the first process as the
  system does it.
* The first process keeps a pipe open to the standard input of the second process and writes
  nothing to it. The pipe ends when the first process ends, however it ends, a `SIGKILL` or a crash
  included. The second process reads that pipe on a thread of its own and ends at once, with the
  exit code 2 and no output, when the pipe ends (`confinedWatch`).
* The first process passes the bound `--wall` on. The second process ends by itself 5 seconds after
  that bound (`confinedGrace`), if it still runs then.

The limits of this: the second process starts the watch after its probes of the confinement, which
take at most some seconds, so until then only the bound stops it. A crafted `.olean` file that
takes control of the second process can stop its watch; that process then runs, confined, until it
ends or you stop it. The first process cannot handle `SIGKILL` and `SIGSTOP`: after a `SIGKILL` it
prints no refusal, and its output ends without a summary.

On a
system without `/usr/bin/sandbox-exec` the audit
refuses unless `--unconfined` is given. Then it reads the files in its own process and prints
"unconfined: this run reads the .olean files in this process, without a sandbox. A crafted .olean
file can take control of the process. Then it can read and write your files, connect to a network,
and print any result."

What the first process trusts from the second is its output and its exit code. A crafted `.olean`
file that takes control of the second process can make it print any line of the work, a false
`ok` and a summary that counts it included, or crash it. It cannot print a line that only the first
process prints, change your files, reach a network, start a program, or read your files outside the
folders and files on the lines `reads:`. A second process that no crafted file controls cannot print
a false line: each of its lines is an `AuditLine` in which every text of the project is a quoted
field, and its emitter keeps each line within the bound of a line, as "The output" says. In a run
that the first process refuses, it prints none of the second process's lines.

**The output.** Every line that the audit's code prints on its standard output comes through its
emitter (`AuditOut` in `PILean/Trust/Audit.lean`); the audit's code writes nothing to its standard
error (Lean's runtime can, below). Each line is a value of the type `AuditLine`
(`PILean/Trust/AuditOutput.lean`), printed by `AuditLine.render`, or a line of the second process
that the first process prints only as described above, each of which follows this grammar with a
tag of the work (`workLineTag?`):

```
line    := indent tag ":" ( " " body )?
indent  := "  " for the tags established, statement, axioms, trusted libraries, not checked,
           refused link and note, and nothing for every other tag
tag     := own | work
own     := pilean-audit | lean | pilean | self-check | not used | reads | confined | unconfined
         | nothing established
work    := probes | folder | loaded | not audited | not run | trusted | kernel
         | figure | not classified | not established | refused link | established | statement
         | axioms | trusted libraries | not checked | difference | not registered | not listed | ok
         | note | refused | summary
body    := ( text | field )*
text    := printable ASCII other than `"` and `\`, or one of the quotation marks “ and ”
field   := `"` ( printable ASCII other than `"` and `\` | escape )* `"`
escape  := `\"` | `\\` | `\n` | `\r` | `\t` | `\u{` 1 to 6 lowercase hexadecimal digits `}`
```

A line is at most 4 MiB (`maxAuditLineBytes`) without its line feed, and a run prints at most
1000000 lines and 256 MiB (`maxAuditLines`, `maxAuditBytes`). A quoted field holds at most 65536
bytes of escaped text and says how many characters it leaves out, a list shows at most 16 fields
and says how many more there are, and no line has more than 34 fields, so no line of the audit
comes near the bound; the emitter checks the bounds anyway, and a line that would pass one is
replaced by a refusal that ends the run.

Only the first process prints the lines with an `own` tag (`OwnTag`); the tags of the work are of
another type (`WorkTag`), and the function that prints a line of the second process takes only that
type (`AuditOut.relay`). The last line is the summary, in exactly this form, on one line:

```
summary: figures=F ok=O established=E not-established=N differences=D not-registered=R not-listed=L refused-links=K not-classified=C refusals=X subset=S self-check=Y exit=Z
```

Each count is the number of lines of that tag above it (`figure`, `ok`, `established`, `not
established`, `difference`, `not registered`, `not listed`, `refused link`, `not classified`,
`refused`); `subset` is `yes` when there is a line `not audited`, otherwise `no`; `self-check` is
`yes` when there is a line `self-check`, otherwise `no`; and `exit` is the exit code: 2 if there is
a line `refused`, otherwise 1 if there is no line `figure`, or a line `not established`,
`difference`, `not registered`, `not listed` or `not classified`, otherwise 0
(`AuditCounts.exitCode`). The exit code of the program is this one. The counts count the lines
above the summary; in a run with a refusal they establish nothing, whatever they are. A run with no
line `figure` and no refusal prints "nothing established: the audit classified no figure in the
modules that it imported, so this run establishes nothing" before the summary. A self-check prints "self-check:
given with --self-check; this run establishes nothing for a reader" as its second line and
"self-check: this run is a self-check: it establishes nothing for a reader" directly before the
summary. A self-check run keeps the exit codes above, so that the project's own checks can rely on
them; its second line, the line before the summary and `self-check=yes` say that it establishes
nothing.

The `main` of each process is total (`auditMain`): it prints only through the emitter, and every
error of the system, anywhere in the run (the command line, a path, a folder, the manifest,
starting the second process, reading its output), becomes a line `refused:` with the error's text
quoted, then the summary, and the exit code 2. A test checks the compiled program: no constant of
PILean's library or of the program that `pilean-audit` reaches, except the emitter, refers to a
writer of the standard output or error, to `panic`, to `dbgTrace` or to `IO.Process.exit`
(`writerChecks` in `PILeanTest/AuditChecks.lean`). The same test checks that no constant of the
audit writes a file, a folder or a handle (but the probe of the confinement, which tries a write
that the sandbox must deny) or opens a file other than for reading; that only `runPiped` and
`startPiped` start a process, each with its standard output and error to pipes and nothing on its
standard input, and that no constant names an inherited stream; and that the first process reaches
no function of Lean's libraries that panics (`get!`, `[i]!`, `Option.get!`, `String.toNat!` and
the others of `panickingConstants`). What can still print outside the emitter is Lean's runtime and
the system, with fixed words, on the standard error: a stack overflow, a lack of memory, an internal
panic of the runtime or of a function of Lean's libraries that the work calls, a failed
`initialize` of Lean's own libraries, and the dynamic loader on a variable `DYLD_…`, which acts
before the audit starts. The first process reads no `.olean` file and no text of the project but
names and the manifest, so such a message carries no text of the project. The second process's
standard error is never printed: anything on it is a refusal that quotes it.

The words of each line are fixed in `AuditOutput.lean`. Every text that the audit did not write
itself is a field of the type `Untrusted` (`PILean/Trust/Untrusted.lean`): a name, a module, a
package, a path, a statement, an axiom, a field of the manifest or of a record, and a message of
Lean, of the kernel or of the file system. The constructor and the field of `Untrusted` are private
to its file, so `AuditOutput.lean` cannot put such a text in a line except through
`Untrusted.quoted`, the one function that reads it. That function writes a quoted field: every
character outside printable ASCII is written `\u{H}`, a quote, a backslash, a line feed, a carriage
return and a tab as `\"`, `\\`, `\n`, `\r` and `\t`, and a space after a space as `\u{20}`. So no
line feed, carriage return, separator (U+2028, U+2029, U+0085), control or bidirectional character,
invisible or combining character, look-alike letter, wide character or run of spaces of the project
reaches the output, and a field longer than 65536 characters is cut and says so. A name with the
words `ok: "X" linked` in it stays inside its quotes, in a line of the second process and in a line
of the first, a refusal of an error of the system among them. A terminal wraps a long line, and the
part after the wrap is not a line: read the output with wrapping off (`less -S`), or let a script
read it by the grammar, and compare the counts of the summary.

**Where each module comes from.** The program holds three folders, fixed when it was compiled
(`buildToolchainDir`, `buildPileanDir`, `buildLeantexDir` in `PILean/Trust/AuditSources.lean`):
the library folder of the Lean that compiled it, the folder of the `.olean` files of PILean's
library that it was compiled with, and the folder of the `.olean` files of LeAnTeX, which PILean's
library imports. Before it reads anything, it checks that the toolchain folder's `Init.olean` names
the commit of the Lean that the program runs (`oleanHeaderProblem?`), and that the `.olean` file of
`PILean.Trust.AuditSources` in its PILean folder holds the sources of its own identity
(`pileanFilesIdentity`). Then it maps every module to one file (`auditModuleFiles`):

* a module whose root is the name of a file or folder of the toolchain's library folder (`Init`,
  `Std`, `Lean`, `Lake` and the others of that Lean) comes from that folder only;
* a module of the root `PILean` comes from the program's PILean folder only;
* a module of the roots `LeAnTeX` and `LeAnTeXFonts` comes from the program's LeAnTeX folder only.
  Before it reads anything, the audit checks that each `.olean` file of the build's record of
  LeAnTeX is in that folder with the record's SHA-256 (`leantexFilesProblem?`), and refuses the run
  otherwise; its line `leantex:` names the revision, the identity of the record and the folder;
* every other module comes from one of the folders that `--project` and `--lib` give. A folder that
  holds a module with a toolchain root, the root `PILean` or a root of LeAnTeX is refused, with
  one exception: a build folder of a project that holds only modules of PILean's library, or only
  modules of LeAnTeX, is the project's copy of that library, and is left out with the line
  `not used:` (`folderUse`). A module that two of the
  folders hold is refused when the run imports it: when it is one of the modules to import (those
  of `--module`, or every module of the folders without that flag), and when the import loaded it
  for another module (`twiceImported?`). A run that does not import it goes on; its line
  `not audited:` counts the module.

The import gets exactly these files (`importModules` with an artifact for each module) and an empty
search path, so no other file can stand in for a module. Each file of a project's folder must start
with the header of this Lean and give its root object inside the file, also a file of a module
that the run does not import; a file of another Lean, a
cut or damaged file, a file larger than 1 GiB and a file that cannot be read are refused: a folder
that you give is read whole, so a file in it that the audit cannot read means that it cannot audit
the project.

**What the audit leaves out.** Every reason for which a folder, a file or a module is not read, and
what follows from it:

* A build folder of a project that does not exist (`.lake/build/lib/lean` or that of a package):
  there is nothing to read, and no line. A figure that it would hold is not found: the manifest's
  entry gives `not registered:` (exit code 1), and without a manifest a run with no figure gives
  `nothing established:` (exit code 1).
* A build folder that exists but is not a folder: a refusal (exit code 2).
* An entry of a project's `.lake/packages` that is a regular file, such as `.DS_Store`: not a
  package, left out, and no line. An entry there that is a FIFO, a socket or a device: a refusal
  (exit code 2). A symbolic link there is followed, and the build folder that it leads to must be
  inside the project or given with `--lib`.
* A package that the project requires from a folder below its repository: `--project` finds its
  build folder from the `name` and the `subDir` that the project's `lake-manifest.json` records
  (`packageSubDirs`). The first process reads that file as data with PILean's bounded JSON reader,
  only when it is a regular file of at most 4 MiB and not a symbolic link, and takes only these two
  texts of each package from it. A `subDir` with a component `.` or `..` is not followed. Without
  such a manifest the folder is not found: give it with `--lib`.
* A package that the project names by a path outside its folder: not found by `--project`. Give
  its `.olean` folder with `--lib`, or the modules that need it cannot be imported (a refusal).
* A build folder of a project that holds modules of PILean's library and no other, or modules of
  LeAnTeX and no other: the project's copy of PILean or of LeAnTeX, left out by design and named on
  a line `not used:`; the audit reads PILean's library and LeAnTeX from its own build. A folder
  with such modules and modules of another library: a refusal (exit code 2).
* The audit's own PILean folder (`--lib` of PILean's own build, a self-check): read, but its
  modules of PILean's library come from the audit's build, which is the same folder. The run says
  `self-check:`, and without `--self-check` it is refused.
* An entry of a folder that you give, or of the manifest's files, that is a symbolic link, a FIFO,
  a socket or a device, or a file with more than one name: a refusal (exit code 2), before the
  second process starts.
* A file of a folder that you give that is not an `.olean` file of a module and not a part of one
  (`.olean.server`, `.olean.private`, `.ir.sig`, `.ir`): not read, by design; Lake writes other
  files next to the modules (`.ilean`, `.trace`, `.hash`, `.c`).
* An `.olean` file, or a part of one, that cannot be read, is of another Lean, is cut or damaged,
  or is larger than 1 GiB: a refusal (exit code 2). A build folder that was used with several
  versions of Lean keeps files of the earlier ones. For such a file the refusal says what to do:
  delete the build folder that holds the file (the folder `.lake/build` of its package), build the
  project again, and run the audit again. A run names one such file, the first that it finds, and
  an old tree can hold such files in the build folders of several packages. So for an old tree
  delete every build folder (`.lake/build` of the project and of each package in
  `.lake/packages`), or use a new clone, and build once.
* A module of the project that holds records of figures in another layout than the audit reads
  (`otherLayout?`): a refusal (exit code 2) that names the module, the extension and the audit's
  layout, before any figure is classified ("Establish a label yourself", step 1).
* A `lake-manifest.json` of a project that is not a regular file, such as a symbolic link: a
  refusal (exit code 2); the first process follows no link of the project to a file that it
  reads.
* A module that two of the folders hold, as the root module `Main` of two programs: read from the
  first folder, and refused when the run imports it ("Where each module comes from"). Name the
  modules of the figures with `--module`.
* A module of the folders that `--module` does not name: not imported, by your choice; the line
  `not audited:` names them and the summary says `subset=yes`.
* A module of the toolchain's folder whose root is not a toolchain root, and a file of the audit's
  PILean folder that is not of PILean's library: not read, by design (these folders are yours).
* A file that the manifest lists that does not exist, or whose path is empty or has `.` or `..`: not
  granted; the comparison says `difference: … does not exist in the manifest's folder` (exit code
  1).

**No code of the project runs.** The modules are imported without loading their extensions, so no
initializer (`initialize`, `builtin_initialize`, `[init]`) runs. Then only the extensions of
`auditExtensions` get their state from the imported entries, by the functions of Lean and of PILean
that the program holds (`finalizeAuditExtensions`): tags, maps and parametric attributes of
declarations, classes, instances, reducibility, matchers, structures and projections,
`@[implemented_by]`, `@[extern]` and `@[csimp]`, and PILean's figures and links. An extension of the
project, and every extension whose import evaluates declarations (macros, elaborators, delaborators,
parsers, attributes, compiler passes, linters, widgets, simprocs), keeps its initial state. So does
the extension in which Lean records the axioms of a module's declarations: the audit collects axioms
from the declarations themselves. Messages are printed raw (`pp.raw`), and the audit evaluates no
term of the project: the value of a picture that it draws is reduced by the kernel
(`Lean.Kernel.whnf`), constructor by constructor, and rebuilt by PILean's decoder
(`PILean.Trust.Decode`). The kernel of the Lean that PILean pins evaluates no compiled code (that
Lean has no `Lean.reduceBool`), and a test checks that no function that the program `pilean-audit`
reaches calls one of Lean's functions that run compiled code (`evaluatorConstants` in
`PILeanTest.AuditChecks`). The output names the modules whose initializers it did not run.

**Rules and kernel facts.** A standing combines two kinds of check. The kernel checks that each
proof proves its statement, and the audit collects the axioms of each theorem from the declarations
that the kernel checked. The classification applies rules of PILean that recognise forms. These
rules are PILean's code, not the kernel's: whether a binder in front of a statement is a hypothesis;
whether a leading variable ranges over a type with an element, shown by an instance of `Nonempty` or
`Inhabited` that the rule finds; whether the figure's value is built without the figure, found by
the constants that the value's definitions use; and whether a statement has the shape `figure =
value` and states every definition that the value uses down to the trusted libraries. A mistake in
these rules can give a label that the kernel facts do not support. The audit runs the rules of the
reader's own PILean, so the author cannot change them. It does not prove them correct.

**Classification.** Every registered figure is classified again (`figureStandingDecls`, with the
structural rules and the rule of the files' origin above, where the files are those of the audit's
own map). From the extensions it takes only names: the figures, their theorems and the roots that
each link names. The classification gives the standing and, with it, the declarations of the
standing's theorems by their full names. The audit takes the declarations from that result
(`auditFigure`). It does not find a declaration again from a text. A text does not name one
declaration: the recorded name of a theorem leaves out the prefix of a private name, so a private
theorem and a public one, or two private theorems of two modules, can have one text; and Lean
writes some different names with the same characters ("The record"), so two figures can have one
text. Every table of the audit has the declaration's `Name` as its key: the problems of a figure,
the figures whose theorems the kernel checked, and the statements to print. Two registered figures
that are written alike are a refusal of the run (`figuresAlike?`, exit code 2), because a line of
the audit, a manifest and a page name a figure by that text. A manifest names a figure by text;
after that refusal each such text is the text of one figure. A line `established:` is printed only
with a line `statement:` for each theorem of the figure. A figure with two linked theorems of one
recorded name,
whatever their classes, is not classified (`sameRecordedName?`, the line `not classified:`, exit
code 1). The audit also requires that the name at each place of the standing is the recorded name of
the declaration at that place. The module that a figure's record names must be the module of its
declaration. Each
classification has a bound on heartbeats (`--heartbeats`, in thousands, default 4000000) and on time
(`--timeout`, in seconds, default 600). The one reduction of the classification that unfolds every
definition at the head of a statement (`headForm`) is done by the kernel (`Kernel.whnf`), which
watches its own stack: a statement whose reduction is too deep gives the kernel's error "deep
recursion detected", the link is refused with that reason (`refused link:`), and the run goes on.
Lean's elaborator does not watch the stack in its own reduction, so a deep reduction there would
end the process: a crash of the confined process stays a refusal of the run, the last resort.
Past a bound the audit stops with exit status 2 and names
the figure.

**Kernel.** For each figure with a theorem, the audit sends to the kernel again every declaration
that its standing rests on (`auditClosure`, `Kernel.Environment.replay`): the closure of the figure,
the theorems of its standing, the instance that draws it and the instances that showed a type to
have an element, through the types and values of every constant, proofs included, whatever package
declares them. It starts from a base that holds only the modules of the toolchain, of PILean's
library and of the roots of `--trust`. An unsafe or `partial` constant in the closure is refused.
Then it collects the axioms of each theorem again from the checked declarations (`kernelAxioms`).
The time of each kernel check has the same bound. The theorems that go to the kernel are the
declarations that the classification gave, and each line `statement:` prints the statement of such
a declaration as the kernel's environment holds it after the check, under the declaration's full
name. So the declaration that got the class, the declaration that the kernel checked and the
declaration whose statement is printed are one.

**Comparison.** It prints a line `figure:` for each figure of the build. For each figure that the
manifest lists, it compares the standing, the theorems, the trusted roots (by root and package) and
the mark `refused` with the manifest's entries and with the source record of each file in the
manifest's folder. It prints `ok: "DECL" standing` for each figure that agrees and whose standing it
established, followed by what it established, each theorem's statement as the audit prints it (the
kernel's term, raw), its axioms, the libraries that the author chose to trust, and the line "not
checked: the drawing (of a picture, only that each mark is seen), the page, and the statement that
a page shows". It prints one line for each
difference, `not registered:` for an entry whose figure the build does not register, and `not
listed:` for a figure of the build that the manifest does not list; each of these gives the exit
code 1. Without `--manifest`, it prints `ok:` for each figure whose standing it established.

**The project's own copy.** A project's build names a copy of PILean, and `lake exe pilean-audit`
in the project builds the audit from that copy, which the project's author controls: a changed copy
can print any result. The procedure above never builds the project's copy. When the project's
folders lie inside the PILean package of the program or inside the workspace that holds it, the
audit prints "self-check: this run uses the project's own copy of PILean; it establishes nothing for
a reader" and exits with status 2, unless `--self-check` is given. A run that Lake starts (`lake
exe`, `lake env`) has the variables of Lake and Lean set, and the audit refuses it unless
`--self-check` is given. PILean's
own checks run it so: the example's site check (`verso/example/tests/check-site.sh`), the manual's
`lake test` and PILean's `lake test`.

**What the audit does not establish.**

* The pictures: it draws no figure again and does not compare a file's bytes with the figure's
  value. A file with a changed picture and its own record passes.
* The pages: it does not read them. A page can show another label, another checked text, or a
  statement that the author's notation or delaborators print differently from the kernel's term.
  Compare the statement that the audit prints with the page.
* The `.olean` files as files: Lean reads an `.olean` file into memory without checking its
  structure, and the audit checks only its header. A crafted file can crash the process that reads
  it, or take control of it. That process is confined ("Confinement"): it cannot write files,
  connect to a network, start processes, or read outside its folders. But a crafted file that takes
  control of it can make it print any result, a false `ok` included. A crash gives the exit
  status 2. Building the project yourself does not prevent a crafted file: the build runs the
  author's code, and that code can write any `.olean` file.
* A run with `--unconfined`: a crafted file can take control of the audit's only process, with your
  rights. A crash of that process ends the run without a line `refused` and without a summary; the
  exit code is then the one of Lean's runtime (134 after a stack overflow), not 0, 1 or 2. A
  confined run always ends with a summary of the first process.
* A root of `--trust`: its declarations are taken as given. The output names each one with its
  package and folder. The axioms that a theorem reaches through it are still reported.
* The rules of the classification, described in "Rules and kernel facts": the audit applies them
  again; it does not prove them.
* Lean, PILean and macOS themselves: the audit trusts the kernel, the compiler and the libraries of
  the Lean that you installed, the PILean that you checked out, and the macOS sandbox.

**Cost, as measured on one machine (an M2 Ultra).** PILean's gallery, 86 figures of which 72 have a
theorem, from its own build, as PILean's tests run it from the repository's root (a self-check,
since it uses PILean's own build). The algebra pictures (`PILeanTest.AlgebraPictures`: Dynkin and
Coxeter diagrams, root systems, string diagrams, lattices and spectral sequences) are 15 of the 86, 14 of
them with a theorem, and the pictures of matrices, proofs and machines
(`PILeanTest.LogicPictures`) are 12, all with a theorem:

```
lake build pilean-audit pilean-build
.lake/build/bin/pilean-audit --lib .lake/build/lib/lean --module PILeanTest.Build --self-check
```

About ten and a half minutes of processor time (629 seconds in one run without the picture of Coxeter diagrams, beside heavy other work on
the machine) and 7.0 GB of memory (the peak resident memory of the largest process). The 18
figures with a theorem of PILean's `with-mathlib/` package, whose closures reach far into Mathlib: without
`--trust`, 59 seconds and 5.8 GB, and every declaration they rest on, Mathlib's included, is checked
again (the three whose links trust Mathlib are reported as differences); with `--trust` of Mathlib
and of the eight roots that it imports, 47 seconds and 8.7 GB. So the kernel check of a
Mathlib-sized closure is practical. `--trust` is there for a library that the auditor takes as
given, not for speed.

### The audit's identity

`auditIdentity` (`PILean/Trust/AuditSources.lean`) is the lowercase hexadecimal SHA-256 of the
header `PILean audit 1` and a line feed, the line `Lean V, commit C` of the Lean that the program
runs and a line feed, then, for each file of `auditSources` in the order of their paths, its path
and a line feed, the length of its text in bytes and a line feed, and the text (`auditIdentityOf`).
The files are `PILean.lean`, every `.lean` file below `PILean/`, the program's root
`PILeanTest/Audit.lean`, `lakefile.lean`, `lean-toolchain` and the build's record of LeAnTeX
(`.lake/build/leantex/BUILD`), as they were when the program was compiled (`include_str`). Lake compiles a module again when its own file or the `.olean` files that
it imports change, not when a file that it reads with `include_str` changes; so the lakefile names
every one of these files as an input of the library `PILeanEmbedded`, which holds the module of the
identity (and that of the checker's identity), and Lake compiles it again when one of them changes.
A test changes a source file in a copy of the repository in a way that changes no `.olean` file,
builds `pilean-audit` again, and requires the identity computed again over the files; and a test
compares the list with the files in the repository. At every run, and for `--identity`, the program
computes the identity again over the source files in the checkout that holds its build and refuses
to run when they cannot be read or do not have its identity: a checkout changed after the build is
found.

The audit prints its identity first, and `pilean-audit --identity` prints it alone. To compute the
identity of a revision, run in a clean checkout of it:

```
lake exe pilean-audit --identity
```

Two people who build the same revision with the same Lean get the same identity. A reader compares
the identity that their own audit prints with the one that a clean checkout of the revision that
they chose gives, or with the identity in an audit's output that someone shows them. The repository
publishes no other value of it. Signed releases of the audit are not decided.

## The fingerprint

`PILean/Trust/Fingerprint.lean`. `fingerprint spec src` is the lowercase hexadecimal SHA-256 of
this byte string:

1. the header `PILean fingerprint 2` and a line feed;
2. nine fields in this order: module, declaration, file, line, column, library version
   (`PILean.version`), renderer (`rendererWith` of the output's text engine), source-text hash,
   specification;
3. each field as its length in bytes (a 64-bit unsigned number, big-endian) followed by its
   bytes; the text fields are UTF-8, the line and the column are decimal digits, the source-text
   hash is its 64 hexadecimal digits.

The renderer, `PILean.Trust.rendererId` (`PILean/Trust/Renderer.lean`), is the SHA-256 of the
Lean toolchain's version and of the source files of every library module that turns a figure into
bytes (the plots, plane figures, graphs and animations, the motions of plane figures and their
outputs, the SVG writer, the rasteriser, the lettering, PILean's part of the text set by LeAnTeX
(`PILean.Text.TeX`), the PNG, APNG, GIF and PDF writers, the source records: the modules `Renderer.lean` imports, listed in `rendererSources`). It is computed
from the files' text as it was when the library was compiled (`include_str`), so nobody has to
remember to change it: any change to that code changes every fingerprint, even a change to a
comment, and a change to the rasteriser that leaves the SVG specification alone still changes the
fingerprints of the PNG files. The tests check that the list is exactly the modules `Renderer.lean`
imports and that each text is the file's current content.

An output drawn with a text engine other than the built-in lettering records that engine's
identity (`Output.textEngine`, from `TextEngine.id`), and its renderer field is
`rendererWith id`: the SHA-256 of `rendererId`, a line feed and the identity (for the lettering,
whose code `rendererId` already covers, it is `rendererId` itself). The LeAnTeX engine's identity
(`TextEngine.tex`, the default) names (`PILean.Text.TeX`):

* the revision of the LeAnTeX that the build uses and the identity of the build's record of it
  (`leantexRevision`, `leantexIdentity`; "The LeAnTeX of the build" below);
* the name and SHA-256 of each font file, as the build's record gives it, computed from the file's
  bytes; a file whose recorded hash is not the hash of LeAnTeX's manifest is named `unchecked` with
  the manifest's hash. The engine's fonts are made from the embedded files (`Text.TeX.fontsOf`),
  and their bytes are checked against the manifest's hashes before a text is set.

`rendererId` covers the record of LeAnTeX too (`rendererInputs`), so a change of LeAnTeX's revision,
sources, fonts or `.olean` files changes every fingerprint. A value of `TextEngine` can be written by
hand with any identity; the identity is a claim of the engine, as the rest of a figure's value is
the author's.

### The LeAnTeX of the build

The Lake target `leantexBuild` runs `pilean-leantex-build` (`PILeanTest/LeantexBuild.lean`) after
LeAnTeX's libraries are built and before PILean's library is compiled. It writes
`.lake/build/leantex/BUILD`: the form of the record, LeAnTeX's revision (the commit of its folder's
`.git/HEAD`, else the `rev` of the workspace's manifest; it fails when both are there and differ,
or when neither is), and one line for each source file of LeAnTeX's libraries, each font file of
`fonts/newcomputermodern/` and each `.olean` file of LeAnTeX's libraries, with its SHA-256 computed
from the bytes. Lake runs it again when one of those files, the workspace's manifest or the commit
of LeAnTeX's folder changes (a new pin is a new revision even when no file of LeAnTeX's libraries
changed). `PILean.Trust.LeantexBuild`
holds the text (`include_str`); it is the library `PILeanLeantexBuild` of its own, with the record
as an input, and imports no module of PILean, so that PILean's shared library and its own do not
need each other (a package that precompiles its modules, such as Verso Blueprint, loads both). The
engine's identity, `rendererId` and the audit's identity cover the record, and the audit reads
LeAnTeX's `.olean` files only when they are the recorded ones (`leantexFilesProblem?`).

The record always describes the LeAnTeX package that Lake resolves in the current workspace.
A consumer can build PILean without a second checkout under PILean's own `.lake/packages`.
When a path consumer such as the manual compiles PILean in its own build folder, the audit can
keep PILean's local LeAnTeX folder if the two full records match byte for byte. This includes
the revision, sources, fonts and compiled modules. An absent, incomplete or different copy
does not supply the audit path.

The target `leantexAuditDir` keeps the workspace and audit paths in
`.lake/build/leantex/AUDIT_DIR`, outside the portable record. A path change makes Lake check
`AuditSources` again even if the record stays the same. Both library roots that Lean resolves
must be in the workspace library folder. If they differ, check `LEAN_PATH` for another copy of
LeAnTeX and rebuild PILean from the consumer workspace.

The file's `Source` record carries this fingerprint, so changing the specification, the source
text, the position, the library version or the renderer changes it. The repository and the commit
are not part of it (the same figure built at two commits has the same fingerprint if neither its
drawing nor its declaration changed, apart from the line). Output formats of one animation share one
fingerprint, because they share the specification; the SHA-256 of each file is in the manifest.

## `pilean-build`

A project's driver is three lines:

```lean
import MyFigures
import PILean.Trust.Build
def main (args : List String) : IO UInt32 := PILean.Trust.buildMain figures% args
```

(with `lean_exe` in the project's lakefile). PILean's own driver is `lake exe pilean-build`; it
renders the gallery figures that carry `@[figure]`.

```
pilean-build [--out DIR] [--repo URL] [--commit SHA] [--check] [--require-standing]
             [--require-checked] [--allow-unchecked]
```

* Without `--check`, every output of every entry is rendered, the source record (with the
  fingerprint, and `--repo` and `--commit` if given) is written into it, and the file is written
  to `DIR/<module with / for .>/<declaration without the module prefix><suffix>.<extension>`
  (`--out` defaults to `figures`), then `DIR/manifest.json`. The output is deterministic: the
  same entries, options and library give the same bytes. Nothing is written if any figure fails
  to render. File names have only `[A-Za-z0-9._-]` (every other character becomes `_`); an empty
  component, `.` or `..` in a path is refused, so nothing is written outside `DIR`.
* By default (with or without `--check`), a build fails, before rendering anything, if a motion
  was not built at the check level `fail` without errors left, naming each ("Motions");
  `--allow-unchecked` builds such motions, recording what their checks found. `--require-checked`
  is accepted and is the default.
* `--repo` must be an `http` or `https` link (`safeLink?`), `--commit` 4 to 64 lowercase
  hexadecimal digits.
* With `--check`, the output is rendered in memory and compared byte for byte with `DIR` (give the
  same `--repo` and `--commit` as the build). It prints `stale: PATH` (different bytes, the manifest
  included), `missing: PATH`, and `extra: PATH` (a file under `DIR` that is neither in the manifest
  nor the manifest itself), and `ok: N files match` if all is well. The folder is listed to at most
  32 levels of directories and 100,000 entries (directories count, empty ones included); a folder
  beyond either bound is not listed partly: it gets the line `cannot check: REASON` and fails.
* Exit status 0 on success, 1 if a file is stale, missing or extra, the folder cannot be listed
  completely or a figure cannot be rendered, 2 on a wrong command line.
* Bounds: at most 4096 figures and 65,536 files (the most a manifest may list), each file at
  most 64 MiB with its source record in (the most the source reader of `pilean-verify` reads),
  checked on the finished file; a file whose bytes are not of its output's format (an `apng`
  output must have an `acTL` chunk before its image data, a `png` output none, a `pdf` output
  starts with `%PDF-`) is refused, and so is an SVG that is not inert (`Svg.inertProblem?`, "Inert
  SVG") and a PDF that fails the structural check (`Pdf.check`, `PILean/Pdf/Check.lean`). So every
  file a build writes is one `pilean-verify` can check.

### The manifest

`DIR/manifest.json` is one JSON object, `{"format":"pilean-manifest-9","files":[ ... ]}`, with one
line for each output, sorted by `path`, every object with the keys in this order:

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
| `standing`, `theorems` | the standing recorded in the file, and its theorems as a JSON array of strings ("Standing"; a manifest of the format `pilean-manifest-2` has one string of names separated by single spaces, and one of the format `pilean-manifest-1` has it under `proves`, read as `theorems`; `Manifest.parse` reads all of them and refuses an array in those two formats and a string in the later ones) |
| `trusted`, `refused` | the trusted roots recorded in the file, each with its package, as a JSON array of strings, and `true` for a refused illustration; only when the file records them |
| `warnings` | the warnings that the build printed for the file's figure (`Output.problems`: the problems of its checks that do not stop it, and the warnings of its text engine, such as those of a picture's drawing, `Drawing.warnings`), at most 64, each at most 4096 bytes; only when there are some, and not in an older format |
| `kind`, `keys`, `cycle`, `captions`, `checks`, `errorsLeft`, `narrow` | only for a file of a motion, the record its source record holds: `kind` is `motion`, `keys` the number of key frames (at least one), `cycle` the length of one cycle in seconds, exactly, as a string `n` or `n/d` in lowest terms, `captions` the number of captions, `checks` the level (`fail`, `warn`, `ignore`), `errorsLeft` the number of problems the strict level treats as errors that did not stop it (`0` at `fail`), `narrow` a boolean, whether it has a narrow rendition ("Motions") |

`Manifest.parse` refuses an entry whose module, declaration or theorem does not have the shape of a
Lean name, or whose trusted library does not have the shape of one ("The record", `nameShaped`,
`trustedRootShaped`). It refuses an entry of this format with a key the table does not have, a
`kind`
other than `motion`, the keys of a motion without `kind` or `kind` without them, a cycle or a level
written otherwise, a manifest in which the files of one declaration do not all record the same
motion (or all none), one in which they do not all record the same standing, theorems, trusted
roots, mark `refused` and checker (`ManifestEntry.standingKey`), and one in which the files of a
motion do not list exactly the key stills it counts (the SVG and the PNG `-key-k` for each key, at
each width). It reads the format before the standing `linked-floating`, `pilean-manifest-8`, with
the same keys: its standings `linked`, `partial` and `conditional` read as `unchecked`, and
`linked-floating` is refused. It reads the format before the trusted roots and the standing `partial`,
`pilean-manifest-5`, and the one before it, `pilean-manifest-4`, with the same keys and without
`trusted` and `refused`; the format before motions, `pilean-manifest-3`, as before (its other keys
ignored, no motion); and the earlier ones. In every earlier format the standings `linked` and
`conditional` read as `unchecked`, and `partial` is refused ("Standing"). A reader of an earlier
format refuses this one by its `format`, so no older reader takes a motion's files, the standing
`partial` or the standing `linked-floating` for something else.

Strings are escaped as in JSON (`\"`, `\\`, `\n`, `\r`, `\t`, `\u00XX` for other control
characters).

## `pilean-verify`

```
lake exe pilean-verify DIR
```

resolves `DIR` once and reads `DIR/manifest.json` as untrusted input: a regular file (not a symbolic
link, not a FIFO or device; checked before it is opened), at most 16 MiB, read by a small bounded
JSON reader (`PILean/Trust/Json.lean`: nesting at most 8, strings at most 64 KiB, integers of at
most 15 digits only, no repeated key, nothing after the value). The manifest is rejected as a whole,
before any file is touched, if a path is empty, longer than 1024 bytes, absolute, has `..` or `.` or
an empty component, a backslash, a colon or any character outside `[A-Za-z0-9._/-]`, if a path is
listed twice, a format is unknown or a hash is not 64 lowercase hexadecimal digits. The folder is
then listed, to at most 32 levels of directories and 100,000 entries (directories count, empty ones
included); a folder beyond either bound is an error (exit status 1, a message, no line about any
file), never a partial listing. Then each listed file gets one line, and after them each file that
is not listed:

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

A path that the manifest's reader accepts is printed as it is (it has only the characters above);
any other path, such as the name of an extra file, and every other text from the folder (a theorem,
a library, a checker, a standing's word, a message) is printed as a quoted field
(`Untrusted.quoted`, "The output" in "The audit"), so no line can be forged or hidden by the
manifest or the files. Exit status 0 only if every line is `ok`; 1
otherwise, or if the manifest is missing or invalid; 2
on a wrong command line. `pilean-verify` does not render anything: it checks that the directory
is what its manifest says. `pilean-build --check` checks that it is what the build produces now.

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
  declaration, and the theorems (`docs/PROOFS.md`) are about the Lean object, not the pixels.
* The file checks are made with `lstat` before each open; a folder that another process changes
  during the check is outside what they defend against (`PILean/Trust/Files.lean`).

### Pictures put inline in a page

A Verso page can put a figure's picture inline (`inline := true`, and every frame of an
explorer) instead of an `<img>` of its file. Such a picture is still a file of the figures
folder: every inline picture is the body of an SVG output, listed in the manifest with its
fingerprint like any other (an explorer's frame `k` is the output `-frame-k`), and the page's
`svg` element names that file (`data-pilean-file`). What the page adds to the file's picture is
fixed: a `style` element of class `pilean-theme` (the dark theme's colours), a prefix on every
id and reference to an id, a link around each element that names a declaration, and the root's
page attributes (class, id, role, accessible name, the view box the script starts from); the
file's source record is not in the page. The manifest entry of a file a page can put inline
records the theme's data: its light colours paired with the dark ones (`darkColours`) and its
tint opacities likewise (`darkOpacities`), from the figure's style. The site check
(`tools/site/inline_check.py`) requires the page's `pilean-theme` element to be, character for
character, the rules the adapter derives from those recorded pairs and the
picture's id, and the picture to have no other `style` element; it takes the page's additions
away and compares the page's picture with the file element for element and attribute for
attribute, and the file's SHA-256 with the manifest; a page whose picture or theme rules differ,
that names no file, or names one the manifest does not list fails it. A motion's moving picture
is checked against its animated SVG as "Motions" says, its prefix also taken off every
`data-pilean-actor`. The site check
ties a page's picture to its file and the page's theme rules to the pairs recorded in the
manifest. The manifest's pairs are tied to the source only by `--check-figures`, which rebuilds
the figures and reports a stale manifest; `pilean-verify` alone does not catch a page and a
manifest edited together. The rest of the page (its own CSS, its other elements, an `svg` without
the class `pilean-inline-svg`) is not covered. Like the rest of this page, it establishes
agreement between the page, the files and the manifest, not where they came from.

## Use in CI

Figures are never committed by hand. Either of two set-ups:

1. **Build into the site.** CI runs the project's build driver and the site uses the folder:
   `lake exe my-figures --out site/figures --repo URL --commit "$COMMIT"`. Nothing under
   `site/figures` is in version control.
2. **Keep them committed and prove them.** The folder is in version control, written by
   the driver only, and CI runs `--check` with the same `--repo` and `--commit` (or none, if
   the committed files were built without), which fails when a committed file is not what the
   build produces (edited by hand, outdated, missing, or left over).

A workflow as plain shell steps:

```sh
lake build
lake exe my-figures --out site/figures --repo "$REPO_URL" --commit "$(git rev-parse HEAD)"
lake exe pilean-verify site/figures        # the folder agrees with its manifest
# keeping the folder in version control instead:
lake exe my-figures --out figures --check   # fails on any stale, missing or extra file
```

A change to a figure's declaration changes its source hash and so its fingerprint, and a change to
a sampled value or to the drawing changes the specification; either way `--check` reports the files
as stale until the build writes them again.
