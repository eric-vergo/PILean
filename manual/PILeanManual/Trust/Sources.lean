/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanManual

#doc (Manual) "Source Records" =>
%%%
tag := "trust-source"
%%%

An image can tell which Lean declaration made it. PILean writes this *source record* into SVG,
PNG, APNG, GIF and PDF files, and reads it back. `lake exe pilean-info FILE` prints it. The code
is {api}`PILean.Trust.Provenance`. The full specification of the encodings is `docs/TRUST.md`.

To use the Lean code of this chapter, start your file with these lines:

```leanText
import PILean
```

```lean
open PILean PILean.Trust
```

```lean -show
namespace PILeanManual.Sources
```

# The Record
%%%
tag := "trust-record"
%%%

A {name}`PILean.Trust.Source` holds these values:

* the module and the declaration
* the file, relative to the repository
* the line and the column where the declaration starts
* the version of PILean
* optionally, the URL of the repository and the commit
* optionally, a fingerprint: 64 lowercase hexadecimal digits
  ({ref "trust-fingerprint"}[The Fingerprint])
* optionally, the word that tells if a theorem is attached to the figure, and the names of these
  theorems ({ref "trust"}[Attach a Theorem to a Figure])
* if there are theorems, the libraries whose code PILean trusted without a check
* a mark on a figure for which PILean did not accept the attached theorem
* optionally, the identity of the checker that gave the word
* for a file of a motion, the record of the motion ({ref "trust-manifest"}[The Manifest]).

A file that a build writes has the fingerprint, the word and the checker. It has the repository and
the commit only if the build got them. In the file, the key `record` gives the version of this
format. The warnings of a build are not in the record. They are in the manifest.

PILean can write a record only if each value obeys two limits
({name}`PILean.Trust.Source.validate`). The value is 4096 bytes of UTF-8 or less, and it has only
characters that XML 1.0 can carry.

The module, the declaration and each theorem of a record must have the shape of a Lean name
({name}`PILean.Trust.nameShaped`). A name has parts with a dot between them. Each part is an
identifier, a number, or text between `«` and `»`. Each trusted library must have the shape
`R (package P)`, with the source of the package after `P` when the build recorded it
({name}`PILean.Trust.trustedRootShaped`). The writers and the readers of records and manifests
refuse other text. Thus a program that shows a name next to its own words does not show free text
as a name: words with spaces can only be between `«` and `»`.

In the list of theorems, PILean writes each control character as `%XX`, also the characters U+007F
to U+009F ({name}`PILean.Trust.escapedInList`). A reader also accepts the characters U+007F to
U+009F without the escape, because earlier versions of PILean wrote them without it.

* *SVG*: three elements, which are the first children of the root: a `title`, a `desc` and a
  `metadata` element. The `metadata` element holds one `pilean:source` element, whose attributes
  are the fields.
* *PNG and APNG*: one uncompressed `iTXt` chunk for each field (keyword `PILean:` and the key),
  directly after `IHDR`. The pixels and the frames do not change.
* *GIF*: one comment extension directly after the global color table. Its text is the line
  `PILean source 1`, and then `key=value` lines.
* *PDF*: the document information dictionary, with one key for each field (`/PILean:` and the
  key) as a UTF-16 text string. An incremental update adds the dictionary
  after the end of the file. The update is a new object, a cross-reference section and a trailer
  that names it. Thus
  the earlier bytes of the file stay.

The source records do not change the writers of images. An image without a record is the same,
byte for byte. Each test run compares the files of the gallery with a new render.
{name}`PILean.Trust.withSource` adds the record to a finished file, and finds the format from the
signature of the file. {name}`PILean.Trust.Source.read?` reads the record back:

```lean (name := sourceEx)
def record : Source :=
  { module := "MyFigures", decl := "MyFigures.trig",
    file := "MyFigures.lean", line := 12, column := 0,
    version := PILean.version }

def svg : String := Svg.document 10 10 #[]

#eval (withSourceSvg svg record).map fun s => (s.splitOn "\n").take 4
#eval (withSourceSvg svg record).toOption.map fun s => infoLines s.toUTF8
#eval (withSourceSvg svg
  { record with decl := "bad\u0000name" }).toOption.isSome
```

```leanResult sourceEx
```

The last line is refused, because NUL is a character that XML cannot carry. The readers refuse
what the writers refuse.

# Reading
%%%
tag := "trust-read"
%%%

{name}`PILean.Trust.Source.read?` treats each file as untrusted:

* The input must be 64 MiB or less ({name}`PILean.Trust.maxInput`), and each value 4096 bytes or
  less ({name}`PILean.Trust.maxField`).
* Each key can occur one time. Unknown keys are ignored. The keys that are necessary must be
  there.
* Nothing is executed or followed. A `repo` value is returned as text.

The SVG reader is a small bounded scanner, not a general XML parser. The PNG reader reads the
chunks before the first `IDAT`, and does not decode the image. The GIF reader reads the
extensions before the first image.

Two functions help to show what was read:

* {name}`PILean.Trust.safeLink?` returns a URL only if it is a plain `http` or `https` link of
  printable ASCII. Thus `javascript:`, `data:` and `file:` give `none`.
* {name}`PILean.Trust.escapeControl` writes control characters as escapes, to show untrusted text
  on one line.

```lean (name := linkEx)
#eval safeLink? "https://github.com/eric-vergo/PILean"
#eval safeLink? "javascript:alert(1)"
#eval escapeControl "line\nfeed\u001b[31m"
```

```leanResult linkEx
```

# `pilean-info`
%%%
tag := "trust-info"
%%%

```shellText
lake exe pilean-info FILE
```

prints one `key: value` line for each field ({name}`PILean.Trust.infoLines`), with control
characters escaped. The exit status is:

* 0 on success
* 1, with a message on standard error, if the file cannot be read, is larger than 64 MiB, or has
  no valid source record
* 2 on an incorrect command line.

# What a Record Shows
%%%
tag := "trust-record-means"
%%%

The writer of a file writes its source record. Nothing is signed, so the record alone is not
evidence. It tells where to look. A build that renders the declarations again and compares is
what connects a file to the Lean source. Even this is true only if the build was made from that
source by a toolchain that you trust ({ref "trust-check"}[What the Answers Establish]).
