/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Text.TeXFull

/-!
# `pilean-info`

`lake exe pilean-info FILE` prints the source information of an SVG, PNG, APNG, GIF or PDF file
written
with `PILean.Trust.withSource`, one `key: value` line a field. Values are shown with control
characters escaped (`escapeControl`; the messages too). The file must be a regular file (a
symbolic link to one is followed) of at most `maxInput` bytes, checked before it is opened, so a
FIFO or a device is refused rather than read. Exit status 0 on success, 1 if the file cannot be
read or has no source information (a message goes to standard error), 2 on a wrong command line.

`lake exe pilean-info --standing-words` prints the labels and texts of the standings as one JSON
object (`standingWordsJson`), for the site checks (`tools/site/page_check.py --words`).

`lake exe pilean-info --fonts` prints the notice of the fifteen font files of a program that
imports `PILean` (`PILean.Text.TeX.fontNotice`), their two license texts and the package's
`License.txt`; `--fonts-full` that
of the nineteen of a program that imports `PILean.Text.TeXFull` too (`fullFontNotice`), such as
this one, `pilean-audit` and `pilean-test`. With a folder `DIR` after either, it also writes those
font files, the license texts and `README.txt` into `DIR` (`THIRD-PARTY.md`).
-/

open PILean.Trust

/-- Prints the fields of the source of the file named by the one argument, or the words of the
standings. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--standing-words"] then
    IO.print standingWordsJson
    return 0
  if args.head? == some "--fonts" || args.head? == some "--fonts-full" then
    let full := args.head? == some "--fonts-full"
    IO.println (if full then PILean.Text.TeX.fullFontNotice else PILean.Text.TeX.fontNotice)
    for (n, t) in LeAnTeX.Fonts.licenseTexts do
      IO.println s!"===== {n}\n{t}"
    if let [_, dir] := args then
      let files := if full then LeAnTeX.Fonts.fullFiles else LeAnTeX.Fonts.figureFiles
      match ← PILean.Text.TeX.writeFonts dir files with
      | .ok () => IO.eprintln s!"pilean-info: the fonts are written into {escapeControl dir}"
      | .error e => IO.eprintln s!"pilean-info: {escapeControl e}"; return 1
    return 0
  let [file] := args | do
    IO.eprintln "usage: pilean-info FILE | pilean-info --standing-words | \
      pilean-info --fonts [DIR] | pilean-info --fonts-full [DIR]"
    return 2
  match ← readRegular file maxInput with
  | .error e =>
    IO.eprintln s!"pilean-info: {escapeControl e}"
    return 1
  | .ok bytes =>
  match infoLines bytes with
  | .ok lines =>
    for l in lines do IO.println l
    return 0
  | .error e =>
    IO.eprintln s!"pilean-info: {escapeControl file}: {escapeControl e}"
    return 1
