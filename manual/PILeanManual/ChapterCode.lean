/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The code of a chapter as a reader copies it

A chapter of the guide shows, before its first section, the lines that start a file with its code:
a code block with the `import` lines, and the first Lean block, which has the `open` lines only.
`chapterFile` puts these lines and all Lean blocks that the page shows into one file, in order. It
leaves out what the page does not show (a block with `-show`), so the file compiles only if a reader
who copies the code from the page has all that it needs. `lake test` compiles the file of each
chapter.

## Main definitions

* `fences`: the code blocks of the source of a page.
* `chapterFile`: the file of a chapter, or what is wrong with its start.
-/

namespace PILeanManual.ChapterCode

/-- A code block of the source of a page. -/
structure Fence where
  /-- What follows the backticks, for example `lean (name := ex)`. -/
  info : String
  /-- The number of the first line of the block, from 1. -/
  line : Nat
  /-- The lines between the backticks. -/
  body : Array String
deriving Inhabited

/-- The words of the line that opens the block. -/
def Fence.words (f : Fence) : List String := (f.info.splitOn " ").filter (!·.isEmpty)

/-- True for a block of Lean code that the page shows. -/
def Fence.isShown (f : Fence) : Bool := f.words.head? == some "lean" && !f.words.contains "-show"

/-- True for a block of code that the page shows and does not elaborate: a block without a
language, or one that `PILeanManual.Meta` colors. -/
def Fence.isText (f : Fence) : Bool := ["", "leanText", "tomlText", "shellText"].contains f.info

/-- True if the block has lines, and each of them that is not empty starts with `word`. -/
def Fence.onlyLines (f : Fence) (word : String) : Bool :=
  let lines := f.body.filter (!·.isEmpty)
  !lines.isEmpty && lines.all (·.startsWith (word ++ " "))

/-- The code blocks of the source of a page, in order. -/
def fences (text : String) : Array Fence := Id.run do
  let mut out := #[]
  let mut cur : Option Fence := none
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    match cur with
    | none =>
      if l.startsWith "```" then
        cur := some { info := (l.drop 3).toString, line := n, body := #[] }
    | some f =>
      if l == "```" then
        out := out.push f
        cur := none
      else cur := some { f with body := f.body.push l }
  return out

/-- The line of the first heading of the source of a page, outside its code blocks. -/
def firstHeading? (text : String) : Option Nat := Id.run do
  let mut inside := false
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    if l.startsWith "```" then inside := !inside
    else if !inside && l.startsWith "# " then return some n
  return none

/-- The file with the code that the page `text` shows, from its `import` lines on; `none` if the page
shows no Lean code, and an error if the page does not start with the block of `import` lines and
the block of `open` lines. -/
def chapterFile (text : String) : Except String (Option String) := do
  let all := fences text
  let some i := all.findIdx? (·.isShown) | return none
  let first := all[i]!
  unless first.onlyLines "open" do
    throw s!"line {first.line}: the first Lean block does not have the `open` lines only"
  if (firstHeading? text).any (· < first.line) then
    throw s!"line {first.line}: the `open` lines come after the first heading"
  let some imports := if i = 0 then none else all[i - 1]?
    | throw s!"line {first.line}: no block with the `import` lines comes before the `open` lines"
  unless imports.isText && imports.onlyLines "import" do
    throw s!"line {imports.line}: the block before the `open` lines does not have the `import` \
      lines only"
  let code := (all.extract i all.size).filter (·.isShown) |>.map fun f =>
    "\n".intercalate f.body.toList
  return some <| "\n".intercalate imports.body.toList ++ "\n\n" ++
    "\n\n".intercalate code.toList ++ "\n"

end PILeanManual.ChapterCode
