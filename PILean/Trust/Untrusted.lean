/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Text that a tool did not write itself

The command-line tools print text that comes from their input: names, statements, paths, messages
of Lean and of the file system. The figure's author controls that text. `Untrusted` holds such a
text. Its constructor and its field are private to this file, so the only way to print it is
`Untrusted.quoted`: a quoted field in which every character that could start a line, move the
cursor, reorder or hide text, look like another character, or pad a line is escaped.

## Main definitions

* `Untrusted`, `Untrusted.of`, `Untrusted.ofName`
* `fieldChar`, `Untrusted.quoted`: the field and the characters it is made of
* `quotedFieldEnd?`: where a quoted field that starts at a position ends, for readers of the output
-/

namespace PILean.Trust

/-- A text that came from the input of a tool: from a project, a manifest, a file, the file system,
the environment or a message of Lean about any of these. The constructor and the field are private,
so a text of this type reaches the output only through `Untrusted.quoted`. -/
structure Untrusted where
  private mk ::
  /-- The text. -/
  private text : String

instance : Inhabited Untrusted := ⟨⟨""⟩⟩

namespace Untrusted

/-- The text `s`, as a text from the input. -/
def of (s : String) : Untrusted := ⟨s⟩

/-- The name `n`, written as Lean writes it (with `«»` where needed), as a text from the input. -/
def ofName (n : Lean.Name) : Untrusted := ⟨n.toString⟩

/-- True if the two texts are the same. -/
def same (a b : Untrusted) : Bool := a.text == b.text

/-- The most bytes of escaped text inside the quotes of a field that `quoted` writes; the rest of a
longer text is left out. -/
def maxShown : Nat := 65536

/-- The most texts that `list` shows; it says how many more there are. -/
def maxListed : Nat := 16

/-- The lowercase hexadecimal digits of `n`. -/
def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The character `c` of a text as `quoted` writes it, when the character before it is a space
(`afterSpace`) or not:

* a printable ASCII character other than `"` and `\` is written as it is;
* `"` and `\` are written `\"` and `\\`; a line feed, a carriage return and a tab `\n`, `\r`, `\t`;
* a space is written as it is, except after a space, where it is written `\u{20}`;
* every other character is written `\u{H}`, with `H` its code point in lowercase hexadecimal.

So every character of the result is printable ASCII: no control character, line or paragraph
separator, bidirectional or invisible formatting character, combining mark, wide character, look-alike
letter or run of spaces reaches the output. -/
def fieldChar (afterSpace : Bool) (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == ' ' then (if afterSpace then "\\u{20}" else " ")
  else if 0x21 ≤ c.val && c.val ≤ 0x7E then c.toString
  else "\\u{" ++ hexDigits c.val.toNat ++ "}"

/-- The text as a quoted field: `"`, each character written by `fieldChar`, `"`. The characters are
written while their escaped text stays within `maxShown` bytes; when characters are left out, the
field is followed by ` (and N more characters)`. So a field is at most `maxShown` bytes and the
note longer. This is the only function that reads the text of an `Untrusted`. -/
def quoted (u : Untrusted) : String := Id.run do
  let cs := u.text.toList
  let mut out := "\""
  let mut used := 0
  let mut shown := 0
  let mut prevSpace := false
  for c in cs do
    let e := fieldChar prevSpace c
    if used + e.utf8ByteSize > maxShown then break
    out := out ++ e
    used := used + e.utf8ByteSize
    shown := shown + 1
    prevSpace := c == ' '
  out := out ++ "\""
  if cs.length > shown then
    out := out ++ s!" (and {cs.length - shown} more characters)"
  return out

/-- The texts as quoted fields separated by `, `, at most `maxListed` of them followed by
`, and N more` when there are more, or `none` when there is none. -/
def list (us : Array Untrusted) : String :=
  if us.isEmpty then "none" else
    ", ".intercalate ((us.extract 0 maxListed).map quoted).toList ++
      (if us.size > maxListed then s!", and {us.size - maxListed} more" else "")

end Untrusted

/-- Where the quoted field that starts at the character `i` of `cs` (a `"`) ends: the index after
its closing `"`, if the field is well formed. Inside it, every character is printable ASCII, a `"`
or `\` is escaped, and an escape is `\"`, `\\`, `\n`, `\r`, `\t` or `\u{H}` with one to six
lowercase hexadecimal digits. -/
def quotedFieldEnd? (cs : Array Char) (i : Nat) : Option Nat := Id.run do
  unless cs[i]? == some '"' do return none
  let mut j := i + 1
  for _ in [0:cs.size] do
    let some c := cs[j]? | return none
    if c == '"' then return some (j + 1)
    if c == '\\' then
      match cs[j + 1]? with
      | some '"' | some '\\' | some 'n' | some 'r' | some 't' => j := j + 2
      | some 'u' =>
        unless cs[j + 2]? == some '{' do return none
        let mut k := j + 3
        let mut digits := 0
        while digits ≤ 6 && (cs[k]?.any fun d => d.isDigit || ('a' ≤ d && d ≤ 'f')) do
          k := k + 1
          digits := digits + 1
        unless 1 ≤ digits && digits ≤ 6 && cs[k]? == some '}' do return none
        j := k + 1
      | _ => return none
    else if 0x20 ≤ c.val && c.val ≤ 0x7E then j := j + 1
    else return none
  return none

end PILean.Trust
