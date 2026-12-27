/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Names of the elements of a picture

A reference to an element of a picture is a string: `"P"`, `"q0"`, `"w.outline"`.

* A **segment** is the name that an author gives to one element. It is a string that is not
  empty, has no separator `.` in it, and does not start with `#` (`validSegment`).
* An **id** is the text of a list of segments joined with `.` (`joinId`): the names of the scopes
  around an element, the outermost first, then the name of the element. An element without a
  name has the segment `#i`, where `i` is its number in its scope.
* A **reference** is an id, or the last segments of one: it is looked up in the scope of the
  element that refers, then in the scopes around it, the innermost first.

The kernel of Lean compares strings slowly, so the picture core turns each name into a `Key` (the
bits of its UTF-8 bytes) once, and keeps what the names stand for in a `Trie`: a lookup takes a
time in proportion to the length of the name, whatever the number of elements, in compiled code
and in the kernel.

## Main definitions

* `validSegment`, `nameKey?`, `positional`, `joinId`: the grammar of names.
* `Key`, `keyOf`, `Key.join`: keys.
* `partSplits`: the ways to read an id as a node and a part of its text.
* `Trie`, `Trie.find?`, `Trie.insert`: the table of names.
-/

namespace PILean.Picture

/-! ### The grammar -/

/-- The byte of the separator `.` of the segments of an id. -/
def sepByte : Nat := 46

/-- The byte of `#`, the first character of the segment of an element without a name. -/
def posByte : Nat := 35

/-- The UTF-8 bytes of a string, as numbers. -/
def nameBytes (s : String) : List Nat := s.toByteArray.data.toList.map (·.toNat)

/-- The key of a name: the bits of its UTF-8 bytes, eight for each byte, the lowest first. -/
abbrev Key := List Bool

/-- The eight bits of a number below 256, the lowest first. -/
def byteBits (b : Nat) : List Bool :=
  [b % 2 == 1, b / 2 % 2 == 1, b / 4 % 2 == 1, b / 8 % 2 == 1, b / 16 % 2 == 1, b / 32 % 2 == 1,
    b / 64 % 2 == 1, b / 128 % 2 == 1]

/-- The key of a list of bytes. -/
def bytesKey : List Nat → Key
  | [] => []
  | b :: bs => byteBits b ++ bytesKey bs

/-- The key of a string: of an id, or of a reference. -/
def keyOf (s : String) : Key := bytesKey (nameBytes s)

/-- The key of bytes without a separator, or `none` if a separator is among them. -/
def segKey? : List Nat → Option Key
  | [] => some []
  | b :: bs => if b = sepByte then none else (segKey? bs).map (byteBits b ++ ·)

/-- The key of a name that an author can give to an element: a string that is not empty, has no
separator `.` and does not start with `#`. `none` for another string. -/
def nameKey? (s : String) : Option Key :=
  match nameBytes s with
  | [] => none
  | b :: bs => if b = posByte then none else segKey? (b :: bs)

/-- True if the string is a name that an author can give to an element: not empty, no separator
`.`, and no `#` at the start. -/
def validSegment (s : String) : Bool := (nameKey? s).isSome

/-- The segment of the element number `i` of a scope, for an element without a name: `#i`. -/
def positional (i : Nat) : String := "#" ++ toString i

/-- The id with the segment `seg` under the id `scope` of a scope (`""` at the top). -/
def joinId (scope seg : String) : String :=
  if scope.isEmpty then seg else scope ++ "." ++ seg

/-- True if the bytes `xs` start the bytes `ys`. -/
def startsBytes : (xs ys : List Nat) → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => x == y && startsBytes xs ys

/-- The number of places at which the bytes `xs` are in the bytes `ys`. -/
def countBytes (xs : List Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if startsBytes xs (y :: ys) then 1 else 0) + countBytes xs ys

/-- True if the byte is a letter of ASCII. -/
def letterByte (b : Nat) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- The splits of the characters `cs` at their dots, put in front of `acc`: the characters before
the dot (after those of `before`, which are in reverse order) and those after it. -/
def dotSplits : (before cs : List Char) → List (String × String) → List (String × String)
  | _, [], acc => acc
  | before, c :: cs, acc =>
    dotSplits (c :: before) cs
      (if c == '.' then (String.ofList before.reverse, String.ofList cs) :: acc else acc)

/-- The ways to read the id `n` as a node and the name of a part of its text: every split at a
dot, the longest node first (a name of a part can have dots, as `0.5` does). -/
def partSplits (n : String) : List (String × String) := dotSplits [] n.toList []

/-- The key of the separator. -/
def Key.dot : Key := byteBits sepByte

/-- The key of the id with the segment of the key `seg` under the scope of the key `scope` (`[]`
at the top): the key of `joinId`. -/
def Key.join (scope seg : Key) : Key :=
  match scope with
  | [] => seg
  | _ => scope ++ Key.dot ++ seg

/-! ### The table of names -/

/-- A table from keys to values: a binary trie. -/
inductive Trie (α : Type) where
  /-- The empty table. -/
  | nil
  /-- A table with the value of the empty key, the keys that start with `false` and the keys that
  start with `true`. -/
  | node (val : Option α) (zero one : Trie α)
  deriving DecidableEq, Repr

namespace Trie

variable {α : Type}

instance : Inhabited (Trie α) := ⟨.nil⟩

/-- The value of the key, if the table has one. -/
def find? : Trie α → Key → Option α
  | .nil, _ => none
  | .node v _ _, [] => v
  | .node _ z _, false :: k => z.find? k
  | .node _ _ o, true :: k => o.find? k

/-- The table with the value `v` at the key `k`. -/
def insert : Trie α → Key → α → Trie α
  | .nil, [], v => .node (some v) .nil .nil
  | .nil, false :: k, v => .node none (insert .nil k v) .nil
  | .nil, true :: k, v => .node none .nil (insert .nil k v)
  | .node _ z o, [], v => .node (some v) z o
  | .node w z o, false :: k, v => .node w (z.insert k v) o
  | .node w z o, true :: k, v => .node w z (o.insert k v)

/-- The table with each value mapped. -/
def map {β : Type} (f : α → β) : Trie α → Trie β
  | .nil => .nil
  | .node v z o => .node (v.map f) (z.map f) (o.map f)

/-- The table with the value `v` at the key `k`, when the key has no value yet: the first value
of a key stays. -/
def insertNew (t : Trie α) (k : Key) (v : α) : Trie α :=
  match t.find? k with
  | some _ => t
  | none => t.insert k v

end Trie

end PILean.Picture
