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

`joinBytes_inj` proves that the bytes of the segments joined with the separator are injective on
lists of segments without a separator. It is a statement about `joinBytes`, a model of the ids:
that `joinId` on strings has the bytes that `joinBytes` gives is tested, not proved.

The kernel of Lean compares strings slowly, so the picture core turns each name into a `Key` (the
bits of its UTF-8 bytes) once, and keeps what the names stand for in a `Trie`: a lookup takes a
time in proportion to the length of the name, whatever the number of elements, in compiled code
and in the kernel.

## Main definitions

* `validSegment`, `nameKey?`, `positional`, `joinId`, `joinBytes`: the grammar of names.
* `Key`, `keyOf`, `Key.join`: keys.
* `hasPart`, `partSplits`: the parts of the text of a node, and the ids of the parts.
* `Trie`, `Trie.find?`, `Trie.insert`: the table of names.

## Main results

* `Trie.find?_insert_self`, `Trie.find?_insert_of_ne`: the laws of the table.
* `joinBytes_inj`, `sepFree_of_validSegment`: the joined bytes of segments without a separator
  are injective; a valid name has no separator.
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

/-- The bytes of a LaTeX source without its control words (`\frac`). `inside` is true after a
backslash and in the letters after it. -/
def dropControls (inside : Bool) : List Nat → List Nat
  | [] => []
  | b :: bs =>
    if b == 92 then dropControls true bs
    else if inside && letterByte b then dropControls true bs
    else b :: dropControls false bs

/-- The number that the decimal digits give, `none` for no digit or another byte. -/
def digits? : List Nat → Option Nat → Option Nat
  | [], acc => acc
  | b :: bs, acc => if 48 ≤ b && b ≤ 57 then digits? bs (some (10 * acc.getD 0 + (b - 48))) else none

/-- The name of a part without its number, and the number: `b^2#3` is `b^2` and 3. -/
def partNumber (part : List Nat) : List Nat × Nat :=
  let (after, before) := part.reverse.span (· != 35)
  match before with
  | _ :: before =>
    match digits? after.reverse none, before with
    | some k, _ :: _ => (before.reverse, k)
    | _, _ => (part, 1)
  | [] => (part, 1)

/-- True if a text with the LaTeX source `text` may have the part `part`: the source has the
characters of the part, without their spaces, as often as its number asks for; or it gives a piece
the tag `part`; or the part is a position (`@…`), which is not looked for. The typesetter decides:
the renderer reports a part that a text does not have. -/
def hasPart (text part : String) : Bool :=
  let noSpace := fun (bs : List Nat) => bs.filter (· != 32)
  let src := noSpace (nameBytes text)
  match noSpace (nameBytes part) with
  | [] => false
  | 64 :: _ => true
  | 35 :: tag => countBytes ([123] ++ tag ++ [125]) src > 0
  | bs =>
    let (name, k) := partNumber bs
    let src := if name.contains 92 then src else dropControls false src
    max 1 k ≤ countBytes name src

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

/-- The bytes of the segments, joined with the separator: the bytes of an id. -/
def joinBytes : List (List Nat) → List Nat
  | [] => []
  | [s] => s
  | s :: t :: ss => s ++ sepByte :: joinBytes (t :: ss)

/-- True if the bytes of a segment have no separator among them. -/
def sepFree (s : List Nat) : Bool := !s.contains sepByte

/-- Bytes without a separator: the first is not one, and the rest have none. -/
theorem sepFree_cons {c : Nat} {s : List Nat} (h : sepFree (c :: s) = true) :
    c ≠ sepByte ∧ sepFree s = true := by
  simp only [sepFree, List.contains_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq] at h ⊢
  exact ⟨fun e => h.1 e.symm, h.2⟩

/-- A segment without a separator, followed by a separator, is read back in one way. -/
theorem append_sep_inj : ∀ {s t : List Nat} {u v : List Nat}, sepFree s = true →
    sepFree t = true → s ++ sepByte :: u = t ++ sepByte :: v → s = t ∧ u = v
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: t, _, _, _, ht, h => by
    have := (sepFree_cons ht).1
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm this
  | c :: s, [], _, _, hs, _, h => by
    have := (sepFree_cons hs).1
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 this
  | c :: s, d :: t, u, v, hs, ht, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := append_sep_inj (sepFree_cons hs).2 (sepFree_cons ht).2 h.2
    exact ⟨by rw [h.1, this.1], this.2⟩

/-- A segment without a separator is not a segment, a separator and more. -/
theorem ne_append_sep : ∀ {s t u : List Nat}, sepFree s = true → s ≠ t ++ sepByte :: u
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | c :: s, [], u, hs, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact (sepFree_cons hs).1 h.1
  | c :: s, d :: t, u, hs, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact ne_append_sep (sepFree_cons hs).2 h.2

/-- The text of an id is injective on lists of segments without a separator: two elements with
different lists of names have different ids. -/
theorem joinBytes_inj : ∀ {xs ys : List (List Nat)}, (∀ s ∈ xs, sepFree s = true) →
    (∀ s ∈ ys, sepFree s = true) → xs ≠ [] → ys ≠ [] → joinBytes xs = joinBytes ys → xs = ys
  | [], _, _, _, h, _, _ => absurd rfl h
  | _, [], _, _, _, h, _ => absurd rfl h
  | [s], [t], _, _, _, _, h => by simpa [joinBytes] using h
  | [s], t :: t' :: ys, hx, _, _, _, h => by
    simp only [joinBytes] at h
    exact absurd h (ne_append_sep (hx s (by simp)))
  | s :: s' :: xs, [t], _, hy, _, _, h => by
    simp only [joinBytes] at h
    exact absurd h.symm (ne_append_sep (hy t (by simp)))
  | s :: s' :: xs, t :: t' :: ys, hx, hy, _, _, h => by
    simp only [joinBytes] at h
    have hst := append_sep_inj (hx s (by simp)) (hy t (by simp)) h
    have := joinBytes_inj (xs := s' :: xs) (ys := t' :: ys)
      (fun a ha => hx a (List.mem_cons_of_mem _ ha)) (fun a ha => hy a (List.mem_cons_of_mem _ ha))
      (by simp) (by simp) hst.2
    rw [hst.1, this]

/-- The bytes of a name that an author can give have no separator among them. -/
theorem sepFree_of_segKey? : ∀ {bs : List Nat} {k : Key}, segKey? bs = some k → sepFree bs = true
  | [], _, _ => rfl
  | b :: bs, k, h => by
    unfold segKey? at h
    split at h
    · cases h
    · next hb =>
      cases hk : segKey? bs with
      | none => rw [hk] at h; cases h
      | some k' =>
        have := sepFree_of_segKey? hk
        simp only [sepFree, List.contains_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, ne_eq] at this ⊢
        exact ⟨fun e => hb e.symm, this⟩

/-- A name that an author can give has no separator in its bytes. -/
theorem sepFree_of_validSegment {s : String} (h : validSegment s = true) :
    sepFree (nameBytes s) = true := by
  unfold validSegment nameKey? at h
  split at h
  · cases h
  · next b bs hb =>
    split at h
    · cases h
    · rw [hb]
      cases hk : segKey? (b :: bs) with
      | none => rw [hk] at h; cases h
      | some k => exact sepFree_of_segKey? hk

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

/-- The empty table has no value. -/
@[simp] theorem find?_nil (k : Key) : (nil : Trie α).find? k = none := by
  cases k <;> rfl

/-- The table gives the value that was put at a key. -/
@[simp] theorem find?_insert_self : ∀ (t : Trie α) (k : Key) (v : α),
    (t.insert k v).find? k = some v
  | .nil, [], _ => rfl
  | .nil, false :: k, v => find?_insert_self .nil k v
  | .nil, true :: k, v => find?_insert_self .nil k v
  | .node .., [], _ => rfl
  | .node _ z _, false :: k, v => find?_insert_self z k v
  | .node _ _ o, true :: k, v => find?_insert_self o k v

/-- A value put at a key does not change the value of another key. -/
theorem find?_insert_of_ne : ∀ (t : Trie α) {k k' : Key} (v : α), k ≠ k' →
    (t.insert k v).find? k' = t.find? k'
  | .nil, [], [], _, h => absurd rfl h
  | .nil, [], false :: _, _, _ => by simp [insert, find?]
  | .nil, [], true :: _, _, _ => by simp [insert, find?]
  | .nil, false :: k, [], _, _ => rfl
  | .nil, false :: k, false :: k', v, h => by
    simpa [insert, find?] using find?_insert_of_ne .nil v (fun e => h (by rw [e]))
  | .nil, false :: k, true :: k', _, _ => by simp [insert, find?]
  | .nil, true :: k, [], _, _ => rfl
  | .nil, true :: k, false :: k', _, _ => by simp [insert, find?]
  | .nil, true :: k, true :: k', v, h => by
    simpa [insert, find?] using find?_insert_of_ne .nil v (fun e => h (by rw [e]))
  | .node .., [], [], _, h => absurd rfl h
  | .node .., [], false :: _, _, _ => rfl
  | .node .., [], true :: _, _, _ => rfl
  | .node .., false :: k, [], _, _ => rfl
  | .node _ z _, false :: k, false :: k', v, h =>
    find?_insert_of_ne z v (fun e => h (by rw [e]))
  | .node .., false :: k, true :: k', _, _ => rfl
  | .node .., true :: k, [], _, _ => rfl
  | .node .., true :: k, false :: k', _, _ => rfl
  | .node _ _ o, true :: k, true :: k', v, h =>
    find?_insert_of_ne o v (fun e => h (by rw [e]))

/-- The table with each value mapped. -/
def map {β : Type} (f : α → β) : Trie α → Trie β
  | .nil => .nil
  | .node v z o => .node (v.map f) (z.map f) (o.map f)

/-- A lookup in a mapped table is the mapped lookup. -/
@[simp] theorem find?_map {β : Type} (f : α → β) : ∀ (t : Trie α) (k : Key),
    (t.map f).find? k = (t.find? k).map f
  | .nil, k => by simp [map]
  | .node .., [] => rfl
  | .node _ z _, false :: k => find?_map f z k
  | .node _ _ o, true :: k => find?_map f o k

/-- The table with the value `v` at the key `k`, when the key has no value yet: the first value
of a key stays. -/
def insertNew (t : Trie α) (k : Key) (v : α) : Trie α :=
  match t.find? k with
  | some _ => t
  | none => t.insert k v

/-- A key that has a value keeps it when another value is put in the table. -/
theorem find?_insertNew_of_some {t : Trie α} {k : Key} {v : α} (k' : Key) (w : α)
    (h : t.find? k = some v) : (t.insertNew k' w).find? k = some v := by
  unfold insertNew
  split
  · exact h
  · next hn =>
    by_cases e : k' = k
    · subst e; rw [hn] at h; cases h
    · rw [find?_insert_of_ne t w e]; exact h

/-- A key without a value has the value that is put at it. -/
theorem find?_insertNew_self {t : Trie α} {k : Key} (v : α) (h : t.find? k = none) :
    (t.insertNew k v).find? k = some v := by
  simp [insertNew, h]

end Trie

end PILean.Picture
