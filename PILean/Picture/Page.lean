/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Offsets on the page as linear forms

A resolved position of a picture is a world point and an offset on the page in points. The offset
comes from the boxes of nodes (an anchor of a node is its center moved by half its box), and the
size of a box is known only when the text is measured. So that a picture is resolved once, for
every measure, an offset is kept as a linear form in the dimensions of the boxes: a rational
constant and rational multiples of *atoms*, where an atom is one dimension of the box of one
node. `Lin.eval` gives the offset for the dimensions that a measure gives.

A linear form is kept in a normal form (atoms in increasing order, no coefficient zero), so two
forms are equal as values exactly when they are equal for every assignment of independent atoms.

## Main definitions

* `Lin`: a linear form. `Lin.const`, `Lin.atom`, `Lin.add`, `Lin.smul`, `Lin.neg`, `Lin.sub`.
* `Lin.eval`: the value for an assignment of the atoms.
* `Page`: a pair of linear forms, the offset to the right and the offset upward.
-/

namespace PILean.Picture

/-- A linear form: a constant and rational multiples of atoms, the atoms in increasing order and
no coefficient zero. -/
structure Lin where
  /-- The constant. -/
  const : Rat := 0
  /-- The atoms with their coefficients. -/
  terms : List (Nat × Rat) := []
  deriving DecidableEq, Repr, Inhabited

namespace Lin

instance : OfNat Lin 0 := ⟨{}⟩

/-- The form of one atom. -/
def atom (a : Nat) : Lin := ⟨0, [(a, 1)]⟩

/-- The terms with `q` times the atom `a` added. -/
def insert (a : Nat) (q : Rat) : List (Nat × Rat) → List (Nat × Rat)
  | [] => if q = 0 then [] else [(a, q)]
  | (b, r) :: ts =>
    if a < b then (if q = 0 then (b, r) :: ts else (a, q) :: (b, r) :: ts)
    else if a = b then (if q + r = 0 then ts else (a, q + r) :: ts)
    else (b, r) :: insert a q ts

/-- The sum of two forms. -/
def add (x y : Lin) : Lin :=
  ⟨x.const + y.const, y.terms.foldr (fun t acc => insert t.1 t.2 acc) x.terms⟩

/-- The form times a rational. -/
def smul (k : Rat) (x : Lin) : Lin :=
  if k = 0 then {} else ⟨k * x.const, x.terms.map fun t => (t.1, k * t.2)⟩

/-- The opposite form. -/
def neg (x : Lin) : Lin := smul (-1) x

/-- The difference of two forms. -/
def sub (x y : Lin) : Lin := add x (neg y)

instance : Add Lin := ⟨add⟩
instance : Neg Lin := ⟨neg⟩
instance : Sub Lin := ⟨sub⟩

/-- The form of a rational constant. -/
def ofRat (q : Rat) : Lin := ⟨q, []⟩

/-- True if the form is the constant zero. -/
def isZero (x : Lin) : Bool := x.const == 0 && x.terms.isEmpty

/-- The value of the terms for the assignment `env` of the atoms. -/
def evalTerms (env : Nat → Rat) : List (Nat × Rat) → Rat
  | [] => 0
  | (a, q) :: ts => q * env a + evalTerms env ts

/-- The value of the form for the assignment `env` of the atoms. -/
def eval (env : Nat → Rat) (x : Lin) : Rat := x.const + evalTerms env x.terms

end Lin

/-- An offset on the page as two linear forms: to the right, and upward. -/
structure Page where
  /-- The offset to the right. -/
  x : Lin := 0
  /-- The offset upward. -/
  y : Lin := 0
  deriving DecidableEq, Repr, Inhabited

namespace Page

instance : OfNat Page 0 := ⟨{}⟩

/-- The sum of two offsets. -/
def add (p q : Page) : Page := ⟨p.x + q.x, p.y + q.y⟩

/-- The difference of two offsets. -/
def sub (p q : Page) : Page := ⟨p.x - q.x, p.y - q.y⟩

instance : Add Page := ⟨add⟩
instance : Sub Page := ⟨sub⟩

/-- The offset times a rational. -/
def smul (k : Rat) (p : Page) : Page := ⟨Lin.smul k p.x, Lin.smul k p.y⟩

/-- The offset of a constant number of points. -/
def ofPts (d : Rat × Rat) : Page := ⟨Lin.ofRat d.1, Lin.ofRat d.2⟩

/-- True if the offset is zero. -/
def isZero (p : Page) : Bool := p.x.isZero && p.y.isZero

/-- The offset in points for the assignment `env` of the atoms. -/
def eval (env : Nat → Rat) (p : Page) : Rat × Rat := (p.x.eval env, p.y.eval env)

end Page

end PILean.Picture
