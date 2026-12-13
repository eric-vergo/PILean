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
forms are equal as values exactly when they are equal for every assignment of independent atoms,
and the kernel decides a statement about a form.

## Main definitions

* `Lin`: a linear form. `Lin.const`, `Lin.atom`, `Lin.add`, `Lin.smul`, `Lin.neg`, `Lin.sub`.
* `Lin.eval`: the value for an assignment of the atoms.
* `Page`: a pair of linear forms, the offset to the right and the offset upward.

## Main results

* `Lin.eval_const`, `Lin.eval_zero`, `Lin.eval_add`, `Lin.eval_smul`, `Lin.eval_neg`,
  `Lin.eval_sub`: `eval` is linear.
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

/-- The value of the form zero is zero. -/
@[simp] theorem eval_zero (env : Nat → Rat) : eval env 0 = 0 := by
  show (0 : Rat) + 0 = 0
  grind

/-- The value of a constant is the constant. -/
@[simp] theorem eval_ofRat (env : Nat → Rat) (q : Rat) : eval env (ofRat q) = q := by
  show q + 0 = q
  grind

/-- The value of an atom is what the assignment gives it. -/
@[simp] theorem eval_atom (env : Nat → Rat) (a : Nat) : eval env (atom a) = env a := by
  show (0 : Rat) + (1 * env a + 0) = env a
  grind

/-- The value of terms with a multiple of an atom added is the sum of the values. -/
theorem evalTerms_insert (env : Nat → Rat) (a : Nat) (q : Rat) :
    ∀ ts, evalTerms env (insert a q ts) = q * env a + evalTerms env ts
  | [] => by
    unfold insert
    split
    · next h => simp only [evalTerms, h]; grind
    · simp only [evalTerms]
  | (b, r) :: ts => by
    unfold insert
    split
    · split
      · next h => simp only [evalTerms, h]; grind
      · simp only [evalTerms]
    · split
      · next h =>
        subst h
        split
        · next h0 => simp only [evalTerms]; grind
        · simp only [evalTerms]; grind
      · simp only [evalTerms, evalTerms_insert env a q ts]; grind

/-- The value of the terms of a sum is the sum of the values of the terms. -/
theorem evalTerms_foldr (env : Nat → Rat) (xs : List (Nat × Rat)) :
    ∀ ys : List (Nat × Rat), evalTerms env (ys.foldr (fun t acc => insert t.1 t.2 acc) xs) =
      evalTerms env xs + evalTerms env ys
  | [] => by simp only [List.foldr, evalTerms]; grind
  | (a, q) :: ys => by
    simp only [List.foldr, evalTerms, evalTerms_insert, evalTerms_foldr env xs ys]; grind

/-- The value of a sum is the sum of the values. -/
@[simp] theorem eval_add (env : Nat → Rat) (x y : Lin) :
    eval env (x + y) = eval env x + eval env y := by
  show eval env (add x y) = _
  simp only [eval, add, evalTerms_foldr]; grind

/-- The value of terms times a rational is the product. -/
theorem evalTerms_map (env : Nat → Rat) (k : Rat) :
    ∀ ts : List (Nat × Rat), evalTerms env (ts.map fun t => (t.1, k * t.2)) = k * evalTerms env ts
  | [] => by simp only [List.map, evalTerms]; grind
  | (a, q) :: ts => by simp only [List.map, evalTerms, evalTerms_map env k ts]; grind

/-- The value of a multiple is the multiple of the value. -/
@[simp] theorem eval_smul (env : Nat → Rat) (k : Rat) (x : Lin) :
    eval env (smul k x) = k * eval env x := by
  unfold smul
  split
  · next h => subst h; show eval env 0 = _; rw [eval_zero]; grind
  · simp only [eval, evalTerms_map]; grind

/-- The value of the opposite is the opposite of the value. -/
@[simp] theorem eval_neg (env : Nat → Rat) (x : Lin) : eval env (-x) = -eval env x := by
  show eval env (smul (-1) x) = _
  rw [eval_smul]; grind

/-- The value of a difference is the difference of the values. -/
@[simp] theorem eval_sub (env : Nat → Rat) (x y : Lin) :
    eval env (x - y) = eval env x - eval env y := by
  show eval env (x + -y) = _
  rw [eval_add, eval_neg]; grind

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

/-- The offset zero is zero points. -/
@[simp] theorem eval_zero (env : Nat → Rat) : eval env 0 = (0, 0) := by
  show (Lin.eval env 0, Lin.eval env 0) = _
  simp

/-- The offset of a constant number of points is that number. -/
@[simp] theorem eval_ofPts (env : Nat → Rat) (d : Rat × Rat) : eval env (ofPts d) = d := by
  simp [eval, ofPts]

/-- The points of a sum of offsets are the sums of the points. -/
@[simp] theorem eval_add (env : Nat → Rat) (p q : Page) :
    eval env (p + q) = ((eval env p).1 + (eval env q).1, (eval env p).2 + (eval env q).2) := by
  show eval env (add p q) = _
  simp [eval, add]

/-- The points of a difference of offsets are the differences of the points. -/
@[simp] theorem eval_sub (env : Nat → Rat) (p q : Page) :
    eval env (p - q) = ((eval env p).1 - (eval env q).1, (eval env p).2 - (eval env q).2) := by
  show eval env (sub p q) = _
  simp [eval, sub]

end Page

end PILean.Picture
