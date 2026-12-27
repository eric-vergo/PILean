/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Dynkin

/-!
# Coxeter diagrams

A `Coxeter` is a square matrix of natural numbers: the entry in row `i` and column `j` is the number
`m` in the relation `(sᵢ sⱼ) ^ m = 1` of a Coxeter group, and 0 stands for `∞`, as in Mathlib's
`CoxeterMatrix`. `Coxeter.IsCoxeter` decides that it is a Coxeter matrix: symmetric, 1 on the
diagonal, and no other entry 1.

`Coxeter.draw` draws the diagram:

```
(Coxeter.H 4).draw
(Coxeter.triangle 3 7 2).draw (labels := .generators)
Dynkin.F.cartan.coxeter.draw
```

Two vertices with the entry 2 are not joined: the two generators commute. Each other pair is joined
by a line, with the entry beside it when it is not 3. What is drawn is `Coxeter.edges`.

The vertices have the places of the Dynkin diagram with the same lines (`Cartan.places`): the usual
places for a known shape, a longest path for another tree, and else a circle. A number slides along
its line when another line is too near, and the diagram is enlarged when that is not enough
(`Coxeter.numberPlace`, `Coxeter.diagramPlaces`). A matrix that is not a
Coxeter matrix is a problem of the picture, which is then not written.

## Main definitions

* `Coxeter`, `Coxeter.entry`, `Coxeter.IsCoxeter`, `Coxeter.problems`.
* `Coxeter.edges`, `Coxeter.ofEdges`: the lines with their numbers, and the matrix that has them.
* `Coxeter.I`, `Coxeter.H`, `Coxeter.triangle`: dihedral groups, the types H, and triangle groups.
* `Cartan.coxeter`: the Coxeter matrix that the usual rule gives for a Cartan matrix.
* `Coxeter.picture`: the picture of the diagram alone, with 34 points to the unit.
* `CoxeterLabels`, `Coxeter.draw`: the diagram as an element of a picture.
* `Coxeter.numberPlace`, `Coxeter.diagramPlaces`: the places of the numbers and of the vertices.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-- A square matrix of natural numbers, by its rows; 0 stands for `∞`: `⟨[[1, 5], [5, 1]]⟩`. -/
structure Coxeter where
  /-- The rows. -/
  rows : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Coxeter

/-! ### Matrices -/

/-- The number of rows. -/
def size (M : Coxeter) : Nat := M.rows.length

/-- The entry in row `i` and column `j`, both from 0; 2 outside the matrix. -/
def entry (M : Coxeter) (i j : Nat) : Nat := (M.rows.getD i []).getD j 2

/-- The matrix of the size `n` with the entries `f i j`. -/
def ofFn (n : Nat) (f : Nat → Nat → Nat) : Coxeter :=
  ⟨(List.range n).map fun i => (List.range n).map (f i)⟩

/-- The property of a Coxeter matrix: the rows have the length of the matrix, the diagonal entries
are 1, no other entry is 1, and the matrix is symmetric. -/
def IsCoxeter (M : Coxeter) : Prop :=
  (∀ r ∈ M.rows, r.length = M.size) ∧ ∀ i, i < M.size → ∀ j, j < M.size →
    (M.entry i j = 1 ↔ i = j) ∧ M.entry i j = M.entry j i

instance (M : Coxeter) : Decidable M.IsCoxeter := inferInstanceAs (Decidable (_ ∧ _))

/-- What keeps the matrix from being a Coxeter matrix, in words; nothing for a Coxeter matrix. Rows
and columns are counted from 1. -/
def problems (M : Coxeter) : List String :=
  let n := M.size
  if M.IsCoxeter then []
  else if M.rows.any (·.length ≠ n) then ["the matrix is not square"]
  else (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    let (a, b) := (M.entry i j, M.entry j i)
    if i = j then
      if a = 1 then none else some s!"the entry ({i + 1}, {i + 1}) is {a}, and it must be 1"
    else if a = 1 then some s!"the entry ({i + 1}, {j + 1}) is 1, and only the diagonal has 1"
    else if a ≠ b then
      some s!"the entry ({i + 1}, {j + 1}) is {a}, and the entry ({j + 1}, {i + 1}) is {b}"
    else none

/-! ### Lines -/

/-- The lines of the diagram: each pair of vertices `i < j` with an entry other than 2, and this
entry. -/
def edges (M : Coxeter) : List ((Nat × Nat) × Nat) :=
  (Cartan.pairs M.size).filterMap fun p =>
    (if M.entry p.1 p.2 = 2 then none else some (M.entry p.1 p.2)).map (p, ·)

/-- The matrix with `n` rows that has the lines `es`. -/
def ofEdges (n : Nat) (es : List ((Nat × Nat) × Nat)) : Coxeter :=
  ofFn n fun i j => if i = j then 1 else (es.lookup (min i j, max i j)).getD 2

/-- The formula beside a line with the number `m`: nothing for 3, and `\infty` for 0. -/
def lineText (m : Nat) : Option String :=
  if m = 3 then none else some (if m = 0 then "\\infty" else toString m)

/-! ### Groups -/

/-- The dihedral group of order `2 m`, the symmetries of the regular `m`-gon; `I 0` is the infinite
dihedral group. -/
def I (m : Nat) : Coxeter := ⟨[[1, m], [m, 1]]⟩

/-- The type `Hₙ`: a path with the number 5 on its first line. `H 3` is the group of the
icosahedron, and `H 4` that of the 600-cell. Mathlib numbers the generators in the opposite
order: its `CoxeterMatrix.H₃` and `CoxeterMatrix.H₄` have the 5 on the last line. -/
def H (n : Nat) : Coxeter :=
  ofFn n fun i j => if i = j then 1 else if i + 1 = j || j + 1 = i then
    if min i j = 0 then 5 else 3 else 2

/-- The group of the reflections in the sides of a triangle with the angles `π / p`, `π / q` and
`π / r`; the angle is 0 for the number 0. -/
def triangle (p q r : Nat) : Coxeter := ⟨[[1, p, r], [p, 1, q], [r, q, 1]]⟩

end Coxeter

/-- The Coxeter matrix of a Cartan matrix by the usual rule for the Weyl group: 2, 3, 4 or 6 for two
simple roots whose entries have the product 0, 1, 2 or 3, and `∞` for a larger product. -/
def Cartan.coxeter (M : Cartan) : Coxeter :=
  .ofFn M.size fun i j => if i = j then 1 else
    match (M.entry i j * M.entry j i).natAbs with
    | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0

/-! ### The drawing -/

/-- What is written at the vertices of a Coxeter diagram. -/
inductive CoxeterLabels where
  /-- Nothing. -/
  | none
  /-- The generators `sᵢ`, from 1. -/
  | generators
  /-- The numbers, from 1. -/
  | numbers
  /-- These formulas, vertex by vertex. -/
  | these (fs : List String)
  deriving DecidableEq, Repr, Inhabited

namespace Coxeter

/-- The Cartan matrix with one line for each line of the diagram: it gives the vertices their
places. -/
def skeleton (M : Coxeter) : Cartan :=
  .ofFn M.size fun i j => if i = j then 2 else if M.entry i j = 2 then 0 else -1

/-- The labels of the vertices. -/
def labelTexts (M : Coxeter) : CoxeterLabels → List String
  | .none => []
  | .generators => (List.range M.size).map fun i => s!"$s_\{{i + 1}}$"
  | .numbers => (List.range M.size).map fun i => s!"${i + 1}$"
  | .these fs => fs.map fun f => s!"${f}$"

/-- The way from the line from `p` to `q` to the center of its formula `s`. It goes up from the
line, or, for vertices round a circle with the center `c`, outside. -/
def numberOffset (c : Option QPoint) (s : String) (p q : QPoint) : QPoint :=
  let m := midpoint p q
  let u := vperp (Cartan.direction p q)
  let out := match c with
    | some c => vdot u (vsub m c)
    | none => if u.2 = 0 then -u.1 else u.2
  let u := if out < 0 then vneg u else u
  vadd (TextBox.support u (textHalf s)) (vsmul (1 / 9) u)

/-- The number of a line as a formula: `∞` for the entry 0. -/
def numberText (m : Nat) : String := if m = 0 then "\\infty" else toString m

/-- The center of the circle of the vertices of a diagram with as many lines as vertices or more:
the mean of their places. A connected diagram of this kind is not a tree. -/
def center (M : Coxeter) (ps : List QPoint) : Option QPoint :=
  if M.size ≤ M.edges.length then some (vsmul (1 / (M.size : Rat)) (ps.foldl vadd (0, 0))) else none

/-- The lines of the diagram other than that between the vertices `i` and `j`. -/
def others (M : Coxeter) (ps : List QPoint) (i j : Nat) : List (QPoint × QPoint) :=
  Cartan.otherBonds M.size (fun k l => M.entry k l != 2) ps i j

/-- The center of the number of the line between the vertices `i` and `j`: beside the middle of the
line, or, where another line is nearer there, beside another one of the `Cartan.stops`. -/
def numberPlace (M : Coxeter) (ps : List QPoint) (i j : Nat) : QPoint :=
  let (p, q) := (ps.getD i (0, 0), ps.getD j (0, 0))
  Cartan.besideBond (M.others ps i j) p q
    (numberOffset (M.center ps) (numberText (M.entry i j)) p q)

/-- True if the number of each line that has one has a free stop. -/
def numbersFree (M : Coxeter) (ps : List QPoint) : Bool :=
  (Cartan.pairs M.size).all fun (i, j) => M.entry i j == 2 || M.entry i j == 3 ||
    let (p, q) := (ps.getD i (0, 0), ps.getD j (0, 0))
    (Cartan.stop? (M.others ps i j) p q
      (numberOffset (M.center ps) (numberText (M.entry i j)) p q)).isSome

/-- The places of the vertices in the drawing: those of the Dynkin diagram with the same lines,
enlarged when a number has no free stop there. -/
def diagramPlaces (M : Coxeter) : List QPoint :=
  withReduced M.rows fun rows => Cartan.enlarge (skeleton ⟨rows⟩).places (numbersFree ⟨rows⟩)

/-- The Coxeter diagram of the matrix as an element of a picture, one unit between two neighbors.
For a matrix that is not a Coxeter matrix the picture has a problem, the first one of
`Coxeter.problems`. The picture needs about 34 points for one unit, as `Coxeter.picture` has: write
`unit := some 34` in a picture of your own.

A number stands beside the middle of its line. Where another line is as near there, it slides along
its own line to the first one of the `Cartan.stops` at which its center is nearer to it than to all
others, and when some number has no such stop, the whole diagram is enlarged by up to a factor of 4
(`Cartan.enlargements`). With many crossing lines no factor can be enough; then the numbers without
a free stop stand at the middle, in the size of one unit. That a number is off the labels of the
vertices and off the other numbers is not checked.

* `labels` says what is written at the vertices.
* `filled` has the numbers (from 0) of the vertices that are filled, for example those of a
  parabolic subgroup.
* `name` names the diagram: with `name := "H"`, `H.v3` is the center of the vertex number 3, from
  0. -/
def draw {K : Type} [Scalar K] (M : Coxeter) (labels : CoxeterLabels := .none)
    (filled : List Nat := []) (name : String := "") : Elem K :=
  withReduced M.rows fun rows =>
  let M : Coxeter := ⟨rows⟩
  match M.problems with
  | [] => withReduced M.diagramPlaces fun ps =>
    let numbers : List (Elem K) := M.edges.filterMap fun ((i, j), m) =>
      (lineText m).map fun s => withReduced (M.numberPlace ps i j) fun p =>
        node "" s!"${s}$" |>.pos (pt p)
    .scope {} (M.skeleton.drawAt ps (M.labelTexts labels) filled [] none name :: numbers)
  | p :: _ => refusal s!"the Coxeter diagram of a matrix that is not a Coxeter matrix: {p}"

/-- The picture of the diagram alone, with 34 points to the unit. The other parameters are those of
`Coxeter.draw`. -/
def picture {K : Type} [Scalar K] (M : Coxeter) (labels : CoxeterLabels := .none)
    (filled : List Nat := []) (title : String := "") (description : String := "") : Picture K :=
  { elems := [M.draw labels filled], unit := some 34, title, description }

end Coxeter

end PILean.Algebra
