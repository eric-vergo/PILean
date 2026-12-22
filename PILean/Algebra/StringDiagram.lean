/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Basic

/-!
# String diagrams

A `StringDiagram A B` is a formal composite of boxes, spiders, cups, caps and crossings, from the
wires `A` to the wires `B`. It is written as a formula, and its type checks that the wires fit:

```
open scoped PILean.Algebra.StringDiagram in
def mult : StringDiagram ["A", "A"] ["A"] := .spider ["A", "A"] ["A"]
#check (mult ⊗ .id ["A"]) ≫ mult
```

`f ≫ g` is `f` first and then `g`, and `f ⊗ g` is `f` beside `g`. A diagram is read from the top to
the bottom. A cup `∪` and a cap `∩` join a wire with its dual.

## What is exact

`StringDiagram.rows` is the diagram as rows of pieces, and `StringDiagram.rows_fit` proves that the
rows fit together from `A` to `B`. `StringDiagram.wiring` says which ends each strand of the drawing
joins: it is computed from the same strands that `StringDiagram.draw` draws. The curves have rational
control points.

Two diagrams with equal wirings are not claimed to be isotopic, and an equation of diagrams that is
drawn is not claimed to hold: that is the content of a theorem about a category. The columns, the
height of the rows and the shape of the curves are illustration.

## Main definitions

* `Wire`, `StringDiagram`, `StringDiagram.comp`, `StringDiagram.tensor`, with the notation `≫` and
  `⊗` of the namespace `StringDiagram`.
* `StringDiagram.box`, `spider`, `cup`, `cap`, `braid`, `braidInv`, `swap`: the pieces.
* `StringDiagram.rows`, `StringDiagram.strands`, `StringDiagram.wiring`, `StringDiagram.loops`.
* `StringDiagram.draw`, `StringDiagram.equation`: the pictures.

## Main results

* `StringDiagram.rows_fit`: the rows of a diagram fit.
* `StringDiagram.zigzag_left`, `StringDiagram.zigzag_right`: the two sides of the zig-zag identities
  have the wiring of a straight wire.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-- A wire: its name, a formula, and whether it is the dual. A string is the wire with this name. -/
structure Wire where
  /-- The name, a formula. -/
  name : String := ""
  /-- True for the dual of the named object. -/
  dual : Bool := false
  deriving DecidableEq, Repr, Inhabited

instance : Coe String Wire := ⟨fun s => { name := s }⟩

/-- The dual wire. -/
def Wire.star (w : Wire) : Wire := { w with dual := !w.dual }

/-- The name of the wire as a formula: `A`, or `A^{*}` for a dual. -/
def Wire.tex (w : Wire) : String :=
  if w.name.isEmpty then "" else if w.dual then w.name ++ "^{*}" else w.name

/-- The kind of a piece of a string diagram. -/
inductive PieceKind where
  /-- A straight wire. -/
  | wire
  /-- A box with a name. -/
  | box (name : String)
  /-- A point where wires meet; an `hollow` one is drawn as a small circle. -/
  | spider (hollow : Bool)
  /-- Two wires that end in each other below. -/
  | cup
  /-- Two wires that end in each other above. -/
  | cap
  /-- Two wires that cross. With `some true` the wire from the upper left is over the other one, with
  `some false` it is under it, and with `none` there is no over and under. -/
  | cross (over : Option Bool)
  deriving DecidableEq, Repr, Inhabited

/-- A piece of a string diagram with the wires above it and below it. -/
structure StringPiece where
  /-- The kind. -/
  kind : PieceKind
  /-- The wires above. -/
  dom : List Wire
  /-- The wires below. -/
  cod : List Wire
  deriving DecidableEq, Repr, Inhabited

/-- A string diagram from the wires `A`, above, to the wires `B`, below. -/
inductive StringDiagram : List Wire → List Wire → Type where
  /-- The straight wires `A`. -/
  | id (A : List Wire) : StringDiagram A A
  /-- One piece. -/
  | piece (p : StringPiece) : StringDiagram p.dom p.cod
  /-- The diagram `f`, and `g` below it. -/
  | comp {A B C : List Wire} (f : StringDiagram A B) (g : StringDiagram B C) : StringDiagram A C
  /-- The diagram `f`, and `g` on the right of it. -/
  | tensor {A B C D : List Wire} (f : StringDiagram A B) (g : StringDiagram C D) :
      StringDiagram (A ++ C) (B ++ D)

namespace StringDiagram

/-- `f ≫ g` is the diagram `f` with `g` below it (`StringDiagram.comp`). -/
scoped syntax:80 (name := compStx) term:81 " ≫ " term:80 : term

/-- `f ⊗ g` is the diagram `f` with `g` on the right of it (`StringDiagram.tensor`). -/
scoped syntax:70 (name := tensorStx) term:71 " ⊗ " term:70 : term

-- the wires are read off the two diagrams, and only then compared with the ones that are expected
macro_rules (kind := compStx)
  | `($f ≫ $g) => `((StringDiagram.comp $f $g :))
macro_rules (kind := tensorStx)
  | `($f ⊗ $g) => `((StringDiagram.tensor $f $g :))

/-- A box with the name `name`, a formula, the wires `dom` above it and `cod` below it. -/
def box (name : String) (dom cod : List Wire) : StringDiagram dom cod := .piece ⟨.box name, dom, cod⟩

/-- A point where the wires `dom` from above and `cod` from below meet: a multiplication, a unit, a
comultiplication, a counit. A `hollow` one is drawn as a small circle. -/
def spider (dom cod : List Wire) (hollow : Bool := false) : StringDiagram dom cod :=
  .piece ⟨.spider hollow, dom, cod⟩

/-- The cup `∪` that joins a wire with its dual on the right. -/
def cup (w : Wire) : StringDiagram [w, w.star] [] := .piece ⟨.cup, [w, w.star], []⟩

/-- The cap `∩` that joins a wire with its dual on the right. -/
def cap (w : Wire) : StringDiagram [] [w, w.star] := .piece ⟨.cap, [], [w, w.star]⟩

/-- The crossing of `a` and `b` where the wire `a`, from the upper left, is over the wire `b`. -/
def braid (a b : Wire) : StringDiagram [a, b] [b, a] := .piece ⟨.cross (some true), [a, b], [b, a]⟩

/-- The crossing of `a` and `b` where the wire `a`, from the upper left, is under the wire `b`: the
inverse of `braid b a`. -/
def braidInv (a b : Wire) : StringDiagram [a, b] [b, a] :=
  .piece ⟨.cross (some false), [a, b], [b, a]⟩

/-- The crossing of `a` and `b` in a symmetric category, without over and under. -/
def swap (a b : Wire) : StringDiagram [a, b] [b, a] := .piece ⟨.cross none, [a, b], [b, a]⟩

/-! ### Rows -/

/-- A row of straight wires. -/
def straight (A : List Wire) : List StringPiece := A.map fun w => ⟨.wire, [w], [w]⟩

/-- The rows with straight wires above and below, so that there are `n` of them. -/
def pad (n : Nat) (A B : List Wire) (rs : List (List StringPiece)) : List (List StringPiece) :=
  let more := n - rs.length
  List.replicate (more / 2) (straight A) ++ rs ++ List.replicate (more - more / 2) (straight B)

/-- The diagram as rows of pieces, from the top down. Diagrams beside each other start in the same row
when they have equally many rows, and else the lower one is in the middle. -/
def rows : {A B : List Wire} → StringDiagram A B → List (List StringPiece)
  | _, _, .id _ => []
  | _, _, .piece p => [[p]]
  | _, _, .comp f g => f.rows ++ g.rows
  | _, _, @tensor A B C D f g =>
    let n := max f.rows.length g.rows.length
    List.zipWith (· ++ ·) (pad n A B f.rows) (pad n C D g.rows)

/-- The rows `rs` fit together from the wires `A` to the wires `B`: the wires above the pieces of the
first row are `A`, those below a row are those above the next one, and those below the last row are
`B`. -/
def Fits : List Wire → List (List StringPiece) → List Wire → Prop
  | A, [], B => A = B
  | A, r :: rs, B => r.flatMap (·.dom) = A ∧ Fits (r.flatMap (·.cod)) rs B

/-- Rows that fit from `A` to `B`, and then rows that fit from `B` to `C`, fit from `A` to `C`. -/
theorem Fits.append {A B C : List Wire} {rs ss : List (List StringPiece)} (h : Fits A rs B)
    (h' : Fits B ss C) : Fits A (rs ++ ss) C := by
  induction rs generalizing A with
  | nil => cases h; exact h'
  | cons r rs ih => exact ⟨h.1, ih h.2⟩

/-- The wires above straight wires are the wires. -/
@[simp] theorem straight_dom (A : List Wire) : (straight A).flatMap (·.dom) = A := by
  induction A with
  | nil => rfl
  | cons a A ih => simpa [straight] using ih

/-- The wires below straight wires are the wires. -/
@[simp] theorem straight_cod (A : List Wire) : (straight A).flatMap (·.cod) = A := by
  induction A with
  | nil => rfl
  | cons a A ih => simpa [straight] using ih

/-- Rows of straight wires fit. -/
theorem fits_replicate (n : Nat) (A : List Wire) : Fits A (List.replicate n (straight A)) A := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨straight_dom A, by simpa using ih⟩

/-- Rows with straight wires above and below fit. -/
theorem Fits.pad {A B : List Wire} {rs : List (List StringPiece)} (h : Fits A rs B) (n : Nat) :
    Fits A (StringDiagram.pad n A B rs) B :=
  ((fits_replicate _ A).append h).append (fits_replicate _ B)

/-- The number of the rows of `pad`. -/
theorem length_pad {n : Nat} {A B : List Wire} {rs : List (List StringPiece)} (h : rs.length ≤ n) :
    (pad n A B rs).length = n := by
  simp only [pad, List.length_append, List.length_replicate]
  omega

/-- Equally many rows beside each other fit when each of the two fits. -/
theorem Fits.zip {A B C D : List Wire} {rs ss : List (List StringPiece)} (h : Fits A rs B)
    (h' : Fits C ss D) (hl : rs.length = ss.length) :
    Fits (A ++ C) (List.zipWith (· ++ ·) rs ss) (B ++ D) := by
  induction rs generalizing A C ss with
  | nil =>
    cases ss with
    | nil => cases h; cases h'; rfl
    | cons => cases hl
  | cons r rs ih =>
    cases ss with
    | nil => cases hl
    | cons s ss =>
      refine ⟨by simp [h.1, h'.1], ?_⟩
      simpa using ih h.2 h'.2 (by simpa using hl)

/-- **The rows of a diagram from `A` to `B` fit together from `A` to `B`.** -/
theorem rows_fit {A B : List Wire} (f : StringDiagram A B) : Fits A f.rows B := by
  induction f with
  | id A => rfl
  | piece p => exact ⟨by simp, by simp [Fits]⟩
  | comp f g hf hg => exact hf.append hg
  | tensor f g hf hg =>
    exact (hf.pad _).zip (hg.pad _)
      ((length_pad (Nat.le_max_left ..)).trans (length_pad (Nat.le_max_right ..)).symm)

/-! ### Columns -/

/-- A piece with its number, its row, and the numbers of the columns of its wires. -/
structure Placed where
  /-- The number of the piece in the reading order. -/
  number : Nat
  /-- The row, from 0. -/
  row : Nat
  /-- The piece. -/
  piece : StringPiece
  /-- The columns of the wires above. -/
  ins : List Nat
  /-- The columns of the wires below. -/
  outs : List Nat
  /-- The column of a piece without wires. -/
  alone : List Nat
  deriving Repr, Inhabited

/-- All columns of the piece. -/
def Placed.columns (p : Placed) : List Nat := p.ins ++ p.outs ++ p.alone

/-- The pieces of a row with their columns, the columns of the wires below the row, and the next free
numbers of a column and of a piece. A piece with as many wires below as above keeps the columns. -/
def placeRow (row : Nat) :
    List StringPiece → List Nat → Nat → Nat → List Placed × List Nat × Nat × Nat
  | [], _, c, k => ([], [], c, k)
  | p :: ps, cols, c, k =>
    let ins := cols.take p.dom.length
    let same := p.dom.length = p.cod.length
    let outs := if same then ins else (List.range p.cod.length).map (c + ·)
    let c := if same then c else c + p.cod.length
    let empty := p.dom.isEmpty && p.cod.isEmpty
    let alone := if empty then [c] else []
    let c := if empty then c + 1 else c
    let number := p.kind != .wire
    let (rest, below, c', k') :=
      placeRow row ps (cols.drop p.dom.length) c (if number then k + 1 else k)
    (⟨k, row, p, ins, outs, alone⟩ :: rest, outs ++ below, c', k')

/-- The rows with their columns, from the row number `row` on (`placeRow`), and the columns above each
row and below the last one. -/
def placeRows : Nat → List (List StringPiece) → List Nat → Nat → Nat →
    List (List Placed) × List (List Nat) × Nat
  | _, [], cols, c, _ => ([], [cols], c)
  | row, r :: rs, cols, c, k =>
    let (ps, below, c, k) := placeRow row r cols c k
    let (rest, levels, c) := placeRows (row + 1) rs below c k
    (ps :: rest, cols :: levels, c)

/-- About the width of a formula in eighths of a unit: a command counts as one letter, and a letter of
an index as less. -/
def nameWidth (s : String) : Nat :=
  let step := fun (st : Nat × Bool × Bool) (c : Char) =>
    -- the width so far, inside a command, inside an index
    let (n, cmd, small) := st
    if c = '\\' then (n + 2, true, small)
    else if cmd && c.isAlpha then (n, true, small)
    else if c = '_' || c = '^' then (n, false, true)
    else if c = '{' || c = '}' || c = ' ' then (n, false, small)
    else (n + if small then 1 else 2, false, small)
  (s.toList.foldl step (0, false, false)).1

/-- How far the piece reaches beyond its outer columns, in eighths of a unit. -/
def Placed.overhang (p : Placed) : Nat :=
  match p.piece.kind with
  | .box name => max 3 ((nameWidth name + 4 - 8 * (max p.ins.length p.outs.length - 1) + 1) / 2)
  | _ => 1

/-- Each two consecutive columns of the list, with the distance of one unit. -/
def neighbors (cs : List Nat) : List (Nat × Nat × Nat) :=
  (cs.zip (cs.drop 1)).map fun (a, b) => (a, b, 8)

/-- The least distances between columns, in eighths of a unit: `(a, b, d)` says that the column `b`
is at least `d` to the right of the column `a`. -/
def spacing (rows : List (List Placed)) : List (Nat × Nat × Nat) :=
  rows.flatMap fun r =>
    (r.flatMap fun p => neighbors p.ins ++ neighbors p.outs) ++
      (r.zip (r.drop 1)).flatMap fun (p, q) =>
        let d := max 8 (p.overhang + q.overhang + 3)
        [p.ins, p.outs, p.alone].flatMap fun cs => match cs.getLast? with
          | none => []
          | some a => [q.ins, q.outs, q.alone].filterMap fun ds => ds.head?.map fun b => (a, b, d)

/-- The values `xs` raised until every distance holds, at most `fuel` times round. -/
def raise (ds : List (Nat × Nat × Nat)) : Nat → List Nat → List Nat
  | 0, xs => xs
  | fuel + 1, xs =>
    let ys := ds.foldl (fun xs (a, b, d) =>
      if xs.getD b 0 < xs.getD a 0 + d then xs.set b (xs.getD a 0 + d) else xs) xs
    withReduced ys fun ys => if ys = xs then xs else raise ds fuel ys

/-- The mean of numbers; zero for none. -/
def mean (xs : List Rat) : Rat := xs.sum / xs.length

/-- The abscissas of `n` columns: the mean of the packing to the left and the packing to the right, and
then the single wire of a piece moved to the middle of its other wires, as far as the distances
allow. -/
def abscissas (n : Nat) (rows : List (List Placed)) : List Rat :=
  let ds := spacing rows
  let left := raise ds n (List.replicate n 0)
  let w := left.foldl max 0
  let right := raise (ds.map fun (a, b, d) => (b, a, d)) n (List.replicate n 0)
  let xs : List Rat := List.zipWith (fun (l r : Nat) => ((l : Rat) + w - r) / 16) left right
  let wishes : List (Nat × List Nat) := rows.flatMap fun r => r.filterMap fun p =>
    match p.ins, p.outs with
    | [_], [_] => none
    | is, [o] => if is.isEmpty then none else some (o, is)
    | [i], os => if os.isEmpty then none else some (i, os)
    | _, _ => none
  withReduced xs fun xs =>
    (wishes ++ wishes.reverse).foldl (init := xs) fun xs (c, cs) =>
      let want := mean (cs.map (xs.getD · 0))
      let x := ds.foldl (init := want) fun x (a, b, d) =>
        if b = c then max x (xs.getD a 0 + (d : Rat) / 8) else x
      let x := ds.foldl (init := x) fun x (a, b, d) =>
        if a = c then min x (xs.getD b 0 - (d : Rat) / 8) else x
      withReduced x fun x => xs.set c x

/-! ### Strands -/

/-- An end of a part of a strand. -/
inductive Joint where
  /-- The place number `i` of the wires above the row number `row`; for the number of rows, below the
  last one. -/
  | level (row i : Nat)
  /-- The wire number `i` above the piece number `k`. -/
  | input (k i : Nat)
  /-- The wire number `i` below the piece number `k`. -/
  | output (k i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A part of a strand: its ends and its curve, which can have gaps. -/
structure StrandPart where
  /-- The first end. -/
  start : Joint
  /-- The last end. -/
  stop : Joint
  /-- The wire. -/
  wire : Wire
  /-- The curves from the first end to the last one, without the gaps. -/
  curves : List (List Cubic)
  /-- The places between two rows that the strand goes through. -/
  via : List Joint := []
  deriving Repr, Inhabited

/-- The part in the opposite direction. -/
def StrandPart.reverse (p : StrandPart) : StrandPart :=
  { p with start := p.stop, stop := p.start
           curves := (p.curves.map fun zs => (zs.map Cubic.reverse).reverse).reverse
           via := p.via.reverse }

/-- The line from `p` to `q` as a curve. -/
def lineCubic (p q : QPoint) : Cubic := ⟨p, vlerp p q (1 / 3), vlerp p q (2 / 3), q⟩

/-- The curves of two consecutive parts. -/
def joinCurves (xs ys : List (List Cubic)) : List (List Cubic) :=
  match xs.reverse, ys with
  | [], _ => ys
  | _, [] => xs
  | x :: before, y :: after => before.reverse ++ (x ++ y) :: after

/-- The part of the curve from the parameter `s` to the parameter `t` (de Casteljau). -/
def cut (z : Cubic) (s t : Rat) : Cubic :=
  let before := fun (z : Cubic) (t : Rat) =>
    let p := vlerp z.a z.c t
    let q := vlerp z.c z.d t
    let r := vlerp z.d z.b t
    let u := vlerp p q t
    let v := vlerp q r t
    (⟨z.a, p, u, vlerp u v t⟩ : Cubic)
  let head := before z t
  if s = 0 then head else (before head.reverse (1 - s / t)).reverse

/-- Half of the height of a box, in units; a row is one unit high. -/
def boxHalf : Rat := 5 / 16

/-- The radius of a hollow spider. -/
def spiderRadius : Rat := 1 / 9

/-- The abscissa of a spider: that of its single wire below or above, and else the middle. -/
def spiderAt (is os : List Rat) : Rat :=
  match is, os with
  | _, [o] => o
  | [i], _ => i
  | [], [] => 0
  | _, _ => mean (is ++ os)

/-- The parts of the strands inside the piece, where `ins` and `outs` are the abscissas of its wires,
and `i` and `j` the places of its first wires in the lines above and below. -/
def partsOf (p : Placed) (ins outs : List Rat) (i j : Nat) : List StrandPart :=
  let y : Rat := -(p.row : Rat)
  let m := y - 1 / 2
  let above := fun (k : Nat) => Joint.level p.row (i + k)
  let below := fun (k : Nat) => Joint.level (p.row + 1) (j + k)
  let atTop := fun (k : Nat) => ((ins.getD k 0, y) : QPoint)
  let atBottom := fun (k : Nat) => ((outs.getD k 0, y - 1) : QPoint)
  let wireIn := fun (k : Nat) => p.piece.dom.getD k default
  let wireOut := fun (k : Nat) => p.piece.cod.getD k default
  let ends := fun (toIn toOut : QPoint → List Cubic) =>
    ((List.range ins.length).map fun k =>
      (⟨above k, .input p.number k, wireIn k, [toIn (atTop k)], []⟩ : StrandPart)) ++
    (List.range outs.length).map fun k =>
      (⟨below k, .output p.number k, wireOut k, [toOut (atBottom k)], []⟩ : StrandPart)
  match p.piece.kind with
  | .wire => [⟨above 0, below 0, wireIn 0, [[lineCubic (atTop 0) (atBottom 0)]], []⟩]
  | .box _ => ends (fun q => [lineCubic q (q.1, m + boxHalf)]) (fun q => [lineCubic q (q.1, m - boxHalf)])
  | .spider hollow =>
    let x := spiderAt ins outs
    let r := if hollow then spiderRadius else 0
    let leg := fun (q : QPoint) =>
      let s : Rat := if m < q.2 then 1 else -1
      if q.1 = x then [lineCubic q (x, m + s * r)]
      else
        let side : Rat := if q.1 < x then -1 else 1
        [⟨q, (q.1, q.2 - s * (3 / 10)), (x + (q.1 - x) * (9 / 20), m), (x + side * r, m)⟩]
    ends leg leg
  | .cup =>
    let c : QPoint := ((ins.getD 0 0 + ins.getD 1 0) / 2, y)
    let h := (ins.getD 1 0 - ins.getD 0 0) / 2
    [⟨above 0, above 1, wireIn 0, [Cubic.half c (-h, 0) (0, -1 / 2)], []⟩]
  | .cap =>
    let c : QPoint := ((outs.getD 0 0 + outs.getD 1 0) / 2, y - 1)
    let h := (outs.getD 1 0 - outs.getD 0 0) / 2
    [⟨below 0, below 1, wireOut 0, [Cubic.half c (-h, 0) (0, 1 / 2)], []⟩]
  | .cross over =>
    let strand := fun (a b : QPoint) => (⟨a, (a.1, m), (b.1, m), b⟩ : Cubic)
    let whole := fun (z : Cubic) => [[z]]
    let gapped := fun (z : Cubic) => [[cut z 0 (2 / 5)], [cut z (3 / 5) 1]]
    let first := strand (atTop 0) (atBottom 1)
    let second := strand (atTop 1) (atBottom 0)
    [⟨above 0, below 1, wireIn 0, if over = some false then gapped first else whole first, []⟩,
      ⟨above 1, below 0, wireIn 1, if over = some true then gapped second else whole second, []⟩]

/-- The parts of all rows (`partsOf`), for the abscissas `xs` of the columns. -/
def allParts (rows : List (List Placed)) (xs : List Rat) : List StrandPart :=
  rows.flatMap fun r =>
    (r.foldl (init := (([] : List StrandPart), 0, 0)) fun (done, i, j) p =>
      (done ++ partsOf p (p.ins.map (xs.getD · 0)) (p.outs.map (xs.getD · 0)) i j,
        i + p.ins.length, j + p.outs.length)).1

/-- The strand that goes on from `s` through the parts `ps`, and the parts that are left. `n` is the
number of rows. -/
def follow (n : Nat) : Nat → StrandPart → List StrandPart → StrandPart × List StrandPart
  | 0, s, ps => (s, ps)
  | fuel + 1, s, ps =>
    let inside := match s.stop with
      | .level r _ => r ≠ 0 && r ≠ n
      | _ => false
    if !inside then (s, ps)
    else match ps.findIdx? fun p => p.start = s.stop || p.stop = s.stop with
      | none => (s, ps)
      | some k =>
        let p := ps.getD k default
        let p := if p.start = s.stop then p else p.reverse
        let s' := { s with stop := p.stop, via := s.via ++ [s.stop], curves := joinCurves s.curves p.curves }
        follow n fuel s' (ps.eraseIdx k)

/-- All strands of the parts `ps`: first those that begin or end at a boundary or at a piece, and then
the closed ones. -/
def assemble (n : Nat) : Nat → List StrandPart → List StrandPart
  | 0, _ => []
  | fuel + 1, ps =>
    let free := fun (j : Joint) => match j with
      | .level r _ => r = 0 || r = n
      | _ => true
    let k := (ps.findIdx? fun p => free p.start || free p.stop).getD 0
    match ps[k]? with
    | none => []
    | some p =>
      let p := if free p.start then p else if free p.stop then p.reverse else p
      let (s, rest) := follow n ps.length p (ps.eraseIdx k)
      s :: assemble n fuel rest

/-- The parts of all strands with rows `rs` between the wires `A` and `B`, the abscissas of the
columns, and the placed rows. -/
def layout (A : List Wire) (rs : List (List StringPiece)) :
    List StrandPart × List Rat × List (List Placed) × List (List Nat) :=
  let (rows, levels, n) := placeRows 0 rs (List.range A.length) A.length 0
  withReduced (abscissas n rows) fun xs => (allParts rows xs, xs, rows, levels)

/-- The strands of rows. Wires without a row in between are joined directly. -/
def strandsOf (A : List Wire) (rs : List (List StringPiece)) : List StrandPart :=
  let rs := if rs.isEmpty then [straight A] else rs
  let (parts, _) := layout A rs
  assemble rs.length parts.length parts

/-- The strands of the diagram: each with its ends and its curve. -/
def strands {A B : List Wire} (f : StringDiagram A B) : List StrandPart := strandsOf A f.rows

/-! ### Wiring -/

/-- A place where a strand ends. -/
inductive Terminal where
  /-- The wire number `i` of the top, from 0. -/
  | top (i : Nat)
  /-- The wire number `i` of the bottom. -/
  | bottom (i : Nat)
  /-- The wire number `i` above the piece number `k`. -/
  | input (k i : Nat)
  /-- The wire number `i` below the piece number `k`. -/
  | output (k i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The place of the end `j` of a strand of a diagram with `n` rows. -/
def terminal (n : Nat) : Joint → Terminal
  | .level r i => if r = n then .bottom i else .top i
  | .input k i => .input k i
  | .output k i => .output k i

/-- True if the end is the top or the bottom of a diagram with `n` rows, or a piece. -/
def Joint.isEnd (n : Nat) : Joint → Bool
  | .level r _ => r = 0 || r = n
  | _ => true

/-- The ends that the strands of the diagram join, one pair for each strand that is not closed. The
pieces are numbered in the reading order. -/
def wiring {A B : List Wire} (f : StringDiagram A B) : List (Terminal × Terminal) :=
  let n := max 1 f.rows.length
  f.strands.filterMap fun s =>
    if s.start.isEnd n then some (terminal n s.start, terminal n s.stop) else none

/-- The number of closed strands. -/
def loops {A B : List Wire} (f : StringDiagram A B) : Nat :=
  (f.strands.filter fun s => !s.start.isEnd (max 1 f.rows.length)).length

/-- The ends that strands join, for any abscissas `xs` of the columns. -/
def wiringAt (xs : List Rat) (A : List Wire) (rs : List (List StringPiece)) :
    List (Terminal × Terminal) :=
  let n := max 1 rs.length
  let parts := allParts (placeRows 0 (if rs.isEmpty then [straight A] else rs)
    (List.range A.length) A.length 0).1 xs
  (assemble (if rs.isEmpty then [straight A] else rs).length parts.length parts).filterMap fun s =>
    if s.start.isEnd n then some (terminal n s.start, terminal n s.stop) else none

/-- The wiring is that of some abscissas. -/
theorem wiring_eq {A B : List Wire} (f : StringDiagram A B) :
    ∃ xs, f.wiring = wiringAt xs A f.rows :=
  ⟨(layout A (if f.rows.isEmpty then [straight A] else f.rows)).2.1, by
    simp only [wiring, strands, strandsOf, layout, withReduced_eq, wiringAt]⟩

/-- The side `(∩ ⊗ 1) ≫ (1 ⊗ ∪)` of a zig-zag identity joins the top with the bottom, as a straight
wire does. That the two sides are equal is an axiom of a category with duals. -/
theorem zigzag_left (A : String) :
    ((cap A ⊗ .id [(A : Wire)]) ≫ (.id [(A : Wire)] ⊗ cup ⟨A, true⟩)).wiring =
      (id [(A : Wire)]).wiring := by
  obtain ⟨xs, h⟩ := wiring_eq ((cap A ⊗ .id [(A : Wire)]) ≫ (.id [(A : Wire)] ⊗ cup ⟨A, true⟩))
  obtain ⟨ys, h'⟩ := wiring_eq (id [(A : Wire)])
  rw [h, h']
  cbv

/-- The side `(1 ⊗ ∩) ≫ (∪ ⊗ 1)` of a zig-zag identity joins the top with the bottom, as a straight
wire does. -/
theorem zigzag_right (A : String) :
    ((.id [(A : Wire)] ⊗ cap ⟨A, true⟩) ≫ (cup A ⊗ .id [(A : Wire)])).wiring =
      (id [(A : Wire)]).wiring := by
  obtain ⟨xs, h⟩ := wiring_eq ((.id [(A : Wire)] ⊗ cap ⟨A, true⟩) ≫ (cup A ⊗ .id [(A : Wire)]))
  obtain ⟨ys, h'⟩ := wiring_eq (id [(A : Wire)])
  rw [h, h']
  cbv

/-! ### Drawing -/

/-- Which wires of a string diagram have a name in the picture. -/
inductive WireLabels where
  /-- All wires. -/
  | all
  /-- The wires at the top and at the bottom. -/
  | ends
  /-- No wire. -/
  | none
  deriving DecidableEq, Repr, Inhabited

/-- The length of the wires above the first row and below the last one. -/
def lead : Rat := 1 / 4

/-- The path of curves, with straight parts as lines. -/
def strandPath {K : Type} [Scalar K] (zs : List Cubic) : Picture.Path (Coord K) :=
  let isLine := fun (z : Cubic) => z.a.1 = z.b.1 && z.c.1 = z.a.1 && z.d.1 = z.a.1
  -- a vertical line that a vertical line follows is one line
  let merged := zs.foldr (init := ([] : List Cubic)) fun z acc => match acc with
    | w :: rest => if isLine z && isLine w then lineCubic z.a w.b :: rest else z :: acc
    | [] => [z]
  withReduced merged fun zs => match zs with
    | [] => .segs []
    | z :: _ => .segs (.move (pt z.a) :: zs.map fun z =>
        if isLine z then .line (pt z.b) else .cubic (pt z.c) (pt z.d) (pt z.b))

/-- The drawing of rows from `A` to `B`, with the left side at the abscissa 0, and its width. -/
def drawRows {K : Type} [Scalar K] (A B : List Wire) (rs : List (List StringPiece))
    (labels : WireLabels) (directed : Bool) (accents : List (String × Nat)) :
    List (Elem K) × Rat :=
  let rs := if rs.isEmpty then [straight A] else rs
  let n := rs.length
  let (parts, xs, rows, levels) := layout A rs
  let color := fun (w : Wire) (e : Elem K) => match accents.lookup w.name with
    | some k => e.accent k
    | none => e
  let x := fun (c : Nat) => xs.getD c 0
  let pointOf := fun (j : Joint) => match j with
    | .level r i => some ((x ((levels.getD r []).getD i 0), -(r : Rat)) : QPoint)
    | _ => none
  -- the lines above the first row and below the last one
  let boundary := fun (r : Nat) (ws : List Wire) (d : Rat) =>
    ws.zipIdx.filterMap fun (w, i) => (pointOf (.level r i)).map fun p =>
      (w, p, ((p.1, p.2 + d) : QPoint))
  let tops := boundary 0 A lead
  let bottoms := boundary n B (-lead)
  let whole := assemble n parts.length parts
  let lines : List (Elem K) := whole.flatMap fun s =>
    -- a strand that begins or ends at the boundary goes on to the end of the wire
    let first := match s.start, pointOf s.start with
      | .level r _, some p => if r = 0 then [[lineCubic (p.1, p.2 + lead) p]]
          else if r = n then [[lineCubic (p.1, p.2 - lead) p]] else []
      | _, _ => []
    let last := match s.stop, pointOf s.stop with
      | .level r _, some p => if !s.start.isEnd n then [] else
          if r = 0 then [[lineCubic p (p.1, p.2 + lead)]]
          else if r = n then [[lineCubic p (p.1, p.2 - lead)]] else []
      | _, _ => []
    (joinCurves (joinCurves first s.curves) last).map fun zs =>
      color s.wire (draw (strandPath zs))
  let shapes : List (Elem K) := rows.flatten.flatMap fun p =>
    let m : Rat := -(p.row : Rat) - 1 / 2
    let ps := p.columns.map x
    let (a, b) := (ps.foldl min (ps.headD 0), ps.foldl max (ps.headD 0))
    match p.piece.kind with
    | .box name =>
      let h := (p.overhang : Rat) / 8
      let least := (nameWidth name + 4 : Rat) / 16
      let c := (a + b) / 2
      let half := max ((b - a) / 2 + min h (3 / 8)) least
      withReduced (((c - half, m - boxHalf), (c + half, m + boxHalf), (c, m)) :
          QPoint × QPoint × QPoint) fun (lo, hi, c) =>
        [rect (pt lo) (pt hi), node "" s!"${name}$" |>.pos (pt c)]
    | .spider hollow =>
      withReduced (spiderAt (p.ins.map x) (p.outs.map x), m) fun (c : QPoint) =>
        if hollow then [circle (pt c) (pt (c.1 + spiderRadius, c.2))] else [dot (pt c)]
    | _ => []
  let wireAt := fun (j : Joint) => match j with
    | .level r i => (if r = n then B else (rows.getD r []).flatMap (·.piece.dom)).getD i default
    | _ => default
  -- one place of each strand: the middle one between two rows, or an end at the boundary
  let middle := fun (s : StrandPart) =>
    let inner := if s.start.isEnd n then s.via else s.start :: s.via
    if inner.isEmpty then [s.start, s.stop].find? fun j => (pointOf j).isSome
    else inner[inner.length / 2]?
  let marks : List (Elem K) := if !directed then [] else whole.filterMap fun s => do
    let j ← middle s
    let p ← pointOf j
    let w := wireAt j
    let d : Rat := if w.dual then 3 / 40 else -3 / 40
    some (withReduced ([(p.1 - 1 / 10, p.2 - d), (p.1, p.2 + d), (p.1 + 1 / 10, p.2 - d)] :
      List QPoint) fun cs => color w (polyline (cs.map pt)))
  let names : List (Elem K) :=
    let text := fun (w : Wire) (p : QPoint) =>
      if w.tex.isEmpty then none else some (withReduced p fun p =>
        (node "" s!"${w.tex}$" : Elem K).pos (pt p))
    let ends := (tops.filterMap fun (w, _, q) => text w (q.1, q.2 + 1 / 5)) ++
      bottoms.filterMap fun (w, _, q) => text w (q.1, q.2 - 1 / 5)
    -- a strand that does not reach the top or the bottom
    let inner := (whole.filter fun s => (pointOf s.start).isNone && (pointOf s.stop).isNone ||
        !s.start.isEnd n).filterMap fun s => do
      let j ← middle s
      let p ← pointOf j
      let w := wireAt j
      text w (p.1 + 3 / 20 + (nameWidth w.tex : Rat) / 32, p.2)
    match labels with
    | .all => ends ++ inner
    | .ends => ends
    | .none => []
  let right := (rows.flatten.map fun p =>
    (p.columns.map x).foldl max 0 + (p.overhang : Rat) / 8).foldl max 0
  (lines ++ shapes ++ marks ++ names, right)

/-- The string diagram as an element of a picture. A row is one unit high, and the first line is at
the ordinate 0.

* `labels` says which wires have a name.
* `directed` marks each wire with an arrow: down for an object, and up for a dual.
* `accents` gives colors to the wires by their names: `[("A", 0), ("B", 1)]`. -/
def draw {K : Type} [Scalar K] {A B : List Wire} (f : StringDiagram A B)
    (labels : WireLabels := .all) (directed : Bool := false) (accents : List (String × Nat) := []) :
    Elem K :=
  .scope {} (drawRows A B f.rows labels directed accents).1

/-- Diagrams with the same wires at the top and at the bottom, beside each other with the sign `sign`
between them. That they are equal in some category is not claimed. -/
def equation {K : Type} [Scalar K] {A B : List Wire} (sides : List (StringDiagram A B))
    (sign : String := "=") (labels : WireLabels := .all) (directed : Bool := false)
    (accents : List (String × Nat) := []) : Elem K :=
  let n := (sides.map fun f => max 1 f.rows.length).foldl max 1
  let (es, _) := sides.foldl (init := (([] : List (Elem K)), (0 : Rat))) fun (done, x) f =>
    let (body, w) := drawRows A B (pad n A B f.rows) labels directed accents
    let first := done.isEmpty
    let x := if first then x else x + 3 / 2
    withReduced (((x, 0), (x - 3 / 4 - 1 / 8, -(n : Rat) / 2), x + w) : QPoint × QPoint × Rat)
      fun (o, c, next) =>
        let e : Elem K := .scope { xform := ⟨[.shift (Scalar.ofRat o.1, Scalar.ofRat o.2)]⟩ } body
        (done ++ (if first then [e] else [node "" s!"${sign}$" |>.pos (pt c), e]), next)
  .scope {} es

end StringDiagram

end PILean.Algebra
