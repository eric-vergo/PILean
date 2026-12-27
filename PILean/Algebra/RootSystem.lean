/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Basic
import PILean.Algebra.Cartan
import PILean.Picture.Build

/-!
# Root systems of rank 2

A `Rank2 K` has two simple roots `α₁` and `α₂` in the plane over the field `K`, and the Cartan
numbers between them. The other roots are computed: `Rank2.coeffs` closes the simple roots under the
two simple reflections, in whole numbers. `Rank2.IsRootSystem` decides the axioms of a root system
for the vectors that are drawn. The tests of the library evaluate it for `Rank2.A1A1`, `Rank2.A2`,
`Rank2.B2`, `Rank2.C2`, `Rank2.BC2` and `Rank2.G2`.

```
Rank2.G2.draw
Rank2.B2.draw (labels := .positive) (weights := true)
```

The roots, the fundamental weights, the lines of the reflections and the corners of the chamber are
exact points: in ℚ for A₁ × A₁, B₂, C₂ and BC₂, and in ℚ(√3) for A₂ and G₂. The size of the chamber
and the length of the lines are choices of the drawing: a chamber has no end.

## Main definitions

* `Rank2`: a system of rank 2, and the systems with their usual names.
* `Rank2.coeffs`, `Rank2.positive`, `Rank2.roots`: the roots.
* `Rank2.swap`: the system with its simple roots in the opposite order.
* `Rank2.fundamental`, `Rank2.ofWeight`, `Rank2.orbit`, `Rank2.orbitPoints`: the weights and the
  Weyl group.
* `Rank2.IsRootSystem`: the axioms, as a decidable property.
* `Rank2.chamber`, `Rank2.walls`: the dominant chamber and the lines of the reflections.
* `Rank2.rootLabels`: the labels with their places, off each other and off the arrows, each one
  nearest to its own arrow.
* `Rank2.arrows`, `Rank2.draw`: the arrows of the picture, and the picture.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Exact PILean.Topology

/-- A root system of rank 2 with its simple roots in the plane over `K`. -/
structure Rank2 (K : Type) where
  /-- The Cartan number `⟨α₁, α₂^∨⟩`. -/
  a₁₂ : Int
  /-- The Cartan number `⟨α₂, α₁^∨⟩`. -/
  a₂₁ : Int
  /-- The simple root `α₁`. -/
  α₁ : K × K
  /-- The simple root `α₂`. -/
  α₂ : K × K
  /-- True for the system that has the double of each short root too: BC₂. -/
  doubled : Bool := false
  deriving DecidableEq, Repr

namespace Rank2

section Systems

variable {K : Type} [Scalar K]

/-- The point with rational coordinates. -/
def rat (x y : Rat) : K × K := (Scalar.ofRat x, Scalar.ofRat y)

/-- The system A₁ × A₁: two orthogonal roots. -/
def A1A1 : Rank2 K := ⟨0, 0, rat 1 0, rat 0 1, false⟩

/-- The system B₂: the simple root `α₂` is short. -/
def B2 : Rank2 K := ⟨-2, -1, rat 1 (-1), rat 0 1, false⟩

/-- The system C₂: the simple root `α₂` is long. -/
def C2 : Rank2 K := ⟨-1, -2, rat 1 (-1), rat 0 2, false⟩

/-- The system BC₂, which is not reduced: B₂ with the doubles of the short roots. -/
def BC2 : Rank2 K := { (B2 : Rank2 K) with doubled := true }

/-- The system A₂, over ℚ(√3). -/
def A2 : Rank2 (QSqrt 3) := ⟨-1, -1, (1, 0), (⟨-1 / 2, 0⟩, ⟨0, 1 / 2⟩), false⟩

/-- The system G₂, over ℚ(√3): the simple root `α₁` is long, as in `Dynkin.G`. -/
def G2 : Rank2 (QSqrt 3) := ⟨-3, -1, (⟨-3 / 2, 0⟩, ⟨0, 1 / 2⟩), (1, 0), false⟩

end Systems

section Roots

variable {K : Type}

/-- The same system with its two simple roots in the opposite order. `G2.swap` has the short simple
root first, as in Bourbaki. -/
def swap (R : Rank2 K) : Rank2 K := { R with a₁₂ := R.a₂₁, a₂₁ := R.a₁₂, α₁ := R.α₂, α₂ := R.α₁ }

/-- The Cartan matrix. -/
def cartan (R : Rank2 K) : Cartan := ⟨[[2, R.a₁₂], [R.a₂₁, 2]]⟩

/-- The first simple reflection of `m α₁ + n α₂`. -/
def reflect₁ (R : Rank2 K) (r : Int × Int) : Int × Int := (-r.1 - R.a₂₁ * r.2, r.2)

/-- The second simple reflection of `m α₁ + n α₂`. -/
def reflect₂ (R : Rank2 K) (r : Int × Int) : Int × Int := (r.1, -r.2 - R.a₁₂ * r.1)

/-- The list with the images of its members under the two reflections, `fuel` times or until nothing
is new. -/
def close (R : Rank2 K) : Nat → List (Int × Int) → List (Int × Int)
  | 0, rs => rs
  | fuel + 1, rs =>
    let new := (rs.flatMap fun r => [R.reflect₁ r, R.reflect₂ r]).eraseDups.filter (!rs.contains ·)
    if new.isEmpty then rs else close R fuel (rs ++ new)

/-- True if the root `r` is a short root of a system with two lengths. -/
def isShort (R : Rank2 K) (r : Int × Int) : Bool :=
  let d₁ := max 1 R.a₁₂.natAbs
  let d₂ := max 1 R.a₂₁.natAbs
  -- half the square of the length, for the lengths `2 d₁` and `2 d₂` of the simple roots
  d₁ != d₂ && r.1 * r.1 * d₁ + r.2 * r.2 * d₂ + r.1 * r.2 * (R.a₁₂ * d₂) == min d₁ d₂

/-- The roots `m α₁ + n α₂`, as pairs `(m, n)`: the simple roots first. The images of the simple
roots under the reflections are all the roots of a reduced system; six rounds suffice in rank 2. -/
def coeffs (R : Rank2 K) : List (Int × Int) :=
  let rs := R.close 6 [(1, 0), (0, 1)]
  if R.doubled then rs ++ (rs.filter R.isShort).map fun r => (2 * r.1, 2 * r.2) else rs

/-- The positive roots, as `coeffs` gives them. -/
def positive (R : Rank2 K) : List (Int × Int) := R.coeffs.filter fun r => 0 ≤ r.1 && 0 ≤ r.2

/-- The determinant of the Cartan matrix. -/
def det (R : Rank2 K) : Int := 4 - R.a₁₂ * R.a₂₁

/-- The first simple reflection of the weight `x ω₁ + y ω₂`. -/
def weylStep₁ (R : Rank2 K) (w : Int × Int) : Int × Int := (-w.1, w.2 - w.1 * R.a₁₂)

/-- The second simple reflection of the weight `x ω₁ + y ω₂`. -/
def weylStep₂ (R : Rank2 K) (w : Int × Int) : Int × Int := (w.1 - w.2 * R.a₂₁, -w.2)

/-- The image of the weight `w` under the alternating word `s₁ s₂ s₁ …` of `n` reflections if
`first` is true, and else under `s₂ s₁ s₂ …`; the last reflection of the word acts first. -/
def word (R : Rank2 K) : Nat → Bool → Int × Int → Int × Int
  | 0, _, w => w
  | n + 1, first, w =>
    let v := word R n (!first) w
    if first then R.weylStep₁ v else R.weylStep₂ v

/-- The number of roots of the reduced system: the order of the Weyl group. -/
def order (R : Rank2 K) : Nat := (R.close 6 [(1, 0), (0, 1)]).length

/-- The orbit of a dominant weight `x ω₁ + y ω₂` under the Weyl group, once round the origin. A
weight on a wall is in the list once. -/
def orbit (R : Rank2 K) (w : Int × Int) : List (Int × Int) :=
  ((List.range R.order).map fun n => R.word n true w).eraseDups

variable [Scalar K]

/-- The vector `m α₁ + n α₂`. -/
def ofRoot (R : Rank2 K) (r : Int × Int) : K × K :=
  vadd (vsmul (Scalar.ofRat r.1) R.α₁) (vsmul (Scalar.ofRat r.2) R.α₂)

/-- The roots as vectors. -/
def roots (R : Rank2 K) : List (K × K) := R.coeffs.map R.ofRoot

/-- The arrows of the drawing: the coefficients of each root, and the two ends of its arrow. An
arrow begins at the origin, or, for the double of another root, at the end of this root. -/
def arrows (R : Rank2 K) : List ((Int × Int) × (K × K) × (K × K)) :=
  let half := fun (r : Int × Int) => (r.1 / 2, r.2 / 2)
  let double := fun (r : Int × Int) => r.1 % 2 = 0 && r.2 % 2 = 0 && R.coeffs.contains (half r)
  R.coeffs.map fun r => (r, if double r then R.ofRoot (half r) else origin, R.ofRoot r)

/-- The fundamental weights `ω₁` and `ω₂`: `⟨ωᵢ, αⱼ^∨⟩` is 1 for `i = j` and else 0. -/
def fundamental (R : Rank2 K) : (K × K) × (K × K) :=
  let c := fun (m n : Int) => vadd (vsmul (Scalar.ofRat ((m : Rat) / R.det)) R.α₁)
    (vsmul (Scalar.ofRat ((n : Rat) / R.det)) R.α₂)
  (c 2 (-R.a₁₂), c (-R.a₂₁) 2)

/-- The vector `x ω₁ + y ω₂`, for rational `x` and `y`. -/
def ofWeight (R : Rank2 K) (w : Rat × Rat) : K × K :=
  let (ω₁, ω₂) := R.fundamental
  vadd (vsmul (Scalar.ofRat w.1) ω₁) (vsmul (Scalar.ofRat w.2) ω₂)

/-- The orbit of the weight `x ω₁ + y ω₂` under the Weyl group, as vectors. -/
def orbitPoints (R : Rank2 K) (w : Int × Int) : List (K × K) :=
  (R.orbit w).map fun v => R.ofWeight ((v.1 : Rat), (v.2 : Rat))

/-- The axioms of a root system, for the vectors that are drawn: they are not zero and different;
for each two of them, `2 (s, r) / (r, r)` is a whole number and the reflection of `s` in the line
orthogonal to `r` is a root. The simple roots are a base with the Cartan numbers of the system: they
are independent, and each root has two coefficients that are both not negative or both not
positive. -/
def IsRootSystem (R : Rank2 K) : Prop :=
  (vcross R.α₁ R.α₂ |> Scalar.isZero) = false ∧
  (R.coeffs.Nodup ∧ ∀ r ∈ R.coeffs, (0 ≤ r.1 ∧ 0 ≤ r.2) ∨ (r.1 ≤ 0 ∧ r.2 ≤ 0)) ∧
  (∀ r ∈ R.roots, ∀ s ∈ R.roots, ∃ k ∈ [(0 : Int), 1, -1, 2, -2, 3, -3, 4, -4],
    keq (Scalar.ofRat 2 * vdot s r) (Scalar.ofRat k * vdot r r) = true ∧
      R.roots.any (veq (vsub s (vsmul (Scalar.ofRat k) r))) = true) ∧
  keq (Scalar.ofRat 2 * vdot R.α₁ R.α₂) (Scalar.ofRat R.a₁₂ * vdot R.α₂ R.α₂) = true ∧
  keq (Scalar.ofRat 2 * vdot R.α₁ R.α₂) (Scalar.ofRat R.a₂₁ * vdot R.α₁ R.α₁) = true

instance (R : Rank2 K) : Decidable R.IsRootSystem :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

end Roots

/-! ### The drawing -/

/-- Which roots of a drawing have a label. -/
inductive RootLabels where
  /-- The two simple roots. -/
  | simple
  /-- The positive roots. -/
  | positive
  /-- All roots. -/
  | all
  /-- No root. -/
  | none
  deriving DecidableEq, Repr, Inhabited

/-- True if the formula has a plus sign or a minus sign outside of all brackets, as
`\varepsilon_1 - \varepsilon_2` has. A sign that is an exponent or an index, as in `\alpha^+`, does
not count. -/
def isSum (x : String) : Bool :=
  let step := fun (st : Nat × Bool × Bool) (c : Char) =>
    let (depth, script, found) := st
    if c = '{' || c = '(' || c = '[' then (depth + 1, false, found)
    else if c = '}' || c = ')' || c = ']' then (depth - 1, false, found)
    else (depth, c = '^' || c = '_',
      found || (depth = 0 && !script && (c = '+' || c = '-' || c = '−')))
  (x.toList.foldl step (0, false, false)).2.2

/-- True if the formula begins with a number, as `2\varepsilon_2` and `\frac{1}{2}\beta` do. -/
def isMultiple (x : String) : Bool :=
  let cs := x.toList.dropWhile (· = ' ')
  (cs.headD ' ').isDigit || ["\\frac", "\\tfrac", "\\dfrac"].any fun f => f.toList.isPrefixOf cs

/-- The formula after a minus sign: a sum is in parentheses. -/
def signed (x : String) : String := if isSum x then "(" ++ x ++ ")" else x

/-- The formula after a number: a sum, and a formula that begins with a number, are in
parentheses. -/
def factor (x : String) : String := if isSum x || isMultiple x then "(" ++ x ++ ")" else x

/-- The root `m α₁ + n α₂` as a formula, without dollar signs: `3\alpha_1 + 2\alpha_2`, with the
names `a` and `b` of the simple roots. A name can be a sum: it is in parentheses after a number and
after a minus sign, as in `2(\varepsilon_1 - \varepsilon_2) + 2\varepsilon_2`. The parentheses do
not see a sum that is written without a plus sign or a minus sign, for example with a macro; write
such a name with its own parentheses. -/
def rootName (a b : String) (r : Int × Int) : String :=
  let term := fun (k : Int) (x : String) =>
    if k = 1 then x else if k = -1 then s!"-{signed x}" else s!"{k}{factor x}"
  if r.2 = 0 then term r.1 a
  else if r.1 = 0 then term r.2 b
  else if r.2 = -1 then s!"{term r.1 a} - {signed b}"
  else if r.2 < 0 then s!"{term r.1 a} - {term (-r.2) b}"
  else s!"{term r.1 a} + {term r.2 b}"

section Draw

variable {K : Type} [Scalar K]

/-- The greatest square of the length of a root. -/
def longSq (R : Rank2 K) : K :=
  let a := vnormSq R.α₁
  let b := vnormSq R.α₂
  let m := if klt a b then b else a
  if R.doubled then
    let s := Scalar.ofRat 4 * (if klt a b then a else b)
    if klt m s then s else m
  else m

/-- The factor of `ω₁ + ω₂` for the outer corner of the chamber: the first of 1, 9/8, 5/4, … for
which its two walls are longer than 13/10 of a longest root. -/
def reach (R : Rank2 K) : Rat :=
  let (ω₁, ω₂) := R.fundamental
  let m := vadd ω₁ ω₂
  let far := Scalar.ofRat (169 / 100) * R.longSq
  let long := fun (t : Rat) (w : K × K) =>
    klt (far * vnormSq w) (Scalar.ofRat (t * t) * (vdot m w * vdot m w))
  (((List.range 33).map fun (i : Nat) => 1 + (i : Rat) / 8).find? fun t =>
    long t ω₁ && long t ω₂).getD 5

/-- The corners of the drawn part of the dominant chamber, with the size `t`: the origin, the foot
on the ray of `ω₁` of the perpendicular from `t (ω₁ + ω₂)`, this point, and the foot on the ray of
`ω₂`. The chamber itself has no end. -/
def chamber (R : Rank2 K) (t : Rat) : List (K × K) :=
  let (ω₁, ω₂) := R.fundamental
  let m := vsmul (Scalar.ofRat t) (vadd ω₁ ω₂)
  let foot := fun (w : K × K) => vsmul (vdot m w / vnormSq w) w
  [origin, foot ω₁, m, foot ω₂]

/-- The reflection of the point `p` in the line orthogonal to `r`. -/
def mirrored (r p : K × K) : K × K :=
  vsub p (vsmul (Scalar.ofRat 2 * vdot p r / vnormSq r) r)

/-- One end of each line of reflection, where the images of the drawn chamber end; the other end is
the opposite point. -/
def walls (R : Rank2 K) (t : Rat) : List (K × K) :=
  match R.chamber t with
  | [_, p, _, q] =>
    let go := fun (n : Nat) => (List.range n).foldl (init := ([p, q], p, q))
      fun (ws, a, b) _ =>
        -- the next line is the image of the line of `a` in the line of `b`
        let c := vsub (vsmul (Scalar.ofRat 2 * vdot a b / vnormSq b) b) a
        (ws ++ [c], b, c)
    (go (R.order / 2 - 2)).1
  | _ => []

/-- The first of 1/16, 2/16, … whose product with the length of `v` is at least `d`: near `d / |v|`.
-/
def share (v : K × K) (d : Rat) : Rat :=
  let n := vnormSq v
  (((List.range 48).map fun (i : Nat) => ((i : Rat) + 1) / 16).find? fun t =>
    !klt (Scalar.ofRat (t * t) * n) (Scalar.ofRat (d * d))).getD 3

/-- What a drawing writes at a vector: a formula without its dollar signs, about its box, and true
for the smaller text of a fundamental weight. -/
structure RootLabel (K : Type) where
  /-- The formula. -/
  text : String
  /-- About its box. -/
  box : TextBox K
  /-- True for a fundamental weight. -/
  weight : Bool := false
  deriving DecidableEq, Repr

instance [Reduce K] : Reduce (RootLabel K) where
  reduce l f := match l with
    | ⟨text, box, weight⟩ => withReduced (box, weight) fun (box, weight) => f ⟨text, box, weight⟩
  reduce_eq l f := by simp

/-- The roots that have a label. -/
def labelled (R : Rank2 K) : RootLabels → List (Int × Int)
  | .simple => [(1, 0), (0, 1)]
  | .positive => R.positive
  | .all => R.coeffs
  | .none => []

/-- True if the direction of the point `c` is nearer to that of the root `v` than to that of each
root of another direction: a reader takes a label with the center `c` for the label of `v`. -/
def isNearest (R : Rank2 K) (v c : K × K) : Bool :=
  let d := vdot c v
  Scalar.pos d && R.roots.all fun w =>
    let e := vdot c w
    (Scalar.isZero (vcross v w) && Scalar.pos (vdot v w)) || !Scalar.pos e ||
      klt (e * e * vnormSq v) (d * d * vnormSq w)

/-- The labels of the drawing (`Rank2.draw`) with their places. Each label takes the first one of
its places that is off the labels before it, off the arrows and the dots, and, if there is one, off
the lines of the reflections with the ends `ends` and off the edge of the chamber with the corners
`corners`. The label of a root is nearer to its arrow than to the others (`Rank2.isNearest`) if a
place allows it. The places are:

* for a root that is the longest one in its direction, beyond its arrow, then beside its end, and
  then farther beyond it, past the end of a line that goes on from the arrow
* for another root, beside its arrow
* for a fundamental weight, beside its dot, first inside the chamber. A place that is nearer to the
  end of an arrow than to the dot is taken only if there is no other.

The weights come first, and then the shorter roots, which have less room. -/
def rootLabels (R : Rank2 K) (labels : RootLabels) (weights : Bool) (names : String × String)
    (ends : List (K × K)) (corners : List (K × K) := []) : List (RootLabel K) :=
  let vs := R.roots
  let (ω₁, ω₂) := R.fundamental
  let dots : List (TextBox K) := if weights then [⟨ω₁, (1 / 20, 1 / 20)⟩, ⟨ω₂, (1 / 20, 1 / 20)⟩]
    else []
  let rays := ends.flatMap fun p => [p, vneg p]
  let edges := corners.zip (corners.drop 1 ++ corners.take 1)
  let along := fun (v : K × K) (t : Rat) => vsmul (Scalar.ofRat t) v
  -- the place beside the point `t v`, on the side of the normal vector `u` of `v`
  let beside := fun (half : Rat × Rat) (v u : K × K) (t : Rat) =>
    vadd (along v t) (vadd (TextBox.support u half) (along u (share v (1 / 10))))
  let place := fun (done : List (RootLabel K)) (text : String) (weight : Bool) (v : K × K)
      (half : Rat × Rat) (at_ : List (K × K)) =>
    let own := fun (c : K × K) => if weight then
        vs.all fun r => veq r v || klt (vnormSq (vsub c v)) (vnormSq (vsub c r))
      else R.isNearest v c
    let clear := fun (c : K × K) =>
      let b : TextBox K := ⟨c, half⟩
      !(done.any fun l => l.box.meets b (1 / 24)) && !(dots.any (·.meets b)) &&
        !(vs.any fun w => b.onSegment origin w (1 / 16))
    let offLines := fun (c : K × K) =>
      let b : TextBox K := ⟨c, half⟩
      !(rays.any fun p => b.onSegment origin p (1 / 32)) &&
        !(edges.any fun (p, q) => b.onSegment p q (1 / 32))
    let c := ((at_.find? fun c => own c && clear c && offLines c).orElse fun _ =>
      (at_.find? fun c => clear c && offLines c).orElse fun _ => at_.find? clear).getD (at_.headD v)
    done ++ [{ text, weight, box := ⟨c, half⟩ }]
  let named := if !weights then []
    else [(ω₁, ω₂, "\\omega_1"), (ω₂, ω₁, "\\omega_2")].foldl (init := []) fun done (w, o, text) =>
      let half := textHalf text (4 / 5)
      let u := if Scalar.pos (vcross w o) then vperp w else vneg (vperp w)
      -- beyond the dot there is more room, but there the label of a root with this end is
      let ts : List Rat := (if vs.any (veq w) then [] else [1 + share w (1 / 4)]) ++
        [1, 15 / 16, 7 / 8, 3 / 4, 5 / 8, 1 + share w (1 / 2), 9 / 8, 5 / 4]
      place done text true w half
        (ts.map (beside half w u) ++ ts.map (beside half w (vneg u)))
  let (short, long) := (R.labelled labels).partition fun r =>
    klt (vnormSq (R.ofRoot r)) R.longSq
  (short ++ long).foldl (init := named) fun done r =>
    let v := R.ofRoot r
    let text := rootName names.1 names.2 r
    let half := textHalf text
    let longest := !(vs.any fun w => Scalar.isZero (vcross v w) && Scalar.pos (vdot v w) &&
      klt (vnormSq v) (vnormSq w))
    let gap : Rat := if dots.any fun d => veq d.center v then 1 / 6 else 1 / 10
    let start := vadd (vadd v (TextBox.support v half)) (along v (share v gap))
    let beyond := (List.range 20).map fun (i : Nat) =>
      vadd start (along v (share v (((i : Rat) + 1) / 8)))
    let u := if Scalar.pos (vcross v (vneg R.α₁)) then vperp v else vneg (vperp v)
    let aside := [(1 : Rat), 7 / 8, 3 / 4, 5 / 4, 5 / 8, 3 / 2].flatMap fun t =>
      [beside half v u t, beside half v (vneg u) t]
    place done text false v half (if longest then start :: aside.take 6 ++ beyond ++ aside
      else aside)

/-- The two parts of the line of reflection through the end `p` that are drawn. A part starts at the
origin, or at the end of the longest root on it, or beyond the last label on it. A part that would
be short is left out. -/
def wallParts (R : Rank2 K) (labels : List (RootLabel K)) (p : K × K) :
    List ((K × K) × (K × K)) :=
  [p, vneg p].filterMap fun q =>
    let n := vnormSq q
    let later := fun (a b : K) => if klt a b then b else a
    -- the parts of `q` that the longest root and the labels on the line reach
    let root := R.roots.foldl (init := (Scalar.ofRat 0 : K)) fun t v =>
      if Scalar.isZero (vcross v q) then later t (vdot v q / n) else t
    let start := labels.foldl (init := root) fun t l =>
      if l.box.onSegment origin q (1 / 32) then
        later t (vdot (vadd l.box.center (TextBox.support q l.box.half)) q / n +
          Scalar.ofRat (share q (1 / 20)))
      else t
    if klt (Scalar.ofRat (5 / 4) * start * start) (Scalar.ofRat 1) then some (vsmul start q, q)
    else none

/-- The root system as an element of a picture: an arrow from the origin to each root, the lines of
the reflections, and the dominant chamber. In BC₂ a root `r` is on the arrow of the root `2 r`, and
then the arrow of `2 r` is drawn from the end of `r` on.

Data that are no root system (`Rank2.IsRootSystem`), such as a simple root with a wrong length, make
a problem of the picture, as a matrix that is not a Cartan matrix does in `Cartan.draw`.

* `labels` says which roots have a label, and `names` are the names of the two simple roots. A name
  can be a sum, such as `\varepsilon_1 - \varepsilon_2` (`Rank2.rootName`).
* `chamber` and `walls` are true for the tinted dominant chamber and for the lines.
* `weights` adds the fundamental weights as dots with labels.
* `size` is the factor of `ω₁ + ω₂` for the outer corner of the chamber (`Rank2.chamber`).

The names need about 34 points for one unit: write `unit := some 34` in the picture, above all for
long names and for several systems in one picture. -/
def draw [Reduce K] (R : Rank2 K) (labels : RootLabels := .simple) (chamber walls : Bool := true)
    (weights : Bool := false) (names : String × String := ("\\alpha_1", "\\alpha_2"))
    (size : Option Rat := none) : Elem K :=
  if ¬ R.IsRootSystem then
    refusal "the roots of a system of rank 2 that does not have the axioms of a root system"
  else
  withReduced (size.getD R.reach) fun t =>
  withReduced R.arrows fun roots =>
  withReduced (if walls then R.walls t else []) fun ends =>
  withReduced (if chamber then R.chamber t else []) fun corners =>
  withReduced (R.rootLabels labels weights names ends corners) fun marked =>
  withReduced (ends.flatMap (R.wallParts marked)) fun parts =>
  withReduced (if weights then [R.fundamental.1, R.fundamental.2] else []) fun dots =>
  let region : List (Elem K) := if chamber then
      [fill (.segs (match corners.map Coord.pt with
        | p :: ps => .move p :: ps.map .line
        | [] => []))]
    else []
  let simple := [(1, 0), (0, 1)]
  let lines : List (Elem K) := parts.map fun (p, q) =>
    (segment (.pt p) (.pt q)).faint.dashed
  let arrows : List (Elem K) := roots.map fun (r, u, v) =>
    let e := arrow (.pt u) (.pt v)
    if simple.contains r then e.thick else e
  let texts : List (Elem K) := marked.map fun l =>
    let e : Elem K := node "" s!"${l.text}$" |>.pos (.pt l.box.center)
    if l.weight then e.textSize 8 else e
  let dots : List (Elem K) := dots.map fun w => dot (.pt w) |>.accent 1
  .scope {} (region ++ lines ++ arrows ++ dots ++ texts)

end Draw

end Rank2

end PILean.Algebra
