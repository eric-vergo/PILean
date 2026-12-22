/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Cartan
import PILean.Picture.Build

/-!
# Root systems of rank 2

A `Rank2 K` has two simple roots `α₁` and `α₂` in the plane over the field `K`, and the Cartan
numbers between them. The other roots are computed: `Rank2.coeffs` closes the simple roots under the
two simple reflections, in whole numbers. `Rank2.IsRootSystem` decides the axioms of a root system
for the vectors that are drawn. The systems of `Rank2.A1A1`, `Rank2.A2`, `Rank2.B2`, `Rank2.C2`,
`Rank2.BC2` and `Rank2.G2` have them (`Rank2.isRootSystem_A2`, …).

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
* `Rank2.fundamental`, `Rank2.ofWeight`, `Rank2.orbit`: the weights and the Weyl group.
* `Rank2.IsRootSystem`: the axioms, as a decidable property.
* `Rank2.chamber`, `Rank2.walls`: the dominant chamber and the lines of the reflections.
* `Rank2.draw`: the picture.

## Main results

* `Rank2.isRootSystem_A1A1`, …, `Rank2.isRootSystem_G2`: the six systems are root systems, and the
  simple roots are a base.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Exact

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

/-- The fundamental weights `ω₁` and `ω₂`: `⟨ωᵢ, αⱼ^∨⟩` is 1 for `i = j` and else 0. -/
def fundamental (R : Rank2 K) : (K × K) × (K × K) :=
  let c := fun (m n : Int) => vadd (vsmul (Scalar.ofRat ((m : Rat) / R.det)) R.α₁)
    (vsmul (Scalar.ofRat ((n : Rat) / R.det)) R.α₂)
  (c 2 (-R.a₁₂), c (-R.a₂₁) 2)

/-- The vector `x ω₁ + y ω₂`, for rational `x` and `y`. -/
def ofWeight (R : Rank2 K) (w : Rat × Rat) : K × K :=
  let (ω₁, ω₂) := R.fundamental
  vadd (vsmul (Scalar.ofRat w.1) ω₁) (vsmul (Scalar.ofRat w.2) ω₂)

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

/-- A₁ × A₁ is a root system. -/
theorem isRootSystem_A1A1 : (A1A1 : Rank2 Rat).IsRootSystem := by decide +kernel
/-- A₂ is a root system. -/
theorem isRootSystem_A2 : A2.IsRootSystem := by decide +kernel
/-- B₂ is a root system. -/
theorem isRootSystem_B2 : (B2 : Rank2 Rat).IsRootSystem := by decide +kernel
/-- C₂ is a root system. -/
theorem isRootSystem_C2 : (C2 : Rank2 Rat).IsRootSystem := by decide +kernel
/-- BC₂ is a root system. -/
theorem isRootSystem_BC2 : (BC2 : Rank2 Rat).IsRootSystem := by decide +kernel
/-- G₂ is a root system. -/
theorem isRootSystem_G2 : G2.IsRootSystem := by decide +kernel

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

/-- The root `m α₁ + n α₂` as a formula: `$3\alpha_1 + 2\alpha_2$`, with the names `a` and `b` of
the simple roots. -/
def rootTex (a b : String) (r : Int × Int) : String :=
  let term := fun (k : Int) (x : String) =>
    if k = 1 then x else if k = -1 then s!"-{x}" else s!"{k}{x}"
  if r.2 = 0 then s!"${term r.1 a}$"
  else if r.1 = 0 then s!"${term r.2 b}$"
  else if r.2 < 0 then s!"${term r.1 a} - {term (-r.2) b}$"
  else s!"${term r.1 a} + {term r.2 b}$"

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

/-- How far a label with its middle on the ray of `v` reaches along the ray, about: a narrow label
is a third of a unit wide, and a `wide` one 6/5 of a unit. -/
def labelReach (v : K × K) (wide : Bool) : Rat :=
  let n := vnormSq v
  let x := v.1 * v.1
  let steep := fun (q : Rat) => klt x (Scalar.ofRat q * n)
  if steep (3 / 8) then 3 / 20 else if steep (5 / 8) then 1 / 5
  else if steep (7 / 8) then (if wide then 1 / 4 else 1 / 5) else if wide then 3 / 5 else 1 / 5

/-- The place of the label of a root `v`: on its ray beyond the arrow. -/
def beyond (v : K × K) (wide : Bool) : K × K :=
  vsmul (Scalar.ofRat (1 + share v (labelReach v wide + 1 / 10))) v

/-- The two parts of the line of reflection through the end `p` that are drawn. A part starts at the
origin, or at the end of the longest root on it, or beyond the label of this root when it is one of
`shown`. A part that would be short is left out. -/
def wallParts (R : Rank2 K) (shown : List (Int × Int)) (p : K × K) : List ((K × K) × (K × K)) :=
  [p, vneg p].filterMap fun q =>
    let on := R.coeffs.filter fun r =>
      let v := R.ofRoot r
      Scalar.isZero (vcross v q) && Scalar.pos (vdot v q)
    let longest := on.foldl (init := none) fun best r => match best with
      | some b => if klt (vnormSq (R.ofRoot b)) (vnormSq (R.ofRoot r)) then some r else best
      | none => some r
    match longest with
    | none => some (origin, q)
    | some r =>
      let v := R.ofRoot r
      let wide := r.1 ≠ 0 && r.2 ≠ 0
      let start := if shown.contains r then
          vsmul (Scalar.ofRat (1 + share v (2 * labelReach v wide + 3 / 20))) v
        else v
      if klt (Scalar.ofRat (5 / 4) * vnormSq start) (vnormSq q) then some (start, q) else none

/-- The root system as an element of a picture: an arrow from the origin to each root, the lines of
the reflections, and the dominant chamber.

* `labels` says which roots have a label, and `names` are the names of the two simple roots.
* `chamber` and `walls` are true for the tinted dominant chamber and for the lines.
* `weights` adds the fundamental weights as dots with labels.
* `size` is the factor of `ω₁ + ω₂` for the outer corner of the chamber (`Rank2.chamber`). -/
def draw (R : Rank2 K) (labels : RootLabels := .simple) (chamber walls : Bool := true)
    (weights : Bool := false) (names : String × String := ("\\alpha_1", "\\alpha_2"))
    (size : Option Rat := none) : Elem K :=
  let t := size.getD R.reach
  let region : List (Elem K) := if chamber then
      [fill (.segs (match (R.chamber t).map Coord.pt with
        | p :: ps => .move p :: ps.map .line
        | [] => []))]
    else []
  let simple := [(1, 0), (0, 1)]
  let shown := match labels with
    | .simple => simple
    | .positive => R.positive
    | .all => R.coeffs
    | .none => []
  let lines : List (Elem K) := if walls then
      ((R.walls t).flatMap (R.wallParts shown)).map fun (p, q) =>
        (segment (.pt p) (.pt q)).faint.dashed
    else []
  let arrows : List (Elem K) := R.coeffs.map fun r =>
    let e := arrow (.pt origin) (.pt (R.ofRoot r))
    if simple.contains r then e.thick else e
  -- a label beside the point `along * v`, on the side of `toward`
  let beside := fun (v toward : K × K) (along : Rat) =>
    let side := if Scalar.pos (vcross v toward) then vperp v else vneg (vperp v)
    vadd (vsmul (Scalar.ofRat along) v) (vsmul (Scalar.ofRat (share v (1 / 4))) side)
  let texts : List (Elem K) := shown.map fun r =>
    let v := R.ofRoot r
    let wide := r.1 ≠ 0 && r.2 ≠ 0
    node "" (rootTex names.1 names.2 r) |>.pos (.pt
      (if R.doubled && R.isShort r then beside v (vneg R.α₁) (1 - share v (1 / 16))
        else beyond v wide))
  let fundamental : List (Elem K) := if weights then
      let (ω₁, ω₂) := R.fundamental
      -- the labels are inside the chamber, farther out than the dots, where there is more room
      [(ω₁, ω₂, "$\\omega_1$"), (ω₂, ω₁, "$\\omega_2$")].flatMap fun (w, o, s) =>
        [dot (.pt w) |>.accent 1,
          (node "" s |>.pos (.pt (beside w o (1 + share w (1 / 4))))).textSize 8]
    else []
  .scope {} (region ++ lines ++ arrows ++ fundamental ++ texts)

end Draw

end Rank2

end PILean.Algebra
