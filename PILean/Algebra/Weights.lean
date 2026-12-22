/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.RootSystem

/-!
# Weight diagrams of rank 2

`Rank2.weightDiagram x y` draws the weights of the irreducible representation with the highest
weight
`x ω₁ + y ω₂`, with their multiplicities:

```
Rank2.A2.weightDiagram 1 1
Rank2.G2.weightDiagram 1 1 (mult := .numbers)
```

`Rank2.weights` computes the multiplicities by Freudenthal's formula, in whole numbers.
`Rank2.dimension` is the dimension of the representation by Weyl's formula. That these formulas are
right for representations is a theorem of Lie theory, which is not proved here. For given `x` and
`y`, `Rank2.Consistent` decides that the multiplicities add up to the dimension, that they are equal
on the orbits of the Weyl group, and that the highest weight has the multiplicity 1.

The weights and the corners of the hull are exact points. For BC₂ the diagram is that of B₂: it is
the reduced system that has a Lie algebra.

## Main definitions

* `Rank2.weights`: the weights with their multiplicities.
* `Rank2.dimension`: the dimension by Weyl's formula.
* `Rank2.Consistent`: the check of the two against each other.
* `WeightMarks`: how a multiplicity is drawn.
* `Rank2.weightDiagram`: the picture.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec

/-- How a weight diagram shows the multiplicity of a weight. -/
inductive WeightMarks where
  /-- A dot for the weight, and a circle around it for each further dimension. -/
  | rings
  /-- A dot, and the number when it is greater than 1. -/
  | numbers
  /-- A dot only. -/
  | none
  deriving DecidableEq, Repr, Inhabited

namespace Rank2

section Weights

variable {K : Type}

/-- Half of the squares of the lengths of the two simple roots, in the least whole numbers with the
right ratio. -/
def halfNorms (R : Rank2 K) : Int × Int :=
  if R.a₁₂ = 0 then (1, 1)
  else
    let g : Int := Int.gcd R.a₁₂ R.a₂₁
    (-R.a₁₂ / g, -R.a₂₁ / g)

/-- The positive roots of the reduced system. -/
def reducedPositive (R : Rank2 K) : List (Int × Int) :=
  (R.close 6 [(1, 0), (0, 1)]).filter fun r => 0 ≤ r.1 && 0 ≤ r.2

/-- The scalar product of the weight `w` with the root `r`, for the lengths of `halfNorms`. -/
def pairing (R : Rank2 K) (w r : Int × Int) : Int :=
  r.1 * R.halfNorms.1 * w.1 + r.2 * R.halfNorms.2 * w.2

/-- The dimension of the irreducible representation with the highest weight `x ω₁ + y ω₂`, by Weyl's
formula. -/
def dimension (R : Rank2 K) (x y : Nat) : Nat :=
  let ps := R.reducedPositive
  let top := (ps.map (R.pairing (x + 1, y + 1))).foldl (· * ·) 1
  let bottom := (ps.map (R.pairing (1, 1))).foldl (· * ·) 1
  (top / bottom).toNat

/-- The weight `w - i α₁ - j α₂`. -/
def lower (R : Rank2 K) (w : Int × Int) (i j : Int) : Int × Int :=
  (w.1 - 2 * i - R.a₂₁ * j, w.2 - R.a₁₂ * i - 2 * j)

/-- The coefficients `(i, j)` for which `w - i α₁ - j α₂` is the lowest weight `w₀ w`. -/
def depth (R : Rank2 K) (w : Int × Int) : Nat × Nat :=
  let v := R.word (R.order / 2) true w
  let (p, q) := (w.1 - v.1, w.2 - v.2)
  -- `(p, q)` is `i (2, a₁₂) + j (a₂₁, 2)`
  (((2 * p - R.a₂₁ * q) / R.det).toNat, ((2 * q - R.a₁₂ * p) / R.det).toNat)

/-- The weights of the irreducible representation with the highest weight `x ω₁ + y ω₂`, each with
its multiplicity, from the highest one down: Freudenthal's formula. -/
def weights (R : Rank2 K) (x y : Nat) : List ((Int × Int) × Nat) :=
  let top : Int × Int := (x, y)
  let (a, b) := R.depth top
  let (d₁, d₂) := R.halfNorms
  let ps := R.reducedPositive
  let steps := (List.range (a + b + 1)).flatMap fun h =>
    ((List.range (h + 1)).map fun i => (i, h - i)).filter fun (i, j) => i ≤ a && j ≤ b
  (steps.foldl (init := ([] : List ((Int × Int) × Nat))) fun known (i, j) =>
    let w := R.lower top i j
    if i = 0 && j = 0 then [(w, 1)]
    else
      let below : Int := i * d₁ * (top.1 + w.1 + 2) + j * d₂ * (top.2 + w.2 + 2)
      let sum : Int := (ps.map fun r => ((List.range (a + b + 1)).map fun (k : Nat) =>
        let v := R.lower w (-(k + 1) * r.1) (-(k + 1) * r.2)
        match known.lookup v with
        | some m => (m : Int) * R.pairing v r
        | none => 0).sum).sum
      let m := if 0 < below then (2 * sum / below).toNat else 0
      if m = 0 then known else (w, m) :: known).reverse

/-- The multiplicity of a weight in a list that `weights` gives; zero for a weight that is not in
it. -/
def multiplicity (ws : List ((Int × Int) × Nat)) (w : Int × Int) : Nat := (ws.lookup w).getD 0

/-- The multiplicities of the weights of the highest weight `x ω₁ + y ω₂` add up to the dimension of
Weyl's formula, a weight and its images under the two simple reflections have the same one, and that
of the highest weight is 1. -/
def Consistent (R : Rank2 K) (x y : Nat) : Prop :=
  let ws := R.weights x y
  (ws.map (·.2)).sum = R.dimension x y ∧ multiplicity ws (x, y) = 1 ∧
    ∀ w ∈ ws, multiplicity ws (R.weylStep₁ w.1) = w.2 ∧ multiplicity ws (R.weylStep₂ w.1) = w.2

instance (R : Rank2 K) (x y : Nat) : Decidable (R.Consistent x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable [Scalar K]

/-- A point on the right of `p` at the distance `r`. -/
def rightBy (p : K × K) (r : Rat) : K × K := (p.1 + Scalar.ofRat r, p.2)

/-- The weight diagram of the irreducible representation with the highest weight `x ω₁ + y ω₂`, as
an element of a picture: the weights, and their hull with the orbit of the highest weight as
corners.

* `mult` says how a multiplicity is drawn.
* `walls` adds the lines of the reflections, and `chamber` the dominant chamber.
* `name` is the label of the highest weight, a formula; the empty text gives none. -/
def weightDiagram (R : Rank2 K) (x y : Nat) (mult : WeightMarks := .rings)
    (walls chamber : Bool := false) (name : String := "") : Elem K :=
  let ws := (R.weights x y).map fun (w, m) => (R.ofWeight ((w.1 : Rat), (w.2 : Rat)), m)
  let corners := (R.orbit (x, y)).map fun w => R.ofWeight ((w.1 : Rat), (w.2 : Rat))
  let top := R.ofWeight ((x : Rat), (y : Rat))
  let closed := fun (ps : List (K × K)) => (Picture.Path.segs (match ps.map Coord.pt with
    | p :: ps => .move p :: (ps ++ [p]).map .line
    | [] => []) : Picture.Path (Coord K))
  -- the size for which the region reaches beyond the hull
  let n := vnormSq (R.ofWeight (1, 1))
  let size := (((List.range 200).map fun (i : Nat) => 1 / 2 + (i : Rat) / 4).find? fun t =>
    klt (Scalar.ofRat (3 / 2) * vnormSq top) (Scalar.ofRat (t * t) * n)).getD 50
  let region : List (Elem K) := if chamber then
      [fill (closed (R.chamber size)) (.accent 1)]
    else []
  let lines : List (Elem K) := if walls then (R.walls size).map fun p =>
      (segment (.pt (vneg p)) (.pt p)).faint.dashed
    else []
  let hull : List (Elem K) := if corners.length < 2 then [] else
    [Picture.draw (closed corners) |>.accent 0]
  let marks : List (Elem K) := ws.flatMap fun (p, m) =>
    let more : List (Elem K) := match mult with
      | .rings => (List.range (m - 1)).map fun (k : Nat) =>
          circle (.pt p) (.pt (rightBy p (((k : Rat) + 1) / 9)))
      | .numbers => if m < 2 then [] else
          [node "" s!"${m}$" |>.pos (.pt (p.1 + Scalar.ofRat (3 / 20), p.2 + Scalar.ofRat (1 / 5)))
            |>.textSize 8]
      | .none => []
    dot (.pt p) :: more
  let label : List (Elem K) := if name.isEmpty then [] else
    [node "" s!"${name}$" |>.pos (.pt (vadd top (vsmul (Scalar.ofRat (share top (3 / 10))) top)))]
  .scope {} (region ++ lines ++ hull ++ marks ++ label)

end Weights

end Rank2

end PILean.Algebra
