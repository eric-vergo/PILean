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
* `WeightMarks`, `Rank2.weightMarks`: how a multiplicity is drawn.
* `Rank2.weightDiagram`: the picture.
* `Rank2.orbitDiagram`: the orbit of one weight under the Weyl group.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Picture.Vec PILean.Topology

/-- How a weight diagram shows the multiplicity of a weight. -/
inductive WeightMarks where
  /-- Circles as `rings` when they leave room between two weights, and else `numbers`. -/
  | auto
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

/-- The sum of `m(v) ⟨v, r⟩` over the weights `v = w + r, w + 2 r, …` of the list `known`, up to the
first one that is not in it. The weights on such a line have no gap. -/
def stringSum (R : Rank2 K) (known : List ((Int × Int) × Nat)) (r : Int × Int) :
    Nat → Int × Int → Int
  | 0, _ => 0
  | fuel + 1, w => withReduced (R.lower w (-r.1) (-r.2)) fun v =>
    match known.lookup v with
    | some m => (m : Int) * R.pairing v r + R.stringSum known r fuel v
    | none => 0

/-- The weights of the irreducible representation with the highest weight `x ω₁ + y ω₂`, each with
its multiplicity, from the highest one down: Freudenthal's formula. -/
def weights (R : Rank2 K) (x y : Nat) : List ((Int × Int) × Nat) :=
  let top : Int × Int := (x, y)
  let (a, b) := R.depth top
  let (d₁, d₂) := R.halfNorms
  let ps := R.reducedPositive
  let steps := (List.range (a + b + 1)).flatMap fun h =>
    ((List.range (h + 1)).map fun i => (i, h - i)).filter fun (i, j) => i ≤ a && j ≤ b
  withReduced steps fun steps =>
  withReduced ps fun ps =>
  (steps |> growReduced (done := ([] : List ((Int × Int) × Nat))) fun known (i, j) =>
    let w := R.lower top i j
    if i = 0 && j = 0 then some (w, 1)
    else
      let below : Int := i * d₁ * (top.1 + w.1 + 2) + j * d₂ * (top.2 + w.2 + 2)
      let sum : Int := (ps.map fun r => R.stringSum known r (a + b + 1) w).sum
      let m := if 0 < below then (2 * sum / below).toNat else 0
      if m = 0 then none else some (w, m)).reverse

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

/-- Circles for the multiplicities of the weights `ws` when the widest ones of two weights at the
distance of a shortest root do not meet, and else numbers. -/
def weightMarks (R : Rank2 K) (ws : List ((Int × Int) × Nat)) : WeightMarks :=
  let most := (ws.map (·.2)).foldl max 1
  let wide : Rat := 2 * (((most : Rat) - 1) / 9 + 1 / 36)
  let (a, b) := (vnormSq R.α₁, vnormSq R.α₂)
  if klt (Scalar.ofRat (wide * wide)) (if klt a b then a else b) then .rings else .numbers

/-- The box of the label `name` of the highest weight `x ω₁ + y ω₂`: on the ray of the weight,
beyond the line through it orthogonal to the ray. The hull is on the other side of this line. The
label of the weight 0 is above its dot. -/
def nameBox (R : Rank2 K) (x y : Nat) (name : String) : TextBox K :=
  let half := textHalf name
  if x = 0 ∧ y = 0 then ⟨rat 0 (3 / 10), half⟩
  else
    let top := R.ofWeight ((x : Rat), (y : Rat))
    let gap := vsmul (Scalar.ofRat (share top (1 / 10))) top
    ⟨vadd (vadd top (TextBox.support top half)) gap, half⟩

/-- The size of the chamber and of the lines of the reflections in the drawings of weights
(`Rank2.chamber`, `Rank2.walls`): the first of 1/2, 3/4, … for which the region reaches beyond the
hull of the orbit of `x ω₁ + y ω₂`. If there is a chamber and a name, it is the first one of eight
such sizes for which the outer edges of the region stay off the name, if there is one. -/
def weightSize (R : Rank2 K) (x y : Nat) (chamber : Bool) (name : String) : Rat :=
  let top := R.ofWeight ((x : Rat), (y : Rat))
  -- the sizes for which the region reaches beyond the hull
  let n := vnormSq (R.ofWeight (1, 1))
  let sizes := ((List.range 200).map fun (i : Nat) => 1 / 2 + (i : Rat) / 4).filter fun t =>
    klt (Scalar.ofRat (3 / 2) * vnormSq top) (Scalar.ofRat (t * t) * n)
  -- the outer edges of the region stay off the name of the weight
  let offName := fun (t : Rat) => match R.chamber t with
    | [_, p, m, q] => !((R.nameBox x y name).onSegment p m (1 / 12)) &&
        !((R.nameBox x y name).onSegment m q (1 / 12))
    | _ => true
  let size := if chamber && !name.isEmpty then
      ((sizes.take 8).find? offName).orElse fun _ => sizes.head?
    else sizes.head?
  size.getD 50

/-- The parts that the drawings of weights share, with the marks `marks` of the weights: the hull of
the orbit of the weight `x ω₁ + y ω₂`, the lines of the reflections, the dominant chamber and the
name of the weight. -/
def weightPicture [Reduce K] (R : Rank2 K) (x y : Nat) (marks : List (Elem K))
    (walls chamber : Bool) (name : String) : Elem K :=
  withReduced (R.orbitPoints (x, y)) fun corners =>
  let closed := fun (ps : List (K × K)) => (Picture.Path.segs (match ps.map Coord.pt with
    | p :: ps => .move p :: (ps ++ [p]).map .line
    | [] => []) : Picture.Path (Coord K))
  withReduced (R.weightSize x y chamber name) fun size =>
  withReduced (if chamber then R.chamber size else []) fun chamberCorners =>
  withReduced (if walls then R.walls size else []) fun ends =>
  let region : List (Elem K) := if chamber then
      [fill (closed chamberCorners) (.accent 1)]
    else []
  let lines : List (Elem K) := ends.map fun p =>
    (segment (.pt (vneg p)) (.pt p)).faint.dashed
  let hull : List (Elem K) := if corners.length < 2 then [] else
    [Picture.draw (closed corners) |>.accent 0]
  let label : List (Elem K) := if name.isEmpty then [] else
    [node "" s!"${name}$" |>.pos (.pt (R.nameBox x y name).center)]
  .scope {} (region ++ lines ++ hull ++ marks ++ label)

/-- The weight diagram of the irreducible representation with the highest weight `x ω₁ + y ω₂`, as
an element of a picture: the weights, and their hull with the orbit of the highest weight as
corners. The weights are those of the data `R`; that these are a root system is not checked here
(`Rank2.IsRootSystem`).

* `mult` says how a multiplicity is drawn: with circles while those of two neighbors do not meet,
  and with numbers for a larger representation, unless you choose one.
* `walls` adds the lines of the reflections, and `chamber` the dominant chamber.
* `name` is the label of the highest weight, a formula; the empty text gives none. It is outside the
  hull. -/
def weightDiagram [Reduce K] (R : Rank2 K) (x y : Nat) (mult : WeightMarks := .auto)
    (walls chamber : Bool := false) (name : String := "") : Elem K :=
  withReduced (R.weights x y) fun known =>
  withReduced (known.map fun (w, m) => (R.ofWeight ((w.1 : Rat), (w.2 : Rat)), m)) fun ws =>
  let mult := if mult = .auto then R.weightMarks known else mult
  let marks : List (Elem K) := ws.flatMap fun (p, m) =>
    let more : List (Elem K) := match mult with
      | .rings => (List.range (m - 1)).map fun (k : Nat) =>
          circle (.pt p) (.pt (rightBy p (((k : Rat) + 1) / 9)))
      | .numbers => if m < 2 then [] else
          [node "" s!"${m}$" |>.pos (.pt (p.1 + Scalar.ofRat (3 / 20), p.2 + Scalar.ofRat (1 / 5)))
            |>.textSize 8]
      | .auto | .none => []
    dot (.pt p) :: more
  R.weightPicture x y marks walls chamber name

/-- The orbit of the weight `x ω₁ + y ω₂` under the Weyl group (`Rank2.orbitPoints`), as an
element of a picture: a dot at each weight of the orbit, and their hull. The parameters, and what is
not checked, are those of `Rank2.weightDiagram`. -/
def orbitDiagram [Reduce K] (R : Rank2 K) (x y : Nat) (walls chamber : Bool := true)
    (name : String := "") : Elem K :=
  withReduced (R.orbitPoints (x, y)) fun corners =>
  R.weightPicture x y (corners.map fun p => dot (.pt p)) walls chamber name

end Weights

end Rank2

end PILean.Algebra
