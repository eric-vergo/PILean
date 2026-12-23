/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Exact.RealCyc
import PILean.Picture.Hiding

/-!
# Checks of the field of the regular polygons

`with-mathlib/PILeanMathlib/RealCyc.lean` proves the field against the real numbers. The checks here
run it, with the kernel or as compiled code, and compare it with numbers found in another way:

* **Polygons.** For `n` from 3 to 20, the turn by `1 / n` applied `n` times takes `(1, 0)` through
  `n` points at the distance 1 from the origin back to `(1, 0)`; the sides are equal, and the
  points sum to zero; the points are the vertices (`Picture.vertex`). Compiled code finds this for
  each `n`, and the kernel computes the first part for each `n` whose field has a degree of at most
  6 (all but 11, 13, 15, 17 and 19).
* **Pictures.** A heptagon with two diagonals has no problem, nothing inexact and nothing that can
  hide a mark, and the meeting of the diagonals is on the axis of symmetry between them.
* **Signs.** The sign of a number agrees with a ball that holds its value. The ball comes from the
  Taylor sum of the cosine with rational numbers, and uses no polynomial of the field. Some of the
  numbers are the difference of a cosine and a rational number within `2 ^ -60` of it.
* **Fields.** A number times its inverse is 1, and the results are in normal form, for every `m` up
  to 44.
* **Roots.** `sqrt?` finds the roots that the field holds, and no other.
* **ℤ[ζ₅].** `Zeta5.toReal` keeps sums and products, and agrees with the balls of `Zeta5`.
* **Planted.** A list that is not in normal form is found by `isNormal`, and the tests for zero and
  for equality are wrong for it; a polygon with a rounded vertex does not close; one halving is too
  few for the sign of a number near zero.

## Main definitions

* `Closes`, `cosBall`, `ballOf`, `sample`, `checks`
-/

namespace PILeanTest.RealCyc

open PILean PILean.Exact PILean.Picture

/-! ### Regular polygons -/

/-- The point `p` turned about the origin by the unit vector `u`. -/
def turn {m : Nat} (u p : RealCyc m × RealCyc m) : RealCyc m × RealCyc m :=
  (p.1 * u.1 - p.2 * u.2, p.1 * u.2 + p.2 * u.1)

/-- The square of the distance of two points. -/
def distSq {m : Nat} (p q : RealCyc m × RealCyc m) : RealCyc m :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

/-- The point `p` and the `k` points that turns by `u` give from it, one after the other. -/
def turns {m : Nat} (u : RealCyc m × RealCyc m) :
    Nat → RealCyc m × RealCyc m → List (RealCyc m × RealCyc m)
  | 0, p => [p]
  | k + 1, p => p :: turns u k (turn u p)

/-- True if turns by `u` take `(1, 0)` through `n` points at the distance 1 from the origin, with
equal sides and the sum zero, back to `(1, 0)`. -/
def closesWith (n : Nat) (u : PolygonField n × PolygonField n) : Bool :=
  let ps := turns u n (1, 0)
  let one : PolygonField n := 1
  ps.getLast? == some (1, 0) &&
    ps.all (fun p => distSq p (0, 0) == one) &&
    (ps.zip (ps.drop 1)).all (fun (p, q) => distSq p q == distSq (1, 0) u) &&
    (ps.drop 1).foldl (fun s p => (s.1 + p.1, s.2 + p.2)) (0, 0) == ((0, 0) : _ × _)

/-- True if the regular `n`-gon closes, with its vertices found by turns by its vertex 1. -/
def Closes (n : Nat) : Bool := closesWith n (vertex n 1)

/-- The regular polygons with 3 to 10, 12, 14, 16, 18 and 20 sides close exactly. -/
theorem closes : [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20].all Closes = true := by
  decide +kernel

/-- Planted: with the vertex 1 rounded to 60 binary places, the pentagon does not close. -/
theorem not_closes_rounded :
    closesWith 5 (.ofRat ((vertex 5 1 : PolygonField 5 × _).1.near 60),
      .ofRat ((vertex 5 1 : PolygonField 5 × _).2.near 60)) = false := by
  decide +kernel

/-! ### A picture -/

/-- The regular heptagon with two diagonals and the point where they meet. -/
def heptagon : Picture (PolygonField 7) where
  elems :=
    let v k := vertex (K := PolygonField 7) 7 k
    [polygon ((List.range 7).map fun k => .pt (v k)) |>.named "P",
      segment (.pt (v 0)) (.pt (v 2)) |>.named "a", segment (.pt (v 1)) (.pt (v 3)) |>.named "b",
      coord "X" (.meet "a" "b"), dot "X"]

theorem heptagon_clean :
    heptagon.problems = [] ∧ heptagon.inexact = [] ∧ heptagon.hidden = [] := by
  decide +kernel

/-- The meeting of two lines, each through two points. -/
def meet {m : Nat} (a b c d : RealCyc m × RealCyc m) : RealCyc m × RealCyc m :=
  let u := (b.1 - a.1, b.2 - a.2)
  let v := (d.1 - c.1, d.2 - c.2)
  let t := ((c.1 - a.1) * v.2 - (c.2 - a.2) * v.1) / (u.1 * v.2 - u.2 * v.1)
  (a.1 + t * u.1, a.2 + t * u.2)

/-- The diagonals of the heptagon meet on its axis through the middle of the side from the vertex 1
to the vertex 2, at the same distance from these vertices. -/
theorem heptagon_axis :
    let v k := vertex (K := PolygonField 7) 7 k
    let x := meet (v 0) (v 2) (v 1) (v 3)
    distSq x (v 1) = distSq x (v 2) ∧ distSq x (v 0) = distSq x (v 3) ∧
      distSq x (v 1) ≠ distSq x (v 0) := by
  decide +kernel

/-! ### Balls that hold the values -/

/-- A ball that holds `2 cos (2π/m)`, for `m` not zero: the Taylor sum of 40 terms at a rational
number `x` within `10 ^ -34` of `2π/m`. The function cosine changes at most as much as its argument,
and the rest of the sum is at most its first term, `x ^ 80 / 80!`, because `x < 8`. -/
def cosBall (m : Nat) : RatBall :=
  let x : Rat := 2 * 3.14159265358979323846264338327950288 / m
  let (s, t) := (List.range 40).foldl (fun (s, t) k =>
    (s + t, -t * x * x / ((2 * k + 1) * (2 * k + 2) : Nat))) ((0 : Rat), (1 : Rat))
  ⟨2 * s, 2 * (t.abs + 1 / 10 ^ 34)⟩

/-- A ball that holds the value of the number, from a ball that holds the generator. -/
def ballOf {m : Nat} (g : RatBall) (x : RealCyc m) : RatBall :=
  x.coeffs.foldr (fun a b => (RatBall.mul g b).add ⟨a, 0⟩) ⟨0, 0⟩

/-- True if the sign of the number is that of a ball that holds its value and that does not contain
0, and the number `near x 64` is within `2 ^ -64` of the ball. -/
def signAgrees {m : Nat} (g : RatBall) (x : RealCyc m) : Bool :=
  let b := ballOf g x
  (if x.coeffs.isEmpty then x.sign == 0
    else !b.containsZero && x.sign == if 0 < b.centre then 1 else -1) &&
  (RatBall.contains ⟨b.centre, b.radius + 1 / 2 ^ 64⟩ (x.near 64))

/-- A number that follows `s` in a sequence without a visible pattern. -/
def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A number of the field with coefficients that follow from `s`, between -20 and 20 with
denominators up to 7. -/
def sample (m s : Nat) : RealCyc m :=
  .ofCoeffs ((List.range (RealCyc.degree m)).map fun i =>
    let r := next (next (s * 100 + i))
    mkRat ((r / 64 % 41 : Nat) - 20) (r / 4096 % 7 + 1))

/-- The number `cos (2πk/m)` less a rational number within `2 ^ -60` of it. -/
def nearZero (m k : Nat) : RealCyc m :=
  let c : RealCyc m := .cos k
  .sub c (.ofRat (c.near 60))

/-- The numbers whose signs are compared, for one `m`. -/
def numbers (m : Nat) : List (RealCyc m) :=
  (List.range 8).map (sample m) ++ (List.range 5).map (nearZero m) ++
    (List.range 5).map (RealCyc.neg ∘ nearZero m)

/-- The checks of the signs. -/
def signChecks : Array (String × Bool) :=
  let ms := (List.range 44).map (· + 1)
  #[("RealCyc: the ball of the generator is small, and holds it for m = 1, 2, 3, 4, 6",
      ms.all (fun m => (cosBall m).radius * 2 ^ 100 ≤ 1) &&
        [(1, 2), (2, -2), (3, -1), (4, 0), (6, 1)].all fun ((m : Nat), (g : Rat)) =>
          (cosBall m).contains g),
    ("RealCyc: signs and nearby rational numbers agree with balls that hold the values, m ≤ 44",
      ms.all fun m => (numbers m).all (signAgrees (cosBall m))),
    ("RealCyc: signs agree with the balls for the degree 16 and more (m = 68, 76, 120)",
      [68, 76, 120].all fun m => (numbers m).all (signAgrees (cosBall m))),
    ("RealCyc: planted: the opposite sign disagrees",
      !signAgrees (cosBall 20) (⟨[0, 1]⟩ : RealCyc 20) ||
        !signAgrees (RatBall.neg (cosBall 20)) (⟨[0, 1]⟩ : RealCyc 20)),
    ("RealCyc: the numbers near zero are not zero where the cosine is not rational",
      (nearZero 28 1).coeffs.length > 1 && (nearZero 28 1).sign != 0)]

/-- Planted: one halving does not find the sign of a number near zero, and the number of halvings
of `RealCyc.halvings` does. -/
theorem one_halving_is_too_few :
    let k := RealCyc.numerators (RealCyc.denominator (nearZero 28 1).coeffs) (nearZero 28 1).coeffs
    RealCyc.signFrom (RealCyc.minPoly 28 ++ [1]) k (40 * RealCyc.slope k) 1
        (2 * (28 * 28) - 40) (28 * 28) = 0 ∧
      (nearZero 28 1).sign ≠ 0 := by
  decide +kernel

/-! ### The field -/

/-- The checks of the operations. -/
def fieldChecks : Array (String × Bool) :=
  #[("RealCyc: the regular polygons with 3 to 20 sides close exactly",
      (List.range 18).all fun i => Closes (i + 3)),
    ("RealCyc: turns by 1 / n go through the vertices of the regular n-gon, n from 3 to 20",
      (List.range 18).all fun i => let n := i + 3
        turns (vertex n 1) n ((1, 0) : PolygonField n × _) ==
          (List.range (n + 1)).map (vertex n)),
    ("RealCyc: x · x⁻¹ = 1, distributivity, and results in normal form, m ≤ 44",
      (List.range 45).all fun m => (List.range 6).all fun s =>
        let x := sample m s
        let y := sample m (s + 50)
        let z := sample m (s + 90)
        (x.coeffs.isEmpty || x.mul x.inv == 1) && x.mul (y.add z) == (x.mul y).add (x.mul z) &&
          [x, x.inv, x.mul y, x.sub y, x.neg, RealCyc.cos (m := m) s].all RealCyc.isNormal),
    ("RealCyc: the angle sum of the cosine, m = 28 and 60",
      [28, 60].all fun m => (List.range m).all fun i => (List.range 5).all fun j =>
        let c k : RealCyc m := .cos k
        ((c i).mul (c j)).mul 2 == (c (i + j)).add (c (i + m - j))),
    ("RealCyc: the inverse of zero is zero", (RealCyc.inv (0 : RealCyc 28)) == 0)]

/-! ### Roots -/

/-- The root of a rational number in `RealCyc m`, squared. -/
def rootSq (m : Nat) (q : Rat) : Option (RealCyc m) :=
  (Scalar.sqrt? (Scalar.ofRat q : RealCyc m)).map fun r => r * r

theorem roots :
    [2, 3, 5, 6, 10, 15, 30, 45 / 4].map (rootSq 120) =
        [2, 3, 5, 6, 10, 15, 30, 45 / 4].map (fun q => some (Scalar.ofRat q)) ∧
      rootSq 28 7 = some 7 ∧ rootSq 44 11 = some 11 ∧ rootSq 52 13 = some 13 ∧
      rootSq 28 0 = some 0 := by
  decide +kernel

/-- No root is given for a number whose root the field does not hold, for a negative number, and for
a number that is not rational. -/
theorem no_roots :
    rootSq 120 7 = none ∧ rootSq 28 2 = none ∧ rootSq 20 (-5) = none ∧
      Scalar.sqrt? (RealCyc.cos 1 : RealCyc 20) = none := by
  decide +kernel

/-- `√2 + √3 > √5`, `√6 = √2 · √3`, and `1 / (√5 + √2) = (√5 - √2) / 3`, in `RealCyc 120`. -/
theorem root_laws :
    ((Scalar.sqrt? (2 : RealCyc 120)).bind fun a => (Scalar.sqrt? (3 : RealCyc 120)).bind fun b =>
      (Scalar.sqrt? (5 : RealCyc 120)).bind fun c => (Scalar.sqrt? (6 : RealCyc 120)).map fun d =>
        (Scalar.pos (a + b - c), a * b == d, (1 : RealCyc 120) / (c + a) == (c - a) / 3)) =
      some (true, true, true) := by
  decide +kernel

/-! ### ℤ[ζ₅] -/

/-- Some elements of ℤ[ζ₅], one of them with a `ζ⁴`. -/
def zetas : List Zeta5 :=
  [⟨#[1, 0, 0, 0]⟩, .pow 1, .pow 3, ⟨#[2, -3, 1, 4]⟩, ⟨#[0, 1, 0, 0, 5]⟩, ⟨#[-7, 2, 2, -9]⟩]

/-- The checks of `Zeta5.toReal`. -/
def zetaChecks : Array (String × Bool) :=
  #[("Zeta5.toReal: sums and products",
      zetas.all fun x => zetas.all fun y =>
        let (a, b) := x.toReal
        let (c, d) := y.toReal
        (x + y).toReal == (a + c, b + d) && (x * y).toReal == (a * c - b * d, a * d + b * c)),
    ("Zeta5.toReal: the powers of ζ are the vertices of the regular pentagon",
      (List.range 5).all fun k => (Zeta5.pow k).toReal == vertex 5 k),
    ("Zeta5.toReal: within the balls of the element",
      zetas.all fun z =>
        let re := PlanePoint.re z 40
        let im := PlanePoint.im z 40
        RatBall.contains ⟨re.centre, re.radius + 1 / 2 ^ 64⟩ (z.toReal.1.near 64) &&
          RatBall.contains ⟨im.centre, im.radius + 1 / 2 ^ 64⟩ (z.toReal.2.near 64))]

/-! ### Lists that are not in normal form -/

/-- Planted: a list that ends with zero and a list that is longer than the degree are not in normal
form. The test for zero is wrong for the first, and the equality for both: `ofCoeffs` gives the
number in normal form. -/
theorem planted_not_normal :
    RealCyc.isNormal (⟨[0]⟩ : RealCyc 28) = false ∧ Scalar.isZero (⟨[0]⟩ : RealCyc 28) = false ∧
      RealCyc.ofCoeffs (m := 28) [0] = 0 ∧
      RealCyc.isNormal (⟨[1, 0]⟩ : RealCyc 28) = false ∧ (⟨[1, 0]⟩ : RealCyc 28) ≠ 1 ∧
      RealCyc.ofCoeffs (m := 28) [1, 0] = 1 ∧
      RealCyc.isNormal (⟨[-2, 0, 1]⟩ : RealCyc 8) = false ∧
      RealCyc.ofCoeffs (m := 8) [-2, 0, 1] = 0 := by
  decide +kernel

/-- The checks. -/
def checks : Array (String × Bool) := signChecks ++ fieldChecks ++ zetaChecks

end PILeanTest.RealCyc
