/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Hyperbolic.Disk
import PILean.Euclid.Proofs

/-!
# What is proved of the hyperbolic plane

The theorems hold in every lawful field of numbers of a picture. The distance is given by its
hyperbolic cosine, which is in the field.

## Main results

* `Mob.act_mul`: the product of two matrices acts as the one action after the other.
* `UHP.cosh_act`: the action of a matrix keeps the distances.
* `UHP.Geodesic.contains_through`: the geodesic through two points goes through them.
* `UHP.Geodesic.contains_bisector`: a point is on the bisector of two points if and only if it is at
  equal distances from them.
* `UHP.Geodesic.contains_act`: the image of a point of a geodesic is on the image of the geodesic.
* `UHP.cosh_of_circle`: the points of a drawn circle are at one distance from its center.
* `Disk.Geodesic.contains_through`, `Disk.Geodesic.contains_bisector`,
    `Disk.cosh_of_circle`: the same
  in the disk.
* `Disk.geodesic_orthogonal`: the circle of a geodesic of the disk is orthogonal to the unit circle.
* `Disk.toUHP_toDisk`,
    `Disk.cosh_toDisk`: the map to the disk has an inverse and keeps the distances.
-/

namespace PILean.Hyperbolic

open PILean.Picture Vec Geo

attribute [-instance] Scalar.toAdd Scalar.toSub Scalar.toMul Scalar.toDiv Scalar.toNeg

variable {K : Type} [Scalar K] [L : LawfulScalar K]

/-! ### Identities in a field -/

/-- The square of the distance of two images, over their heights. -/
theorem Impl.act_cosh {F : Type} [Lean.Grind.Field F] (a b c d x y u v i j t P Q : F)
  (hP : P = (c * x + d) * (c * x + d) + c * y * (c * y)) (hQ : Q = (c * u + d) * (c * u + d) +
      c * v * (c * v))
  (hi : P * i = 1) (hj : Q * j = 1)
  (ht : (1 + 1) * y * v * t = 1) (e: F)
  (he : (1 + 1) * ((a * d - b * c) * y * i) * ((a * d - b * c) * v * j) * e = 1) (X1 Y1 X2 Y2 : F)
  (hX1 : X1 = ((a * x + b) * (c * x + d) + a * y * (c * y)) * i) (hY1 : Y1 = (a * d -
      b * c) * y * i)
  (hX2 : X2 = ((a * u + b) * (c * u + d) + a * v * (c * v)) * j) (hY2 : Y2 = (a * d -
      b * c) * v * j) :
  ((X2 - X1) * (X2 - X1) + (Y2 - Y1) * (Y2 - Y1)) * e = ((u - x) * (u - x) + (v - y) * (v -
      y)) * t := by
  have E1 : X2 - X1 = (a * d - b * c) * ((u - x) * ((c * u + d) * (c * x + d) - c * v * (c * y)) +
      (v - y) * ((c * u + d) * (c * y) + c * v * (c * x + d))) * (i * j) := by
    have : X2 - X1 = (((a * u + b) * (c * u + d) + a * v * (c * v)) * P - ((a * x + b) * (c * x +
        d) + a * y * (c * y)) * Q) * (i * j) := by
      clear hP hQ he ht; grind
    rw [this, hP, hQ]
    clear this hX1 hX2 hY1 hY2 hi hj ht he hP hQ
    congr 1
    grind
  have E2 : Y2 - Y1 = (a * d - b * c) * ((v - y) * ((c * u + d) * (c * x + d) - c * v * (c * y)) -
      (u - x) * ((c * u + d) * (c * y) + c * v * (c * x + d))) * (i * j) := by
    have : Y2 - Y1 = (a * d - b * c) * (v * P - y * Q) * (i * j) := by
      clear hP hQ he ht; grind
    rw [this, hP, hQ]
    clear this hX1 hX2 hY1 hY2 hi hj ht he hP hQ
    congr 1
    grind
  have k : ((X2 - X1) * (X2 - X1) + (Y2 - Y1) * (Y2 - Y1)) = (a * d - b * c) * (a * d -
      b * c) * ((u - x) * (u - x) + (v - y) * (v - y)) * (i * j) := by
    have k0 : ((c * u + d) * (c * x + d) - c * v * (c * y)) * ((c * u + d) * (c * x + d) -
        c * v * (c * y)) + ((c * u + d) * (c * y) + c * v * (c * x + d)) * ((c * u + d) * (c * y) +
            c * v * (c * x + d)) = P * Q := by
      rw [hP,hQ]; clear E1 E2 hX1 hX2 hY1 hY2 hi hj ht he hP hQ; grind
    rw [E1, E2]
    clear E1 E2 hX1 hX2 hY1 hY2 ht he hP hQ
    generalize ((c * u + d) * (c * x + d) - c * v * (c * y)) = R at *
    generalize ((c * u + d) * (c * y) + c * v * (c * x + d)) = S at *
    generalize a * d - b * c = D at *
    generalize u - x = U at *
    generalize v - y = V at *
    have : (P * Q) * (i * j) = 1 := by grind
    have k1 : D * (U * R + V * S) * (i * j) * (D * (U * R + V * S) * (i * j)) + D * (V * R -
        U * S) * (i * j) * (D * (V * R - U * S) * (i * j)) = D * D * (U * U + V * V) * ((R * R +
            S * S) * (i * j)) * (i * j) := by
      clear this k0 hi hj; grind
    rw [k1, k0, this]; grind
  rw [k]; clear k hX1 hX2 hY1 hY2 hi hj E1 E2 hP hQ
  generalize (u - x) * (u - x) + (v - y) * (v - y) = W at *
  generalize a * d - b * c = D at *
  have : D * D * (i * j) * e = t := by grind
  grind

/-- The form of the image of a geodesic, at the image of a point of it. -/
theorem Impl.act_geodesic {F : Type} [Lean.Grind.Field F] (a b c d x y A B C P i : F) (hP : P =
    (c * x + d) * (c * x + d) + c * y * (c * y)) (hi : P * i = 1)
  (h : A * (x * x + y * y) + B * x + C = 0) (X Y : F) (hX : X = ((a * x + b) * (c * x + d) +
      a * y * (c * y)) * i) (hY : Y = (a * d - b * c) * y * i) :
  (A * d * d - B * c * d + C * c * c) * (X * X + Y * Y) + (B * (a * d + b * c) - (1 +
      1) * A * b * d - (1 + 1) * C * a * c) * X + (A * b * b - B * a * b + C * a * a) = 0 := by
  have h1 : X * X + Y * Y = ((a * x + b) * (a * x + b) + a * y * (a * y)) * i := by
    have : ((a * x + b) * (c * x + d) + a * y * (c * y)) * ((a * x + b) * (c * x + d) +
        a * y * (c * y)) + (a * d - b * c) * y * ((a * d - b * c) * y) = ((a * x + b) * (a * x +
            b) + a * y * (a * y)) * P := by
      rw [hP]; clear hX hY h hi hP; grind
    rw [hX, hY]
    clear hP hX hY h
    grind
  rw [h1, hX]
  have k : (A * d * d - B * c * d + C * c * c) * ((a * x + b) * (a * x + b) + a * y * (a * y)) +
      (B * (a * d + b * c) - (1 + 1) * A * b * d - (1 + 1) * C * a * c) * ((a * x + b) * (c * x +
          d) + a * y * (c * y)) + (A * b * b - B * a * b + C * a * a) * P = (a * d -
              b * c) * (a * d - b * c) * (A * (x * x + y * y) + B * x + C) := by
    rw [hP]; clear hX hY h hi hP h1; grind
  rw [h] at k
  clear hP h h1 hX hY
  grind

/-- The coordinates of the image under a product of two matrices. -/
theorem Impl.act_mul {F : Type} [Lean.Grind.Field F] (a b c d a' b' c' d' x y i j k P Q R X Y : F)
  (hP : P = (c' * x + d') * (c' * x + d') + c' * y * (c' * y)) (hi : P * i = 1)
  (hX : X = ((a' * x + b') * (c' * x + d') + a' * y * (c' * y)) * i) (hY : Y = (a' * d' -
      b' * c') * y * i)
  (hQ : Q = (c * X + d) * (c * X + d) + c * Y * (c * Y)) (hj : Q * j = 1)
  (hR : R = ((c * a' + d * c') * x + (c * b' + d * d')) * ((c * a' + d * c') * x + (c * b' +
      d * d')) + (c * a' + d * c') * y * ((c * a' + d * c') * y)) (hk : k = R⁻¹) :
  ((((a * a' + b * c') * x + (a * b' + b * d')) * ((c * a' + d * c') * x + (c * b' + d * d')) +
      (a * a' + b * c') * y * ((c * a' + d * c') * y)) * k = ((a * X + b) * (c * X + d) +
          a * Y * (c * Y)) * j) ∧
  (((a * a' + b * c') * (c * b' + d * d') - (a * b' + b * d') * (c * a' + d * c')) * y * k =
      (a * d - b * c) * Y * j) := by
  have n1 : X * X + Y * Y = ((a' * x + b') * (a' * x + b') + a' * y * (a' * y)) * i := by
    have : ((a' * x + b') * (c' * x + d') + a' * y * (c' * y)) * ((a' * x + b') * (c' * x + d') +
        a' * y * (c' * y)) + (a' * d' - b' * c') * y * ((a' * d' - b' * c') * y) = ((a' * x +
            b') * (a' * x + b') + a' * y * (a' * y)) * P := by
      rw [hP]; clear hX hY hi hP hQ hR hk hj; grind
    rw [hX, hY]
    clear hP hX hY hQ hR hk hj
    grind
  have q1 : Q = R * i := by
    have : Q = c * c * (X * X + Y * Y) + (1 + 1) * c * d * X + d * d := by
      rw [hQ]
      clear n1 hP hX hY hi hQ hR hk hj
      grind
    rw [this, n1, hX, hR]
    have : d * d = d * d * P * i := by clear n1 this hP hX hY hQ hR hk hj; grind
    rw [this, hP]
    clear n1 this hP hX hY hi hQ hR hk hj; grind
  have hR0 : R * (i * j) = 1 := by rw [q1] at hj; clear n1 q1 hP hX hY hi hQ hR hk; grind
  have hk1 : k = i * j := by clear n1 q1 hP hX hY hi hQ hR hj; grind
  have m1 : (a * X + b) * (c * X + d) + a * Y * (c * Y) = a * c * (X * X + Y * Y) + (a * d + b *
      c) * X + b * d := by
    clear n1 q1 hP hX hY hi hQ hR hk hj hR0 hk1
    grind
  constructor
  · rw [m1, n1, hX, hk1]
    have : b * d = b * d * P * i := by clear m1 n1 q1 hP hX hY hQ hR hk hj hR0 hk1; grind
    rw [this, hP]
    clear m1 n1 q1 this hP hX hY hi hQ hR hk hj hR0 hk1; grind
  · rw [hY, hk1]; clear m1 n1 q1 hP hX hY hi hQ hR hk hj hR0 hk1; grind

/-- A product of two numbers that are not zero is not zero. -/
theorem Impl.mul_ne {F : Type} [Lean.Grind.Field F] {x y : F} (hx : ¬ x = 0) (hy : ¬ y = 0) :
    ¬ x * y = 0 := by grind

/-- The denominators of the map to the disk and back. -/
theorem Impl.disk_denom {F : Type} [Lean.Grind.Field F] {x y n i w1 w2 : F}
    (hn : n = x * x + (y + 1) * (y + 1)) (hi : n * i = 1)
    (h1 : w1 = (x * x + y * y - 1) * i) (h2 : w2 = -((1 + 1) * x) * i) :
    (1 - w1) * (1 - w1) + w2 * w2 = (1 + 1) * (1 + 1) * i ∧
      1 - (w1 * w1 + w2 * w2) = (1 + 1) * (1 + 1) * y * i := by
  have e : 1 - w1 = (1 + 1) * (y + 1) * i := by grind
  have k : w1 = 1 - (1 + 1) * (y + 1) * i := by grind
  constructor
  · rw [e, h2]
    have : (1 + 1) * (y + 1) * i * ((1 + 1) * (y + 1) * i) + -((1 + 1) * x) * i * (-((1 +
        1) * x) * i) =
        (1 + 1) * (1 + 1) * (n * i) * i := by clear hi h1 h2 e k; grind
    rw [this, hi]; grind
  · rw [k, h2]
    have : (1 - (1 + 1) * (y + 1) * i) * (1 - (1 + 1) * (y + 1) * i) + -((1 + 1) * x) * i * (-((1 +
        1) * x) * i) =
        1 - (1 + 1) * (1 + 1) * (y + 1) * i + (1 + 1) * (1 + 1) * (n * i) * i := by
      clear hi h1 h2 e k; grind
    rw [this, hi]; grind

/-- The square of the distance of two images in the disk. -/
theorem Impl.disk_dist {F : Type} [Lean.Grind.Field F] {x y u v n m i j a1 a2 b1 b2 : F}
    (hn : n = x * x + (y + 1) * (y + 1))
    (hm : m = u * u + (v + 1) * (v + 1)) (hi : n * i = 1) (hj : m * j = 1)
    (h1 : a1 = (x * x + y * y - 1) * i) (h2 : a2 = -((1 + 1) * x) * i)
    (h3 : b1 = (u * u + v * v - 1) * j) (h4 : b2 = -((1 + 1) * u) * j) :
    (b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2) =
      (1 + 1) * (1 + 1) * ((u - x) * (u - x) + (v - y) * (v - y)) * (i * j) := by
  have k1 : a1 = 1 - (1 + 1) * (y + 1) * i := by grind
  have k2 : b1 = 1 - (1 + 1) * (v + 1) * j := by grind
  have e1 : b1 - a1 = (1 + 1) * ((y + 1) * m - (v + 1) * n) * (i * j) := by grind
  have e2 : b2 - a2 = (1 + 1) * (x * m - u * n) * (i * j) := by grind
  have e : ((y + 1) * m - (v + 1) * n) * ((y + 1) * m - (v + 1) * n) + (x * m - u * n) * (x * m -
      u * n) =
      ((u - x) * (u - x) + (v - y) * (v - y)) * (n * m) := by
    have : ((y + 1) * m - (v + 1) * n) * ((y + 1) * m - (v + 1) * n) + (x * m - u * n) * (x * m -
        u * n) =
       n*(m*m) - (1+1)*(m*n)*((y+1)*(v+1)+x*u) + m*(n*n) := by
      clear h1 h2 h3 h4 k1 k2 e1 e2 hi hj
      generalize y + 1 = y' at *
      generalize v + 1 = v' at *
      have : n*(m*m) = (x*x+y'*y')*(m*m) := by rw [hn]
      have t : m*(n*n) = (u*u+v'*v')*(n*n) := by rw [hm]
      rw [this, t]; clear this t hn hm; grind
    rw [this]
    have : (u - x) * (u - x) + (v - y) * (v - y) = n + m - (1+1)*((y+1)*(v+1)+x*u) := by
      clear this h1 h2 h3 h4 k1 k2 e1 e2 hi hj; grind
    rw [this]; clear this hn hm; grind
  rw [e1, e2]
  have : (1 + 1) * ((y + 1) * m - (v + 1) * n) * (i * j) * ((1 + 1) * ((y + 1) * m - (v +
      1) * n) * (i * j)) +
      (1 + 1) * (x * m - u * n) * (i * j) * ((1 + 1) * (x * m - u * n) * (i * j)) =
      (1 + 1) * (1 + 1) * (((y + 1) * m - (v + 1) * n) * ((y + 1) * m - (v + 1) * n) + (x * m -
          u * n) * (x * m - u * n)) * (i * j) * (i * j) := by
    clear e e1 e2 hn hm hi hj h1 h2 h3 h4 k1 k2; grind
  rw [this, e]
  have : n * m * (i * j) = 1 := by clear this e e1 e2 hn hm h1 h2 h3 h4 k1 k2; grind
  clear e e1 e2 hn hm h1 h2 h3 h4 k1 k2 hi hj
  grind

/-- A point of the circle about `t o` with `t = P / (P + N)`. -/
theorem Impl.disk_circle {F : Type} [Lean.Grind.Field F] {N P Z t zz pp oo oz op : F}
    (hP : P = 1 - pp) (hZ : Z = 1 - zz)
    (hN : N = pp - (1 + 1) * op + oo) (ht : (P + N) * t = P)
    (h : zz - (1 + 1) * t * oz = pp - (1 + 1) * t * op) :
    (zz - (1 + 1) * oz + oo) * P = N * Z := by
  have e : (P + N) * (zz - pp) = (1 + 1) * P * (oz - op) := by
    have : (P + N) * (zz - pp) = (1 + 1) * ((P + N) * t) * (oz - op) := by
      clear hP hZ hN; grind
    rw [this, ht]
  clear h ht
  grind

/-! ### The action -/

/-- The product of two matrices acts as `n` and then `m`. The two denominators are not zero for
    points
of the half-plane. -/
theorem Mob.act_mul (m n : Mob K) (z : K × K) (hn : Scalar.isZero (n.denom z) = false)
    (hm : Scalar.isZero (m.denom (n.act z)) = false) : (m.mul n).act z = m.act (n.act z) := by
  letI := L.field
  have hn := ne_of_isZero hn
  have hm := ne_of_isZero hm
  obtain ⟨a, b, c, d⟩ := m
  obtain ⟨a', b', c', d'⟩ := n
  obtain ⟨x, y⟩ := z
  simp only [Mob.act, Mob.mul, Mob.denom, Mob.det] at *
  scalar_laws
  field_inv hn; rename_i i r _
  field_inv hm; rename_i j t
  have h := Impl.act_mul a b c d a' b' c' d' x y i j _ _ _ _ _ _ rfl r rfl rfl rfl t rfl rfl
  exact Prod.ext h.1 h.2

variable [LawfulOfRat K]

namespace UHP

/-- The action of a matrix keeps the distances: `cosh` of the images is `cosh` of the points. -/
theorem cosh_act (m : Mob K) (p q : K × K) (hm : Scalar.isZero m.det = false)
    (hp : Scalar.isZero (m.denom p) = false) (hq : Scalar.isZero (m.denom q) = false)
    (hp2 : Scalar.isZero p.2 = false) (hq2 : Scalar.isZero q.2 = false) :
    cosh (m.act p) (m.act q) = cosh p q := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hm := ne_of_isZero hm
  have hp := ne_of_isZero hp
  have hq := ne_of_isZero hq
  have hp2 := ne_of_isZero hp2
  have hq2 := ne_of_isZero hq2
  obtain ⟨a, b, c, d⟩ := m
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  simp only [cosh, Mob.act, Mob.denom, Mob.det] at *
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  field_inv hp; rename_i i ri
  field_inv hq; rename_i j rj
  have e1 : ¬ (1 + 1) * y * v = 0 := by clear ri rj; grind
  have e2 : ¬ (1 + 1) * ((a * d - b * c) * y * i) * ((a * d - b * c) * v * j) = 0 := by
    have hi : ¬ i = 0 := by clear rj; grind
    have hj : ¬ j = 0 := by clear ri; grind
    clear ri rj
    generalize a * d - b * c = D at *
    grind
  field_inv e1; rename_i t rt
  field_inv e2; rename_i e re
  exact congrArg (1 + ·) (Impl.act_cosh a b c d x y u v i j t _ _ rfl rfl ri rj rt e re _ _ _ _
    rfl rfl rfl rfl)

omit [LawfulOfRat K] in
/-- The geodesic through two points goes through them. -/
theorem Geodesic.contains_through (p q : K × K) :
    (Geodesic.through p q).contains p = true ∧ (Geodesic.through p q).contains q = true := by
  letI := L.field
  simp only [Geodesic.contains, Geodesic.through, Geodesic.eval]
  scalar_laws
  constructor <;> grind

/-- A point of the half-plane is on the bisector of `p` and `q` if and only if it is at equal
    distances
from them. -/
theorem Geodesic.contains_bisector (p q z : K × K) (hp : Scalar.isZero p.2 = false)
    (hq : Scalar.isZero q.2 = false) (hz : Scalar.isZero z.2 = false) :
    (Geodesic.bisector p q).contains z = true ↔ cosh p z = cosh q z := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hp := ne_of_isZero hp
  have hq := ne_of_isZero hq
  have hz := ne_of_isZero hz
  simp only [Geodesic.contains, Geodesic.bisector, Geodesic.eval, cosh]
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have e1 : ¬ (1 + 1) * p.2 * z.2 = 0 := by grind
  have e2 : ¬ (1 + 1) * q.2 * z.2 = 0 := by grind
  field_inv e1; rename_i i1 r1
  field_inv e2; rename_i i2 r2
  -- the form is the difference of the two distances, times the heights
  have key : (q.2 - p.2) * (z.1 * z.1 + z.2 * z.2) + (1 + 1) * (p.2 * q.1 - q.2 * p.1) * z.1 +
      (q.2 * (p.1 * p.1 + p.2 * p.2) - p.2 * (q.1 * q.1 + q.2 * q.2)) =
      q.2 * ((z.1 - p.1) * (z.1 - p.1) + (z.2 - p.2) * (z.2 - p.2)) -
        p.2 * ((z.1 - q.1) * (z.1 - q.1) + (z.2 - q.2) * (z.2 - q.2)) := by
    clear r1 r2; grind
  rw [key]; clear key
  generalize (z.1 - p.1) * (z.1 - p.1) + (z.2 - p.2) * (z.2 - p.2) = A at *
  generalize (z.1 - q.1) * (z.1 - q.1) + (z.2 - q.2) * (z.2 - q.2) = B at *
  constructor <;> intro h <;> grind

/-- The image of a point of a geodesic is on the image of the geodesic. -/
theorem Geodesic.contains_act (m : Mob K) (g : Geodesic K) (z : K × K)
    (hz : Scalar.isZero (m.denom z) = false) (h : g.contains z = true) :
    (g.act m).contains (m.act z) = true := by
  letI := L.field
  have h2 := ofRat_two K
  have hz := ne_of_isZero hz
  obtain ⟨a, b, c, d⟩ := m
  obtain ⟨x, y⟩ := z
  obtain ⟨A, B, C⟩ := g
  simp only [Geodesic.contains, Geodesic.act, Geodesic.eval, Mob.act, Mob.denom, Mob.det] at *
  scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  subst h2
  field_inv hz; rename_i i r
  exact Impl.act_geodesic a b c d x y A B C _ i rfl r h _ _ rfl rfl

/-- The points of the circle with the hyperbolic center `o` through `p` are at one distance from
`o`. -/
theorem cosh_of_circle (o p z : K × K) (ho : Scalar.isZero o.2 = false)
    (hp : Scalar.isZero p.2 = false) (hz : Scalar.isZero z.2 = false)
    (h : (circleOf o p).contains z = true) : cosh o z = cosh o p := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have ho := ne_of_isZero ho
  have hp := ne_of_isZero hp
  have hz := ne_of_isZero hz
  simp only [circleOf, cosh] at *
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have e1 : ¬ (1 + 1) * o.2 * p.2 = 0 := by grind
  have e2 : ¬ (1 + 1) * o.2 * z.2 = 0 := by grind
  field_inv e1; rename_i i1 r1
  field_inv e2; rename_i i2 r2
  grind

end UHP

namespace Disk

/-- The geodesic of the disk through two points goes through them. -/
theorem Geodesic.contains_through (p q : K × K) :
    (Geodesic.through p q).contains p = true ∧ (Geodesic.through p q).contains q = true := by
  letI := L.field
  simp only [Geodesic.contains, Geodesic.through, Geodesic.eval]
  geo_unfold; scalar_laws
  constructor <;> grind

/-- A point of the disk is on the bisector of `p` and `q` if and only if it is at equal distances
    from
them. The hypotheses say that no point is on the unit circle. -/
theorem Geodesic.contains_bisector (p q z : K × K)
    (hp : Scalar.isZero (vsub (Scalar.ofRat 1, z.1) (vnormSq p, z.1)).1 = false)
    (hq : Scalar.isZero (vsub (Scalar.ofRat 1, z.1) (vnormSq q, z.1)).1 = false)
    (hz : Scalar.isZero (vsub (Scalar.ofRat 1, z.1) (vnormSq z, z.1)).1 = false) :
    (Geodesic.bisector p q).contains z = true ↔ cosh p z = cosh q z := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hp := ne_of_isZero hp
  have hq := ne_of_isZero hq
  have hz := ne_of_isZero hz
  simp only [Geodesic.contains, Geodesic.bisector, Geodesic.eval, cosh]
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have key : (1 - (q.1 * q.1 + q.2 * q.2) - (1 - (p.1 * p.1 + p.2 * p.2))) *
        (z.1 * z.1 + z.2 * z.2 + 1) +
      (1 + 1) * ((1 - (p.1 * p.1 + p.2 * p.2)) * q.1 - (1 - (q.1 * q.1 + q.2 * q.2)) * p.1) * z.1 +
      (1 + 1) * ((1 - (p.1 * p.1 + p.2 * p.2)) * q.2 - (1 - (q.1 * q.1 + q.2 * q.2)) * p.2) * z.2 =
      (1 - (q.1 * q.1 + q.2 * q.2)) * ((z.1 - p.1) * (z.1 - p.1) + (z.2 - p.2) * (z.2 - p.2)) -
        (1 - (p.1 * p.1 + p.2 * p.2)) *
          ((z.1 - q.1) * (z.1 - q.1) + (z.2 - q.2) * (z.2 - q.2)) := by
    clear hp hq hz; grind
  rw [key]; clear key
  generalize (z.1 - p.1) * (z.1 - p.1) + (z.2 - p.2) * (z.2 - p.2) = A at *
  generalize (z.1 - q.1) * (z.1 - q.1) + (z.2 - q.2) * (z.2 - q.2) = B at *
  generalize 1 - (p.1 * p.1 + p.2 * p.2) = P at *
  generalize 1 - (q.1 * q.1 + q.2 * q.2) = Q at *
  generalize 1 - (z.1 * z.1 + z.2 * z.2) = Z at *
  have e1 : ¬ P * Z = 0 := by grind
  have e2 : ¬ Q * Z = 0 := by grind
  field_inv e1; rename_i i1 r1
  field_inv e2; rename_i i2 r2
  constructor <;> intro h <;> grind

/-- The circle of a geodesic of the disk is orthogonal to the unit circle: the square of the
    distance of
the centers is the sum of the squares of the radii. Here `z` is a point of the geodesic. -/
theorem geodesic_orthogonal (g : Geodesic K) (z : K × K) (ha : Scalar.isZero g.a = false)
    (hz : g.contains z = true) :
    (⟨g.center, z⟩ : Circ K).orthogonal ⟨origin, (Scalar.ofRat 1, Scalar.ofRat 0)⟩ = true := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have ha := ne_of_isZero ha
  simp only [Geodesic.contains, Geodesic.eval, Geodesic.center, Circ.orthogonal, origin] at *
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  field_inv two_mul_ne h3 ha
  grind

/-- The points of the circle with the hyperbolic center `o` through `p` are at one distance from
    `o`. The
hypotheses say that no point is on the unit circle, and that the Euclidean center exists. -/
theorem cosh_of_circle (o p z : K × K)
    (ho : Scalar.isZero (vsub (Scalar.ofRat 1, z.1) (vnormSq o, z.1)).1 = false)
    (hp : Scalar.isZero (vsub (Scalar.ofRat 1, z.1) (vnormSq p, z.1)).1 = false)
    (hz : Scalar.isZero (vsub (Scalar.ofRat 1, z.1) (vnormSq z, z.1)).1 = false)
    (hd : Scalar.isZero (vsub (vadd (Scalar.ofRat 1, z.1) (radiusSq o p, z.1))
      (vnormSq p, z.1)).1 = false)
    (h : (circleOf o p).contains z = true) : cosh o z = cosh o p := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have ho := ne_of_isZero ho
  have hp := ne_of_isZero hp
  have hz := ne_of_isZero hz
  have hd := ne_of_isZero hd
  simp only [circleOf, cosh] at *
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  rw [show 1 + ((p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2)) -
    (p.1 * p.1 + p.2 * p.2) = 1 - (p.1 * p.1 + p.2 * p.2) +
      ((p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2)) by grind] at hd
  have k := Impl.disk_circle (P := 1 - (p.1 * p.1 + p.2 * p.2)) (Z := 1 - (z.1 * z.1 + z.2 * z.2))
    (pp := p.1 * p.1 + p.2 * p.2) (zz := z.1 * z.1 + z.2 * z.2)
    (N := (p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2))
    (t := 1 / (1 + ((p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2)) /
      (1 - (p.1 * p.1 + p.2 * p.2)))) (oz := o.1 * z.1 + o.2 * z.2) (op := o.1 * p.1 + o.2 * p.2)
    (oo := o.1 * o.1 + o.2 * o.2) rfl rfl (by clear h; grind)
    (by
      clear h ho hz
      generalize (p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2) = N at *
      generalize 1 - (p.1 * p.1 + p.2 * p.2) = P at *
      grind)
    (by
      clear ho hz hp hd
      generalize 1 / (1 + ((p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2)) /
        (1 - (p.1 * p.1 + p.2 * p.2))) = t at *
      grind)
  clear h hd
  have e : z.1 * z.1 + z.2 * z.2 - (1 + 1) * (o.1 * z.1 + o.2 * z.2) + (o.1 * o.1 + o.2 * o.2) =
      (z.1 - o.1) * (z.1 - o.1) + (z.2 - o.2) * (z.2 - o.2) := by clear k ho hp hz; grind
  rw [e] at k
  clear e
  generalize (z.1 - o.1) * (z.1 - o.1) + (z.2 - o.2) * (z.2 - o.2) = M at *
  generalize (p.1 - o.1) * (p.1 - o.1) + (p.2 - o.2) * (p.2 - o.2) = N at *
  generalize 1 - (p.1 * p.1 + p.2 * p.2) = P at *
  generalize 1 - (z.1 * z.1 + z.2 * z.2) = Z at *
  generalize 1 - (o.1 * o.1 + o.2 * o.2) = O at *
  grind

/-- The map back from the disk undoes the map to the disk. -/
theorem toUHP_toDisk (z : K × K)
    (hz : Scalar.isZero (vnormSq (vadd z (Scalar.ofRat 0, Scalar.ofRat 1))) = false) :
    toUHP (toDisk z) = z := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hz := ne_of_isZero hz
  obtain ⟨x, y⟩ := z
  simp only [toUHP, toDisk] at *
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have hz' : ¬ x * x + (y + 1) * (y + 1) = 0 := by grind
  field_inv hz'; rename_i i r
  have k := Impl.disk_denom rfl r rfl rfl
  rw [k.1, k.2]
  clear k
  have h2 : ¬ (1 + 1 : K) = 0 := by clear hz r hz'; grind
  have hi : ¬ i = 0 := by clear hz; grind
  have hi := Impl.mul_ne (Impl.mul_ne h2 h2) hi
  field_inv hi; rename_i j t
  clear hz r
  apply Prod.ext <;> simp only <;> grind

/-- The map to the disk keeps the distances. -/
theorem cosh_toDisk (p q : K × K)
    (hp : Scalar.isZero (vnormSq (vadd p (Scalar.ofRat 0, Scalar.ofRat 1))) = false)
    (hq : Scalar.isZero (vnormSq (vadd q (Scalar.ofRat 0, Scalar.ofRat 1))) = false)
    (hp2 : Scalar.isZero p.2 = false) (hq2 : Scalar.isZero q.2 = false) :
    cosh (toDisk p) (toDisk q) = UHP.cosh p q := by
  letI := L.field
  have h2 := ofRat_two K
  have h3 := ofRat_half K
  have hp := ne_of_isZero hp
  have hq := ne_of_isZero hq
  have hp2 := ne_of_isZero hp2
  have hq2 := ne_of_isZero hq2
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  simp only [toDisk, cosh, UHP.cosh] at *
  geo_unfold; scalar_laws
  generalize (Scalar.ofRat 2 : K) = two at *
  generalize (Scalar.ofRat (1 / 2) : K) = s at *
  subst h2
  have hp' : ¬ x * x + (y + 1) * (y + 1) = 0 := by clear hq hq2; grind
  have hq' : ¬ u * u + (v + 1) * (v + 1) = 0 := by clear hp hp2 hp'; grind
  clear hp hq
  field_inv hp'; rename_i i ri
  field_inv hq'; rename_i j rj
  rw [(Impl.disk_denom rfl ri rfl rfl).2, (Impl.disk_denom rfl rj rfl rfl).2,
    Impl.disk_dist rfl rfl ri rj rfl rfl rfl rfl]
  have hi : ¬ i = 0 := by clear rj; grind
  have hj : ¬ j = 0 := by clear ri; grind
  clear ri rj
  generalize (u - x) * (u - x) + (v - y) * (v - y) = D at *
  have h2 : ¬ (1 + 1 : K) = 0 := by grind
  have h4 := Impl.mul_ne h2 h2
  have e1 := Impl.mul_ne (Impl.mul_ne (Impl.mul_ne h4 hp2) hi) (Impl.mul_ne (Impl.mul_ne h4 hq2) hj)
  have e2 := Impl.mul_ne (Impl.mul_ne h2 hp2) hq2
  field_inv e1; rename_i a ra
  field_inv e2; rename_i b rb
  grind

end Disk

end PILean.Hyperbolic
