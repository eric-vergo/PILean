/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Hyperbolic.Disk

/-!
# Translates of the modular domain

The group of the matrices of integers with the determinant 1 acts on the upper half-plane. The set
`|x| ≤ 1/2`, `1 ≤ x² + y²` is a fundamental domain: a triangle with the vertices `(-1/2, √3/2)`,
`(1/2, √3/2)` and infinity. Its vertices, and those of each translate, are in `ℚ(√3)`, and the image
of infinity is a rational point of the axis. So a picture over `QSqrt 3` has every vertex exact, and
each side is one exact arc.

`translates n` has the matrices that are products of at most `n` factors `S`, `T` and `T⁻¹`, each up
to its sign. A picture of them shows a finite part of the tiling: that the tiles cover the
half-plane without an overlap is the theorem of the theory and not a theorem of this module.

## Main definitions

* `Modular.S`, `Modular.T`, `Modular.Tinv`, `Modular.ofWord`.
* `Modular.domain`, `Modular.tile`: the vertices of the domain, and of a translate.
* `Modular.translates`: the matrices of short words.
* `Modular.drawTile`, `Modular.drawTiling`, `Modular.drawTilingDisk`: the elements of a picture.
* `Modular.fareySequence`, `Modular.fareySides`: fractions from 0 to 1, and the pairs of neighbors.
* `Modular.farey`: the geodesic between two rationals `p / q` and `r / s` with `p s - q r = ±1`.
-/

namespace PILean.Hyperbolic.Modular

open PILean.Picture Vec PILean.Exact

/-- The matrix that acts by `z ↦ -1 / z`. -/
def S : Mob Int := ⟨0, -1, 1, 0⟩

/-- The matrix that acts by `z ↦ z + 1`. -/
def T : Mob Int := ⟨1, 1, 0, 1⟩

/-- The matrix that acts by `z ↦ z - 1`. -/
def Tinv : Mob Int := ⟨1, -1, 0, 1⟩

/-- The identity. -/
def I : Mob Int := ⟨1, 0, 0, 1⟩

/-- The product of two matrices of integers. -/
def mul (m n : Mob Int) : Mob Int :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩

/-- The determinant of a matrix of integers. -/
def det (m : Mob Int) : Int := m.a * m.d - m.b * m.c

/-- The matrix of a word in the letters `S`, `T` and `t` (the inverse of `T`), read from left to
right as a product. Another letter counts as the identity. -/
def ofWord (w : String) : Mob Int :=
  w.toList.foldl (fun m c => mul m (match c with
    | 'S' => S
    | 'T' => T
    | 't' => Tinv
    | _ => I)) I

/-- The matrix or its negative, which acts in the same way: the one whose last row has its first
entry that is not zero positive. -/
def normalize (m : Mob Int) : Mob Int :=
  if m.c < 0 || (m.c == 0 && m.d < 0) then ⟨-m.a, -m.b, -m.c, -m.d⟩ else m

/-- The matrices that are products of at most `n` factors `S`, `T` and `T⁻¹`, each up to its sign,
one time each. -/
def translates : Nat → List (Mob Int)
  | 0 => [I]
  | n + 1 =>
    let old := translates n
    old.foldl (fun acc m => [S, T, Tinv].foldl (fun acc g =>
      let x := normalize (mul m g)
      if acc.contains x then acc else acc ++ [x]) acc) old

/-- The vertices of the fundamental domain: `(-1/2, √3/2)`, `(1/2, √3/2)` and infinity. -/
def domain : List (UHP.Vertex (QSqrt 3)) :=
  [.at_ (⟨-1 / 2, 0⟩, ⟨0, 1 / 2⟩), .at_ (⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩), .infinity]

/-- The vertices of the translate of the domain by `m`. -/
def tile (m : Mob Int) : List (UHP.Vertex (QSqrt 3)) :=
  domain.map (Mob.ofInt m : Mob (QSqrt 3)).actVertex

/-- The translate of the domain by the matrix `m`. One that goes to infinity is filled up to the
height `top`, or higher when its other vertices are not below `top`, and the cut has no line. A
matrix whose determinant is not 1 is a problem of the picture. -/
def drawTile (m : Mob Int) (top : QSqrt 3 := Scalar.ofRat 2) : Elem (QSqrt 3) :=
  Picture.Impl.checked (det m == 1) "a translate of the modular domain (its determinant is not 1)"
    (UHP.polygonPath (tile m) top)

/-- The translates of the domain by the matrices `ms`. -/
def drawTiling (ms : List (Mob Int)) (top : QSqrt 3 := Scalar.ofRat 2) : Elem (QSqrt 3) :=
  .scope {} (ms.map fun m => drawTile m top)

/-- The translates of the domain by the matrices `ms`, in the disk. The vertex at infinity is the
point `(1, 0)` of the unit circle. -/
def drawTilingDisk (ms : List (Mob Int)) : Elem (QSqrt 3) :=
  .scope {} (ms.map fun m =>
    Picture.Impl.checked (det m == 1) "a translate of the modular domain (its determinant is not 1)"
      (Disk.polygonPath ((tile m).map Disk.vertexToDisk)))

/-- The fractions from 0 to 1 with denominators up to `n`, in order: the Farey sequence. -/
def fareySequence (n : Nat) : List Rat :=
  ((List.range n).flatMap fun (k : Nat) => (List.range (k + 2)).map fun (p : Nat) =>
    mkRat p (k + 1)).foldl insert []
where
  /-- The increasing list `l` with `x` in its place, one time. -/
  insert (l : List Rat) (x : Rat) : List Rat :=
    l.filter (· < x) ++ x :: l.filter (x < ·)

/-- The pairs `p / q < r / s` of fractions from 0 to 1 with denominators up to `n` that are
neighbors, so `q r - p s = 1`: the sides of the Farey tessellation between them. -/
def fareySides (n : Nat) : List (Rat × Rat) :=
  let xs := fareySequence n
  xs.flatMap fun (x : Rat) =>
    (xs.filter fun (y : Rat) => y.num * x.den - x.num * y.den == 1).map fun y => (x, y)

/-- The geodesic of the Farey tessellation between the rationals `x` and `y`, over any field. Two
rationals `p / q` and `r / s` that are not neighbors, so `p s - q r` is not `±1`, are a problem of
the picture. -/
def farey {K : Type} [Scalar K] (x y : Rat) : Elem K :=
  let d := x.num * y.den - y.num * x.den
  Picture.Impl.checked (d.natAbs == 1) "a side of the Farey tessellation (the determinant is not 1)"
    (.segs (.move (.pt (Scalar.ofRat x, zero)) ::
      UHP.segsTo ((Scalar.ofRat x, zero) : K × K) (Scalar.ofRat y, zero)))

end PILean.Hyperbolic.Modular
