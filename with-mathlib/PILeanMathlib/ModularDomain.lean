/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import PILean.Hyperbolic.Disk
import PILean.Hyperbolic.Modular

/-!
# Fundamental domains of subgroups of `SL(2, ℤ)`

`Modular.drawDomain Γ` draws a fundamental domain of a subgroup `Γ` of `SL(2, ℤ)` in the upper
half-plane, and `Modular.drawDomainDisk Γ` draws it in the disk:

```
def domain : Picture (QSqrt 3) where
  elems := [Modular.drawDomainDisk (Gamma 3), Disk.boundary]
```

The group is that of Mathlib, and it needs a test of membership (`DecidablePred (· ∈ Γ)`). There is
one here for `Gamma0 N`, `Gamma1 N`, `Gamma N`, the whole group `⊤` and the intersection `Γ ⊓ Δ` of
two subgroups that have a test. For another subgroup, give an instance:

```
instance : DecidablePred (· ∈ myGroup) := fun _ => decidable_of_iff _ mem_myGroup.symm
```

`Picture.toSvg`, which writes the picture, needs `import PILean`.

The domain consists of tiles `g • 𝒟`, where `𝒟` is Mathlib's fundamental domain `ModularGroup.fd` of
the whole group and `g` is in a list of matrices, one of each coset of `Γ`, up to the sign. The list
has the matrices that are products of at most `depth` generators. A group of a large index needs a
larger `depth`: when the list is not complete, the picture has a problem.

## Main definitions

* `Modular.ofSL`: the matrix of the core for an element of `SL(2, ℤ)`.
* `Modular.domainTiles`: the matrices of the tiles.
* `Modular.isDomain`: the finite check of a list of tiles.
* `Modular.drawDomain`, `Modular.drawDomainDisk`: the elements of a picture.
-/

open scoped MatrixGroups

namespace PILean.Hyperbolic

open PILean.Picture PILean.Exact

namespace Modular

/-- The matrix of an element of `SL(2, ℤ)`. -/
def ofSL (g : SL(2, ℤ)) : Mob ℤ := ⟨g 0 0, g 0 1, g 1 0, g 1 1⟩

/-- The path that is drawn for the matrix `m` in the disk. -/
def tileDisk (m : Mob ℤ) : List (QSqrt 3 × QSqrt 3) := (tile m).map Disk.vertexToDisk

/-! ### Matrices -/

/-- The element of `SL(2, ℤ)` of a matrix with the determinant 1. -/
def toSL (m : Mob ℤ) (h : det m = 1) : SL(2, ℤ) :=
  ⟨!![m.a, m.b; m.c, m.d], by rw [Matrix.det_fin_two_of]; exact h⟩

/-- The matrix `x y⁻¹`, for matrices with the determinant 1. -/
def quot (x y : Mob ℤ) : Mob ℤ := mul x ⟨y.d, -y.b, -y.c, y.a⟩

/-- The negative of a matrix, which acts in the same way. -/
def neg (q : Mob ℤ) : Mob ℤ := ⟨-q.a, -q.b, -q.c, -q.d⟩

/-! ### Domains of subgroups -/

/-- The finite check that the tiles of `L` are a fundamental domain of the subgroup that `p`
decides: the determinants are 1, one tile is that of an element of the subgroup, each neighbor of a
tile is a translate of a tile, and no two tiles are translates of each other. -/
def isDomain (p : Mob ℤ → Bool) (L : List (Mob ℤ)) : Bool :=
  L.all (fun m => det m == 1) && L.any p &&
  L.all (fun m => [S, T, neg S, Tinv].all fun s =>
    L.any fun m' => p (quot (mul m s) m') || p (neg (quot (mul m s) m'))) &&
  L.all (fun m => L.all fun m' => m == m' || (!p (quot m' m) && !p (neg (quot m' m))))

/-- The first matrices of the cosets `Γ g`, up to the sign, among the products of at most `n`
generators. The function `p` decides the subgroup `Γ`. -/
def cosets (p : Mob ℤ → Bool) : ℕ → List (Mob ℤ)
  | 0 => [I]
  | n + 1 =>
    let old := cosets p n
    old.foldl (fun acc m => [T, Tinv, S].foldl (fun acc g =>
      let x := mul m g
      if acc.any (fun y => p (quot x y) || p (neg (quot x y))) then acc else acc ++ [x]) acc) old

/-- True if the matrix is in the subgroup `Γ`. -/
def inSubgroup (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (m : Mob ℤ) : Bool :=
  if h : det m = 1 then decide (toSL m h ∈ Γ) else false

/-- Membership in `Γ₀(N)` is decidable. -/
instance (N : ℕ) : DecidablePred (· ∈ CongruenceSubgroup.Gamma0 N) :=
  fun _ => decidable_of_iff _ CongruenceSubgroup.Gamma0_mem.symm

/-- Membership in `Γ₁(N)` is decidable. -/
instance (N : ℕ) : DecidablePred (· ∈ CongruenceSubgroup.Gamma1 N) :=
  fun _ => decidable_of_iff _ (CongruenceSubgroup.Gamma1_mem N _).symm

/-- Membership in `Γ(N)` is decidable. -/
instance (N : ℕ) : DecidablePred (· ∈ CongruenceSubgroup.Gamma N) :=
  fun _ => decidable_of_iff _ CongruenceSubgroup.Gamma_mem.symm

/-- Membership in the whole group is decidable. -/
instance : DecidablePred (· ∈ (⊤ : Subgroup SL(2, ℤ))) := fun g => .isTrue (Subgroup.mem_top g)

/-- Membership in the intersection of two subgroups is decidable. -/
instance (Γ Δ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] [DecidablePred (· ∈ Δ)] :
    DecidablePred (· ∈ Γ ⊓ Δ) := fun _ => decidable_of_iff _ Subgroup.mem_inf.symm

/-- The matrices of the tiles of a fundamental domain of `Γ`, among the products of at most `depth`
generators. -/
def domainTiles (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ := 12) :
    List (Mob ℤ) := cosets (inSubgroup Γ) depth

/-! ### Elements of a picture -/

/-- The segments of a path. -/
def segsOf {P : Type} : Picture.Path P → List (Seg P)
  | .segs ss _ => ss
  | _ => []

/-- The elements that draw the tiles with the outlines `outlines`: first the region, tinted, then
each outline as a thin line. When `ok` is false, the picture has a problem, for the reason `why`. -/
def drawTiles (ok : Bool) (outlines : List (Picture.Path (Coord (QSqrt 3))))
    (why : String := "the tiles do not cover it: give a larger depth") : Elem (QSqrt 3) :=
  .scope {} (Picture.Impl.checked ok s!"a fundamental domain of the subgroup ({why})"
      (.segs (outlines.flatMap segsOf)) { stroked := some false, fill := some (.flat (.accent 0)) }
    :: outlines.map fun p => (Picture.draw p).thin)

/-- A fundamental domain of the subgroup `Γ` in the upper half-plane. A tile that goes to infinity
is cut at the height `top`. When `top` is not more than 1, or when products of at most `depth`
generators do not give all tiles, the picture has a problem. -/
def drawDomain (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ := 12)
    (top : QSqrt 3 := ⟨2, 0⟩) : Elem (QSqrt 3) :=
  let outlines := (domainTiles Γ depth).map fun m => UHP.polygonPath (tile m) top
  if Scalar.pos (top - ⟨1, 0⟩) then
    drawTiles (isDomain (inSubgroup Γ) (domainTiles Γ depth)) outlines
  else drawTiles false outlines "the height of the cut is not more than 1: give a larger top"

/-- A fundamental domain of the subgroup `Γ` in the disk (`Modular.drawDomain`). -/
def drawDomainDisk (Γ : Subgroup SL(2, ℤ)) [DecidablePred (· ∈ Γ)] (depth : ℕ := 12) :
    Elem (QSqrt 3) :=
  drawTiles (isDomain (inSubgroup Γ) (domainTiles Γ depth))
    ((domainTiles Γ depth).map fun m => Disk.polygonPath (tileDisk m))

end Modular

end PILean.Hyperbolic
