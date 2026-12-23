/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILean.Trust.Decode
import PILeanTest.VisibilityChecks

/-!
# Pictures rebuilt from the kernel's term

The checks of `PILean.Trust.Decode`, run where this module is compiled:

* **Faithful.** Each picture of the gallery of the render check (`VisibilityChecks.gallery`: the
  sample pictures, the range pictures and the chain of 449 elements), each attack and each picture
  that is partly covered, rebuilt from the kernel's term of the list that holds it, equals the value
  of its compiled code. So do a picture over `ℚ(√2)` and a regular heptagon with two diagonals over
  `RealCyc 28`; for the heptagon the build's check of its compiled code finds no problem
  (`compiledPictureProblem?`).
* **Refused.** A picture over `Float`, a picture drawn with an instance of `Scalar` that is not
  PILean's, a value that reaches an opaque constant, a term whose constructor is of another type,
  and a value that needs more reductions than the decoding allows give an error that says so. So do
  a picture over `RealCyc m` with an instance of the author, one with a list that is not in normal
  form (a last coefficient that is zero, or more coefficients than the degree of the field) and one
  over a field whose `m` is too large. The build's check finds a heptagon whose compiled code a
  command replaced.

## Main definitions

* `qPicture`, `opaqueRat`, `opaquePicture`, `floatPicture`
* `heptagon`, `bareHeptagon`, `replaced`, `zeroLast`, `tooLong`, `hugeField`
-/

namespace PILeanTest.DecodeChecks

open Lean Meta PILean PILean.Picture PILean.Trust

/-- A picture over `ℚ(√2)`. -/
def qPicture : Picture (PILean.Exact.QSqrt 2) where
  unit := some 10
  elems := [segment at(0, 0) at(⟨0, 1⟩, 2)]

/-- A number that the kernel does not unfold. -/
opaque opaqueRat : Rat

/-- A picture whose segment ends at that number. -/
def opaquePicture : Picture Rat where
  elems := [segment at(0, 0) (.pt (opaqueRat, 1))]

/-- A picture over `Float`. -/
def floatPicture : Picture Float where
  elems := [segment at(0, 0) at(1.5, 2)]

/-- The pictures of the list `n` rebuilt from the kernel's term equal the list `v`. -/
def sameAsCompiled (n : Name) (v : List (String × Picture Rat)) : MetaM Bool := do
  let r := Decode.run (← getEnv) (Decode.list (Decode.prod Decode.string
    (Decode.gen.PILean.Picture Decode.rat)) (mkConst n))
  return match r with
    | .ok ps => ps == v
    | .error _ => false

/-- info: true -/
#guard_msgs in
#eval sameAsCompiled ``PILeanTest.VisibilityChecks.gallery PILeanTest.VisibilityChecks.gallery

/-- info: true -/
#guard_msgs in
#eval sameAsCompiled ``PILeanTest.VisibilityChecks.attacks PILeanTest.VisibilityChecks.attacks

/-- info: true -/
#guard_msgs in
#eval sameAsCompiled ``PILeanTest.VisibilityChecks.partly PILeanTest.VisibilityChecks.partly

/-- The error of `Decode.rebuild` for the picture `fig` over the field `k`, drawn with the
instances `s` and `a`, or `ok` and whether the rebuilt picture equals `v`. -/
def rebuildText (k s a : Expr) (fig : Name) (same : Decode.Rebuilt → Bool) : MetaM String := do
  return match Decode.rebuild (← getEnv) k s a (mkConst fig) with
    | .ok p => s!"ok {same p}"
    | .error e => e

/-- The field `ℚ(√2)` and PILean's instances for it, as `instToOutputsPicture` takes them. -/
def qArgs : Expr × Expr × Expr :=
  let two := mkNatLit 2
  (mkApp (mkConst ``PILean.Exact.QSqrt) two,
    mkApp2 (mkConst ``PILean.Picture.instScalarQSqrtOfNonSquare) two (mkConst ``True.intro),
    mkApp (mkConst ``PILean.Picture.instApproxQSqrt) two)

/-- info: "ok true" -/
#guard_msgs in
#eval rebuildText qArgs.1 qArgs.2.1 qArgs.2.2 ``qPicture fun
  | .qsqrt 2 _ p => p == qPicture
  | _ => false

/-- info: "ok true" -/
#guard_msgs in
#eval rebuildText (mkConst ``Rat) (mkConst ``PILean.Picture.instScalarRat)
  (mkConst ``PILean.Picture.instApproxRat) ``PILeanTest.VisibilityChecks.clean fun
  | .rat p => p == PILeanTest.VisibilityChecks.clean
  | _ => false

/-- info: "the audit rebuilds pictures over Rat, ℚ(√d) and RealCyc m; this one is over Float" -/
#guard_msgs in
#eval rebuildText (mkConst ``Float) (mkConst ``PILean.Picture.instScalarFloat)
  (mkConst ``PILean.Picture.instApproxFloat) ``floatPicture fun _ => true

/-- info: "the picture is drawn with instances of Scalar or Approx that are not PILean's" -/
#guard_msgs in
#eval rebuildText (mkConst ``Rat) (mkConst ``PILean.Picture.instScalarFloat)
  (mkConst ``PILean.Picture.instApproxRat) ``PILeanTest.VisibilityChecks.clean fun _ => true

/--
info: "a value of Rat reduces to PILeanTest.DecodeChecks.opaqueRat, not to a constructor of Rat"
-/
#guard_msgs in
#eval rebuildText (mkConst ``Rat) (mkConst ``PILean.Picture.instScalarRat)
  (mkConst ``PILean.Picture.instApproxRat) ``opaquePicture fun _ => true

/-- info: "a value of Rat reduces to Bool.true, not to a constructor of Rat" -/
#guard_msgs in
#eval show MetaM String from do
  return match Decode.run (← getEnv) (Decode.rat (mkConst ``Bool.true)) with
    | .ok _ => "ok"
    | .error e => e

/-- info: "the value needs more reductions of the kernel than a decoding takes" -/
#guard_msgs in
#eval show MetaM String from do
  let r := ((Decode.gen.PILean.Picture Decode.rat (mkConst ``PILeanTest.PictureKernel.chain)).run
    (← getEnv)).run' 50
  return match r with
    | .ok _ => "ok"
    | .error e => e

/-! ### The field of the regular polygons -/

open PILean.Exact in
/-- The regular heptagon with two of its diagonals and the point where they meet. -/
def heptagon : Picture (PolygonField 7) where
  elems :=
    let v k := vertex (K := PolygonField 7) 7 k
    [polygon ((List.range 7).map fun k => .pt (v k)),
      segment (.pt (v 0)) (.pt (v 2)) |>.named "a", segment (.pt (v 1)) (.pt (v 3)) |>.named "b",
      dot (.meet "a" "b")]

/-- The heptagon, whose compiled code the command below replaces. -/
@[noinline] def replaced : Picture (PILean.Exact.PolygonField 7) := heptagon

/-- What the replaced code gives: the heptagon without its diagonals. -/
def bareHeptagon : Picture (PILean.Exact.PolygonField 7) where
  elems := heptagon.elems.take 1

run_cmd Lean.Elab.Command.liftCoreM do
  let some d := Lean.IR.findEnvDecl (← getEnv) ``bareHeptagon | throwError "no compiled code"
  let d' : Lean.IR.Decl := match d with
    | .fdecl _ xs ty b info => .fdecl ``replaced xs ty b info
    | x => x
  modifyEnv (Lean.IR.declMapExt.addEntry · d')

/-- A segment to a point whose abscissa is zero, written as a list that ends with zero. -/
def zeroLast : Picture (PILean.Exact.RealCyc 28) where
  elems := [segment at(1, 1) at(⟨[0]⟩, 0)]

/-- A segment to a point whose abscissa has seven coefficients, in a field of the degree 6. -/
def tooLong : Picture (PILean.Exact.RealCyc 28) where
  elems := [segment at(1, 1) at(⟨[0, 0, 0, 0, 0, 0, 1]⟩, 0)]

/-- A picture over a field whose `m` is larger than the audit takes. -/
def hugeField : Picture (PILean.Exact.RealCyc 5000) where
  elems := []

/-- An instance of `Scalar` of the author, in which every number is positive. -/
@[instance_reducible] def positiveScalar : Scalar (PILean.Exact.RealCyc 28) :=
  { PILean.Exact.RealCyc.instScalar with pos := fun _ => true }

/-- The field `RealCyc m` and PILean's instances for it, as `instToOutputsPicture` takes them. -/
def cArgs (m : Expr) : Expr × Expr × Expr :=
  (mkApp (mkConst ``PILean.Exact.RealCyc) m, mkApp (mkConst ``PILean.Exact.RealCyc.instScalar) m,
    mkApp (mkConst ``PILean.Exact.RealCyc.instApprox) m)

/-- The error of `Decode.rebuild` for the picture `fig` over `RealCyc 28`, or `ok` and whether the
rebuilt picture equals `v`. -/
def cycText (fig : Name) (v : Picture (PILean.Exact.RealCyc 28)) : MetaM String :=
  let (k, s, a) := cArgs (mkNatLit 28)
  rebuildText k s a fig fun
    | .realCyc 28 p => p == v
    | _ => false

/-- info: "ok true" -/
#guard_msgs in
#eval cycText ``heptagon heptagon

/-- info: none -/
#guard_msgs in
#eval compiledPictureProblem? ``heptagon

-- the rebuilt picture is the kernel's, not that of the replaced code
/-- info: "ok true" -/
#guard_msgs in
#eval cycText ``replaced heptagon

/-- info: "ok false" -/
#guard_msgs in
#eval cycText ``replaced bareHeptagon

/-- info: some "its compiled code gives another picture than the kernel's term of its value" -/
#guard_msgs in
#eval compiledPictureProblem? ``replaced

/-- info: "the picture is drawn with instances of Scalar or Approx that are not PILean's" -/
#guard_msgs in
#eval rebuildText (cArgs (mkNatLit 28)).1 (mkConst ``positiveScalar)
  (cArgs (mkNatLit 28)).2.2 ``heptagon fun _ => true

/-- info: "a number of RealCyc 28 whose last coefficient is zero" -/
#guard_msgs in
#eval cycText ``zeroLast zeroLast

/-- info: "a number of RealCyc 28 with 7 coefficients, more than the degree 6" -/
#guard_msgs in
#eval cycText ``tooLong tooLong

/--
info: some "its value cannot be rebuilt from the kernel's term: a number of RealCyc 28 whose last coefficient is zero"
-/
#guard_msgs in
#eval compiledPictureProblem? ``zeroLast

/--
info: "the picture is over RealCyc 5000, and the audit rebuilds pictures over RealCyc m for m up to 1024"
-/
#guard_msgs in
#eval rebuildText (cArgs (mkNatLit 5000)).1 (cArgs (mkNatLit 5000)).2.1
  (cArgs (mkNatLit 5000)).2.2 ``hugeField fun _ => true

/-- The decoder refuses exactly the lists that are not in normal form. -/
def normalAgrees : MetaM Bool := do
  let lists : List (List Rat) := [[], [0], [1], [0, 1], [1, 0], [0, 0, 0, 0, 0, 1 / 2],
    [1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0]]
  lists.allM fun l => do
    let e := mkApp2 (mkConst ``PILean.Exact.RealCyc.mk) (mkNatLit 28) (toExprRats l)
    let r := Decode.run (← getEnv) (Decode.realCyc 28 (PILean.Exact.RealCyc.degree 28) e)
    let normal := (⟨l⟩ : PILean.Exact.RealCyc 28).isNormal
    return match r with
      | .ok x => normal && x.coeffs == l
      | .error _ => !normal
where
  /-- A list of rational numbers as a term. -/
  toExprRats : List Rat → Expr
    | [] => mkApp (mkConst ``List.nil [0]) (mkConst ``Rat)
    | q :: l => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Rat)
      (mkApp2 (mkConst ``mkRat) (toExpr q.num) (mkNatLit q.den)) (toExprRats l)

/-- info: true -/
#guard_msgs in
#eval normalAgrees

end PILeanTest.DecodeChecks
