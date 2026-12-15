/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Decode
import PILeanTest.VisibilityChecks

/-!
# Pictures rebuilt from the kernel's term

The checks of `PILean.Trust.Decode`, run where this module is compiled:

* **Faithful.** Each picture of the gallery of the render check (`VisibilityChecks.gallery`: the
  sample pictures, the range pictures and the chain of 449 elements), each attack and each picture
  that is partly covered, rebuilt from the kernel's term of the list that holds it, equals the value
  of its compiled code. So does a picture over `ℚ(√2)`.
* **Refused.** A picture over `Float`, a picture drawn with an instance of `Scalar` that is not
  PILean's, a value that reaches an opaque constant, a term whose constructor is of another type,
  and a value that needs more reductions than the decoding allows give an error that says so.

## Main definitions

* `qPicture`, `opaqueRat`, `opaquePicture`, `floatPicture`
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

/-- info: "the audit rebuilds pictures over Rat and ℚ(√d); this one is over Float" -/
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

end PILeanTest.DecodeChecks
