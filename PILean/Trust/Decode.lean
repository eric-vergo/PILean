/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import PILean.Exact.RealCyc
import PILean.Picture
import PILean.Picture.Visibility

/-!
# A picture rebuilt from the kernel's term of its value

The audit draws a picture without running any code of the project that declares it. The compiled
code in a project's `.olean` files is not tied to the values that the kernel checked: a command of
the project can replace it. So `Decode.rebuild` asks the kernel to reduce the figure's value
(`Lean.Kernel.whnf`), one constructor at a time, and builds the picture from the constructors that
the kernel gives: those of PILean's types of pictures (`Picture`, `Elem`, the styles, the colors)
and of Lean's types of data (`Nat`, `Int`, `Rat`, `String`, `Bool`, `List`, `Option`, `Prod`,
`Array`, `ByteArray`, `UInt8`), with the literals of numbers and strings. The decoders of PILean's
types are made from their declarations (`derive_kernel_decoders`), one branch for each constructor.

A term whose head is another constant, a term that the kernel does not reduce to a constructor, and
a value that needs more than `maxSteps` reductions give an error, and the audit then does not
establish the label. The project's definitions are unfolded only by the kernel: none of the
project's compiled code runs, and the kernel of the Lean that PILean pins evaluates no compiled code
(that Lean has no `Lean.reduceBool`).

The audit draws pictures over `Rat`, over `ℚ(√d)` (`PILean.Exact.QSqrt`) and over the fields of the
regular polygons (`PILean.Exact.RealCyc m`) with PILean's instances of `Scalar` and `Approx`; a
picture over another field is an error here. Of a field `RealCyc m` the audit reads the number `m`
alone: it computes the polynomial of the field itself. Each number of such a picture must be a list
in normal form (`RealCyc.isNormal`), because the tests for zero and for a positive number are right
only for these.

## Main definitions

* `Decode.M`, `Decode.Dec`, `Decode.whnf`, `Decode.ctor`, `Decode.maxSteps`
* `Decode.nat`, `Decode.int`, `Decode.rat`, `Decode.string`, `Decode.bool`, `Decode.uint8`,
  `Decode.byteArray`, `Decode.list`, `Decode.array`, `Decode.option`, `Decode.prod`,
  `Decode.qsqrt`, `Decode.realCyc`, `Decode.maxCyc`
* `derive_kernel_decoders`
* `Decode.Rebuilt`, `Decode.rebuild`, `Decode.Rebuilt.visibility`
-/

namespace PILean.Trust.Decode

open Lean Meta

/-- The most reductions of the kernel that one decoding asks for (`whnf`). -/
def maxSteps : Nat := 4000000

/-- A decoding: the environment whose constants the kernel unfolds, the number of reductions left,
and the error that stops it. -/
abbrev M := ReaderT Environment (StateT Nat (Except String))

/-- A decoder of the values of `α` from closed terms of the type `α`. -/
abbrev Dec (α : Type) := Expr → M α

/-- A decoder that decodes nothing, for the decoders that are `partial`. -/
instance {α : Type} : Inhabited (Dec α) := ⟨fun _ => throw "no decoder"⟩

/-- The decoding `m` in the environment `env`, with `maxSteps` reductions. -/
def run {α : Type} (env : Environment) (m : M α) : Except String α :=
  (m.run env).run' maxSteps

/-- The term `e` reduced by the kernel to its weak head normal form, as one step. -/
def whnf (e : Expr) : M Expr := do
  let n ← get
  if n == 0 then throw "the value needs more reductions of the kernel than a decoding takes"
  set (n - 1)
  match Kernel.whnf (← read) {} e with
  | .ok r => pure r
  | .error _ => throw "the kernel refused to reduce a term of the value"

/-- The constant at the head of `e`, for a message. -/
def headName (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => n.toString
  | .lit _ => "a literal"
  | _ => "a term whose head is not a constant"

/-- The constructor of the inductive type `ind` at the head of `e` reduced by the kernel, and its
arguments after the parameters of the type. Any other head is an error. -/
def ctor (ind : Name) (e : Expr) : M (Name × Array Expr) := do
  let r ← whnf e
  let refuse : M (Name × Array Expr) :=
    throw s!"a value of {ind} reduces to {headName r}, not to a constructor of {ind}"
  let .const c _ := r.getAppFn | refuse
  let some (.ctorInfo ci) := (← read).find? c | refuse
  unless ci.induct == ind do
    throw s!"a value of {ind} reduces to {headName r}, not to a constructor of {ind}"
  let args := r.getAppArgs
  unless args.size == ci.numParams + ci.numFields do
    throw s!"the constructor {c} has {args.size} arguments, not {ci.numParams + ci.numFields}"
  return (c, args.extract ci.numParams args.size)

/-! ### Lean's types of data -/

/-- A natural number: a literal, or `Nat.zero` and `Nat.succ`. -/
partial def nat : Dec Nat := fun e => do
  let r ← whnf e
  if let .lit (.natVal n) := r then return n
  if r.isConstOf ``Nat.zero then return 0
  if r.isAppOfArity ``Nat.succ 1 then return (← nat r.appArg!) + 1
  throw s!"a natural number reduces to {headName r}"

/-- A Boolean. -/
def bool : Dec Bool := fun e => do
  let (c, _) ← ctor ``Bool e
  return c == ``Bool.true

/-- An integer. -/
def int : Dec Int := fun e => do
  let (c, a) ← ctor ``Int e
  let n ← nat (a.getD 0 default)
  return if c == ``Int.ofNat then .ofNat n else .negSucc n

/-- A rational number, which must be in lowest terms with a denominator that is not zero, as the
kernel's term proves. -/
def rat : Dec Rat := fun e => do
  let (_, a) ← ctor ``Rat e
  let num ← int (a.getD 0 default)
  let den ← nat (a.getD 1 default)
  if h : den ≠ 0 then
    if h' : Nat.gcd num.natAbs den = 1 then return ⟨num, den, h, h'⟩
  throw s!"a rational number {num}/{den} that is not in lowest terms"

/-- A byte. -/
def uint8 : Dec UInt8 := fun e => do
  let (_, a) ← ctor ``UInt8 e
  let (_, b) ← ctor ``BitVec (a.getD 0 default)
  let (_, f) ← ctor ``Fin (b.getD 0 default)
  let n ← nat (f.getD 0 default)
  if n < 256 then return n.toUInt8 else throw s!"a byte of the value {n}"

/-- A list, cell after cell. -/
def list {α : Type} (d : Dec α) : Dec (List α) := fun e => do
  let mut out : Array α := #[]
  let mut cur := e
  repeat
    let (c, a) ← ctor ``List cur
    if c == ``List.nil then return out.toList
    out := out.push (← d (a.getD 0 default))
    cur := a.getD 1 default
  return out.toList

/-- An array. -/
def array {α : Type} (d : Dec α) : Dec (Array α) := fun e => do
  let (_, a) ← ctor ``Array e
  return (← list d (a.getD 0 default)).toArray

/-- A byte array. -/
def byteArray : Dec ByteArray := fun e => do
  let (_, a) ← ctor ``ByteArray e
  return ⟨← array uint8 (a.getD 0 default)⟩

/-- A string: a literal, or the bytes of its constructor, which must be UTF-8. -/
def string : Dec String := fun e => do
  let r ← whnf e
  if let .lit (.strVal s) := r then return s
  let (_, a) ← ctor ``String r
  match String.fromUTF8? (← byteArray (a.getD 0 default)) with
  | some s => return s
  | none => throw "a string whose bytes are not UTF-8"

/-- An optional value. -/
def option {α : Type} (d : Dec α) : Dec (Option α) := fun e => do
  let (c, a) ← ctor ``Option e
  if c == ``Option.none then return none
  return some (← d (a.getD 0 default))

/-- A pair. -/
def prod {α β : Type} (d : Dec α) (d' : Dec β) : Dec (α × β) := fun e => do
  let (_, a) ← ctor ``Prod e
  return (← d (a.getD 0 default), ← d' (a.getD 1 default))

/-- A number of `ℚ(√d)`. -/
def qsqrt (d : Nat) : Dec (PILean.Exact.QSqrt d) := fun e => do
  let (_, a) ← ctor ``PILean.Exact.QSqrt e
  return ⟨← rat (a.getD 0 default), ← rat (a.getD 1 default)⟩

/-- The largest `m` for which the audit rebuilds pictures over `RealCyc m`. The time to draw a
number grows with the degree of the field, and so with `m`, which the author of a picture chooses. A
regular polygon with `n` corners needs `m = 4 * n` at most. -/
def maxCyc : Nat := 1024

/-- A number of `RealCyc m`: a list of rational numbers in normal form, for a field of the degree
`degree` (`RealCyc.degree m`, which the caller computes one time for a picture). -/
def realCyc (m degree : Nat) : Dec (PILean.Exact.RealCyc m) := fun e => do
  let (_, a) ← ctor ``PILean.Exact.RealCyc e
  let l ← list rat (a.getD 0 default)
  if l.length > degree then
    throw s!"a number of RealCyc {m} with {l.length} coefficients, more than the degree {degree}"
  if l.getLast? == some 0 then
    throw s!"a number of RealCyc {m} whose last coefficient is zero"
  return ⟨l⟩

/-- The decoders of Lean's types of data, by the name of the type. Each takes the decoders of the
type's arguments. -/
def baseDecoders : List (Name × String) :=
  [(``Nat, "PILean.Trust.Decode.nat"), (``Int, "PILean.Trust.Decode.int"),
    (``Rat, "PILean.Trust.Decode.rat"), (``String, "PILean.Trust.Decode.string"),
    (``Bool, "PILean.Trust.Decode.bool"), (``UInt8, "PILean.Trust.Decode.uint8"),
    (``ByteArray, "PILean.Trust.Decode.byteArray"), (``List, "PILean.Trust.Decode.list"),
    (``Array, "PILean.Trust.Decode.array"), (``Option, "PILean.Trust.Decode.option"),
    (``Prod, "PILean.Trust.Decode.prod")]

/-! ### The decoders of PILean's types -/

/-- The name of the decoder of the inductive type `t` that `derive_kernel_decoders` declares. -/
def decoderName (t : Name) : Name := `PILean.Trust.Decode.gen ++ t

/-- The inductive types other than Lean's types of data (`baseDecoders`) at the heads of the type
`ty` and of its arguments, after reducible definitions are unfolded (`Turn` is `Rat`). -/
partial def typeHeads (ty : Expr) : MetaM (Array Name) := do
  let ty ← whnfR ty
  let .const h _ := ty.getAppFn | return #[]
  let inner ← ty.getAppArgs.foldlM (fun acc a => return acc ++ (← typeHeads a)) #[]
  return if (baseDecoders.lookup h).isSome then inner else inner.push h

/-- The inductive types whose values a value of `root` holds: `root`, and the types of the fields
of their constructors, other than Lean's types of data. A field that is a proof, and a parameter
that is not a type, are errors. -/
partial def typeClosure (root : Name) : MetaM (Array Name) := do
  let mut seen : Array Name := #[]
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let t := todo.back!
    todo := todo.pop
    if seen.contains t then continue
    seen := seen.push t
    let .inductInfo ii ← getConstInfo t | throwError "{t} is not an inductive type"
    for c in ii.ctors do
      let ci ← getConstInfoCtor c
      let heads ← forallTelescope ci.type fun xs _ => do
        let mut hs : Array Name := #[]
        for i in [0:xs.size] do
          let ty ← inferType xs[i]!
          if i < ci.numParams then
            unless ty.isType do throwError "{t} has a parameter that is not a type"
          else
            if ← isProp ty then throwError "the constructor {c} has a field that is a proof"
            hs := hs ++ (← typeHeads ty)
        return hs
      todo := todo ++ heads
  return seen

/-- The text of the decoder of the type `ty`, in which the parameters `params` of the type being
decoded have the decoders `d0`, `d1`, …. -/
partial def decoderText (params : Array Expr) (ty : Expr) : MetaM String := do
  if let some i := params.findIdx? (· == ty) then return s!"d{i}"
  let ty ← whnfR ty
  if let some i := params.findIdx? (· == ty) then return s!"d{i}"
  let .const h _ := ty.getAppFn | throwError "no decoder for the type {ty}"
  let args ← ty.getAppArgs.mapM (decoderText params)
  let f := match baseDecoders.lookup h with
    | some f => f
    | none => s!"{decoderName h}"
  return if args.isEmpty then f else s!"({f} {" ".intercalate args.toList})"

/-- The text of the decoder of the inductive type `t`: for each constructor, the constructor applied
to its fields, each decoded with the decoder of its type. -/
def decoderDef (t : Name) : MetaM String := do
  let ii ← getConstInfoInduct t
  let ps := (List.range ii.numParams).map fun i => s!"α{i}"
  let binders := if ps.isEmpty then "" else
    s!"\{{" ".intercalate ps} : Type} " ++
      " ".intercalate ((List.range ii.numParams).map fun i =>
        s!"(d{i} : PILean.Trust.Decode.Dec α{i})")
  let tyArgs := " ".intercalate ps
  let mut branches : Array String := #[]
  for c in ii.ctors do
    let ci ← getConstInfoCtor c
    let fields ← forallTelescope ci.type fun xs _ => do
      let params := xs.extract 0 ci.numParams
      let mut out : Array String := #[]
      for i in [ci.numParams:xs.size] do
        let d ← decoderText params (← inferType xs[i]!)
        out := out.push s!"(← {d} (a.getD {i - ci.numParams} default))"
      return out
    let app := s!"@_root_.{c} {tyArgs} {" ".intercalate fields.toList}"
    branches := branches.push s!"if c == `{c} then return {app}"
  let body := "\n    else ".intercalate branches.toList
  return s!"/-- The decoder of `{t}` from the kernel's terms (`derive_kernel_decoders`). -/
partial def {decoderName t} {binders}:
    PILean.Trust.Decode.Dec (_root_.{t} {tyArgs}) := fun e => do
  let (c, a) ← PILean.Trust.Decode.ctor `{t} e
  {body}
    else throw s!\"a value of {t} has the constructor \{c}, which PILean does not decode\""

/-- `derive_kernel_decoders T` declares a decoder (`Decode.Dec`) for the inductive type `T` and for
each inductive type whose values a value of `T` holds (`typeClosure`), named
`PILean.Trust.Decode.gen.<type>`. Each decoder asks the kernel for the constructor of a term
(`ctor`) and decodes its fields with the decoders of their types. -/
elab "derive_kernel_decoders " root:ident : command => do
  let src ← Elab.Command.liftTermElabM do
    let root ← Elab.realizeGlobalConstNoOverloadWithInfo root
    let types ← typeClosure root
    let defs ← types.mapM fun t => (decoderDef t : MetaM String)
    return "mutual\n" ++ "\n\n".intercalate defs.toList ++ "\nend"
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => Elab.Command.elabCommand stx
  | .error e => throwError "the decoders do not parse: {e}"

end PILean.Trust.Decode

derive_kernel_decoders PILean.Picture

namespace PILean.Trust.Decode

open Lean

/-! ### The picture of a figure -/

/-- A picture rebuilt from the kernel's term, with the field of its numbers. -/
inductive Rebuilt where
  /-- A picture over `Rat`. -/
  | rat (pic : Picture Rat)
  /-- A picture over `ℚ(√d)`, for a `d` that is not a square. -/
  | qsqrt (d : Nat) (h : PILean.Exact.QSqrt.NonSquare d) (pic : Picture (PILean.Exact.QSqrt d))
  /-- A picture over the field `RealCyc m` of the regular polygons, its numbers in normal form. -/
  | realCyc (m : Nat) (pic : Picture (PILean.Exact.RealCyc m))

/-- The picture that is the value `value` of the type `Picture k`, rebuilt from the kernel's term,
when PILean draws it with the instances `sInst` of `Scalar k` and `aInst` of `Approx k` (the
arguments of `PILean.Trust.instToOutputsPicture`). The field must be `Rat`, `ℚ(√d)` or `RealCyc m`
for an `m` of at most `maxCyc`, and the instances PILean's for it. -/
def rebuild (env : Environment) (k sInst aInst value : Expr) : Except String Rebuilt := run env do
  let k' ← whnf k
  if k'.isConstOf ``Rat then
    unless sInst.isConstOf ``PILean.Picture.instScalarRat &&
        aInst.isConstOf ``PILean.Picture.instApproxRat do
      throw "the picture is drawn with instances of Scalar or Approx that are not PILean's"
    return .rat (← gen.PILean.Picture rat value)
  if k'.isAppOfArity ``PILean.Exact.QSqrt 1 then
    let d ← nat k'.appArg!
    unless sInst.isAppOfArity ``PILean.Picture.instScalarQSqrtOfNonSquare 2 &&
        aInst.isAppOfArity ``PILean.Picture.instApproxQSqrt 1 do
      throw "the picture is drawn with instances of Scalar or Approx that are not PILean's"
    if h : PILean.Exact.QSqrt.isSquare d = false then
      return .qsqrt d ⟨h⟩ (← gen.PILean.Picture (qsqrt d) value)
    throw s!"the picture is over ℚ(√{d}), and {d} is a square"
  if k'.isAppOfArity ``PILean.Exact.RealCyc 1 then
    let m ← nat k'.appArg!
    unless sInst.isAppOfArity ``PILean.Exact.RealCyc.instScalar 1 &&
        aInst.isAppOfArity ``PILean.Exact.RealCyc.instApprox 1 do
      throw "the picture is drawn with instances of Scalar or Approx that are not PILean's"
    if m > maxCyc then
      throw s!"the picture is over RealCyc {m}, and the audit rebuilds pictures over RealCyc m \
        for m up to {maxCyc}"
    return .realCyc m (← gen.PILean.Picture (realCyc m (PILean.Exact.RealCyc.degree m)) value)
  throw s!"the audit rebuilds pictures over Rat, ℚ(√d) and RealCyc m; this one is over \
    {headName k'}"

/-- The marks of the rebuilt picture that are not seen (`PILean.Picture.visibility`). -/
def Rebuilt.visibility : Rebuilt → List String
  | .rat pic => pic.visibility
  | .qsqrt d h pic => haveI : PILean.Exact.QSqrt.NonSquare d := h; pic.visibility
  | .realCyc _ pic => pic.visibility

end PILean.Trust.Decode
