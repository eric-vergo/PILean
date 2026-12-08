/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# What a standing rests on, for the kernel

`pilean-audit` sends to the kernel again every declaration that a figure's standing rests on. It
starts from a base environment that holds only the modules of Lean's own libraries, of PILean's
library and of the roots that the auditor takes as given (`--trust`). The constants to check are
the closure of a set of roots (`auditClosure`): the figure, the theorems of its standing, the
instance that draws it and the instances that showed a type to have an element. The closure
follows the type and the value of each constant, proofs included, and every declaration that comes
with an inductive type, whatever package declares them. It stops at the constants of the base.
`Lean.Kernel.Environment.replay` then adds them in the order of their dependencies, and the kernel
checks each one.

A constant of the closure that is unsafe or `partial` is refused before the kernel sees it: no
declaration that a standing can rest on uses one, and the kernel does not check them.

`kernelAxioms` collects the axioms of a constant again from the checked environment, walking the
constants themselves. It does not read the axioms that a module records for its declarations.

## Main definitions

* `auditClosure`, `kernelAxioms`
-/

open Lean

namespace PILean.Trust

/-- The constants that `info` names: those of its type and its value (a proof included), the
inductive types of a constructor or a recursor, and the types, constructors and recursors of the
mutual block of an inductive type. -/
def closureStep (info : ConstantInfo) : Array Name :=
  let own := info.type.getUsedConstants ++
    ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  match info with
  | .inductInfo v => own ++ v.all.toArray ++ v.ctors.toArray ++ v.all.toArray.map mkRecName
  | .ctorInfo v => own.push v.induct
  | .recInfo v => own ++ v.all.toArray
  | _ => own

/-- The constants of `env` that the roots rest on, outside the base `base`: the closure of the
roots by `closureStep`, stopping at every constant that `base` holds. The reason for a refusal is
given instead when a constant of the closure is not declared, is unsafe or is `partial`. A
recursor that `env` does not hold is left to the kernel, which makes it with its type. -/
def auditClosure (env : Environment) (base : Kernel.Environment) (roots : Array Name) :
    Except String (Std.HashMap Name ConstantInfo) := Id.run do
  let mut out : Std.HashMap Name ConstantInfo := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  while true do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if (base.find? c).isSome then continue
    let some info := env.find? c |
      if c.isStr && c.getString! == "rec" then continue
      else return .error s!"{c}, which is not declared"
    if info.isUnsafe then return .error s!"{c}, which is unsafe: the kernel does not check it"
    if info.isPartial then return .error s!"{c}, which is partial: the kernel does not check it"
    out := out.insert c info
    for d in closureStep info do
      unless seen.contains d do todo := todo.push d
  return .ok out

/-- The axioms that the constant `c` depends on in the kernel environment `env`, sorted by name:
every axiom among the constants reached from `c` through types and values (`closureStep`). -/
def kernelAxioms (env : Kernel.Environment) (c : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[c]
  let mut out : Array Name := #[]
  while true do
    let some d := todo.back? | break
    todo := todo.pop
    if seen.contains d then continue
    seen := seen.insert d
    let some info := env.find? d | continue
    if info matches .axiomInfo _ then out := out.push d
    for e in closureStep info do
      unless seen.contains e do todo := todo.push e
  return out.qsort Name.lt

end PILean.Trust
