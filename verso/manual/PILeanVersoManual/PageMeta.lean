/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import Lean
import PILean.Trust.Attr
import PILeanVersoManual.PageData

/-!
# Collecting a figure's code from the environment

`figurePageData` computes, where `site_figures%` is elaborated, what a figure's page shows of the
Lean code (`FigurePageData`):

* the figure's declaration, and each theorem of its standing (`PILean.Trust.figureStanding`) with
  its statement as Lean prints it and the axioms it rests on (`Lean.collectAxioms`);
* the declarations *of the project* that the figure's value (and type) and the theorems'
  statements name, and those that these name in turn, to `codeDepth` levels, nearest first. A
  declaration is of the project when its module's first component is the figure module's (for
  `Example.Figures`, every module `Example.…`); a theorem is followed by its statement only,
  never by its proof. Constructors, recursors and projections count as their type; matchers,
  auxiliary recursors and other compiler-made names are left out. The first `codeInlineCap` are
  shown in full; the next `codeMoreCap` are listed by name, and how many more there were is said;
* the declarations of other packages (Lean, Mathlib, PILean, …) that the figure's value or a
  statement names directly, by name only (`externalCap`), leaving out instances and Lean's core
  library `Init` (`listedExternal`).
-/

namespace PILeanVerso

open Lean Meta PILean.Trust

/-- The module of a declaration, `none` for one of the module being elaborated. -/
def declModule? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The declaration a constant is shown as: the type of a constructor, a recursor or a
projection, the constant itself otherwise; `none` for names made by the compiler or the
elaborator that are not shown (matchers, auxiliary recursors, `noConfusion`, internal names). -/
def shownAs? (env : Environment) (n : Name) : Option Name :=
  if n.isInternal || isMatcherCore env n || isAuxRecursor env n || isNoConfusion env n then none
  else match env.find? n with
    | some (.ctorInfo c) => some c.induct
    | some (.recInfo r) => some r.getMajorInduct
    | some _ =>
      match env.getProjectionFnInfo? n with
      | some p => some p.ctorName.getPrefix
      | none => some n
    | none => none

/-- The kind of a declaration as a page names it. -/
def declKind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo _) => if isInstanceCore env n then "instance" else "def"
  | some (.opaqueInfo _) => if isInstanceCore env n then "instance" else "opaque"
  | some (.axiomInfo _) => "axiom"
  | some (.inductInfo _) => if isStructure env n then "structure" else "inductive"
  | _ => "def"

/-- `s` cut to `signatureCap` characters. -/
def capText (s : String) : String :=
  if s.length ≤ signatureCap then s else (s.take signatureCap).toString ++ " …"

/-- Parse the entire theorem with the generator's syntax. Use the end of the signature,
including all its terms, and check that the declaration value follows it. Local notation
may be unavailable here. In that case keep the entire command, including its proof. -/
def theoremHeader? (env : Environment) (source : String) : Option (Nat × Nat × String) := do
  let cmd ← (Parser.runParserCategory env `command source).toOption
  guard (cmd.isOfKind ``Parser.Command.declaration)
  let thm := cmd[1]
  guard (thm.isOfKind ``Parser.Command.theorem && thm[2].isOfKind ``Parser.Command.declSig)
  let start ← ((cmd[0].getArgs.extract 1).findSome? (·.getPos?)) <|> thm.getPos?
  let stop ← thm[2].getTailPos?
  let proofStart ← thm[3].getPos?
  guard (start < stop && stop ≤ proofStart && proofStart.byteIdx < source.utf8ByteSize)
  let text := String.Pos.Raw.extract source start stop
  return (start.byteIdx, stop.byteIdx, PILean.Sha256.hex (PILean.Sha256.hashString text))

/-- A declaration's place and signature, at the distance `depth`, reached through `via`. -/
def codeDecl (n : Name) (depth : Nat) (via : String := "") : MetaM CodeDecl := do
  let env ← getEnv
  let mod := (declModule? env n).getD env.mainModule
  let ranges ← findDeclarationRanges? n
  let signature ← try pure (capText (toString (← PrettyPrinter.ppSignature n).fmt))
    catch _ => pure ""
  let d : CodeDecl := {
    name := n.toString, module := mod.toString, file := moduleFile mod,
    line := (ranges.map (·.range.pos.line)).getD 0,
    column := (ranges.map (·.range.pos.column)).getD 0,
    endLine := (ranges.map (·.range.endPos.line)).getD 0,
    endColumn := (ranges.map (·.range.endPos.column)).getD 0,
    kind := declKind env n, signature, depth, via }
  let some fm ← moduleSource? mod | return d
  return { d with sourceHash := d.digest fm }

/-- Serialize the page with a separate range table. Bind each range to the checked
declaration, including its name and source digest. -/
def pageWithHeaders (env : Environment) (p : FigurePageData) : IO Json := do
  let headers ← p.theorems.mapM fun t => do
    let d := t.decl
    let fm? ← moduleSource? d.module.toName
    let header? := do
      let fm ← fm?
      guard (!d.sourceHash.isEmpty && d.digest fm == d.sourceHash)
      theoremHeader? env (d.source fm)
    return (d.name, d.sourceHash, header?)
  return (toJson p).setObjVal! "statementHeaders" (toJson headers)

/-- The constants a declaration names, for the search: a definition's type and value, a
theorem's statement only, an inductive type's constructors' types, an opaque constant's type. -/
def namedConstants (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.thmInfo t) => t.type.getUsedConstants
  | some (.inductInfo i) =>
    i.type.getUsedConstants ++ i.ctors.toArray.flatMap fun c =>
      ((env.find? c).map (·.type.getUsedConstants)).getD #[]
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- True if a declaration belongs to the project whose modules start with one of `roots`. -/
def inProject (env : Environment) (roots : Array Name) (n : Name) : Bool :=
  match declModule? env n with
  | some m => roots.contains m.getRoot
  | none => false

/-- True if a declaration of another package is listed on a page: not an instance (Lean inserts
those itself) and not of Lean's core library `Init` (equality, conjunction, numerals and the
like, which every statement uses). -/
def listedExternal (env : Environment) (n : Name) : Bool :=
  !isInstanceCore env n && match declModule? env n with
    | some m => m.getRoot != `Init
    | none => false

/-- The pins that `figure_pins%` wrote into the statement `type`: their number and each pin as Lean
prints it (at most `pinListCap`, each at most `signatureCap` characters). The pins are found by the
annotation `PILean.Trust.figurePinsKey` around the conjunction. -/
partial def statementPinsShown (type : Expr) : MetaM (Nat × Array String) := do
  let some e := type.find? fun e => match e with
      | .mdata d _ => (d.find PILean.Trust.figurePinsKey).isSome
      | _ => false
    | return (0, #[])
  let .mdata _ conj := e | return (0, #[])
  let rec split (e : Expr) : Array Expr :=
    match e.and? with
    | some (a, b) => #[a] ++ split b
    | none => if e.isConstOf ``True then #[] else #[e]
  let eqs := split conj.consumeMData
  let shown ← (eqs.extract 0 pinListCap).mapM fun p => do
    return capText (toString (← ppExpr p))
  return (eqs.size, shown)

/-- What a figure's page shows of the Lean code, for the registered figure `r` whose standing is
`s` and whose theorems are the declarations `names`, as the classification gives them
(`PILean.Trust.figureStandingDecls`: a private theorem's standing records the name that its
declaration gives it, and `names` holds its full name). See the module doc. -/
def figurePageData (r : FigureRecord) (s : Standing) (names : Array Name) :
    MetaM FigurePageData := do
  let env ← getEnv
  let roots := #[r.module.getRoot]
  let figure := { ← codeDecl r.decl 0 with sourceHash := r.sourceHash }
  let theorems ← (s.theorems.zip names).mapM fun (t, n) => do
    let statement ← try pure (toString (← ppExpr (← getConstInfo n).type))
      catch _ => pure ""
    let axioms := (← collectAxioms n).map (·.toString) |>.qsort (· < ·)
    let (pinCount, pins) ← statementPinsShown (← getConstInfo n).type
    return { decl := { ← codeDecl n 0 with name := t }, statement, axioms, pins, pinCount :
      TheoremInfo }
  -- breadth first from the figure and the theorems' statements
  let start := (namedConstants env r.decl).map (·, r.decl) ++
    names.flatMap fun n => (namedConstants env n).map (·, n)
  let mut seen : Std.HashSet Name := names.foldl (·.insert ·)
    (({} : Std.HashSet Name).insert r.decl)
  let mut found : Array (Name × Nat × Name) := #[]
  let mut external : Array ExternalName := #[]
  let mut externalAll := 0
  let mut frontier := start
  for depth in [1:codeDepth + 1] do
    let mut next : Array (Name × Name) := #[]
    for (c, via) in frontier do
      let some d := shownAs? env c | continue
      if seen.contains d then continue
      seen := seen.insert d
      if inProject env roots d then
        found := found.push (d, depth, via)
        next := next ++ (namedConstants env d).map (·, d)
      else if depth == 1 && listedExternal env d then
        externalAll := externalAll + 1
        if external.size < externalCap then
          external := external.push
            { name := d.toString, module := ((declModule? env d).getD .anonymous).toString }
    frontier := next
  let shown := found.extract 0 codeInlineCap
  let rest := found.extract codeInlineCap found.size
  let related ← shown.mapM fun (n, depth, via) => codeDecl n depth via.toString
  let more ← (rest.extract 0 codeMoreCap).mapM fun (n, depth, via) => do
    let mod := (declModule? env n).getD .anonymous
    let line := ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0
    return { name := n.toString, module := mod.toString, file := moduleFile mod, line,
             kind := declKind env n, depth, via := via.toString : CodeDecl }
  return { decl := r.decl.toString, roots := roots.map (·.toString), figure, theorems, related,
           more, moreOmitted := rest.size - more.size, external,
           externalOmitted := externalAll - external.size }

end PILeanVerso
