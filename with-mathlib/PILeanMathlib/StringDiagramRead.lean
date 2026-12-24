/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import PILeanMathlib.StringDiagram

/-!
# The string diagram of a morphism

`string_diagram% f` is the string diagram of a morphism `f` of a monoidal category, read off the
term `f`. The morphism is a function of its category and its objects:

```
def mulTwice {C : Type*} [Category C] [MonoidalCategory C] (M : C) [MonObj M] :
    (M ⊗ M) ⊗ M ⟶ M := μ[M] ▷ M ≫ μ[M]

def mulTwiceDiagram := string_diagram% mulTwice
```

The command `string_diagram mulTwiceDiagram := mulTwice` defines the same diagram, and with it

* `mulTwiceDiagram.legend`: the legend of the names in the diagram, for each category and object;
* `mulTwiceDiagram.shows`: the theorem that the value of the drawn rows, with this legend, is the
  morphism (`StringDiagram.Legend.Shows`).

Both forms build the proof of that theorem, and the kernel checks it. When the proof fails, for
example because two different morphisms have the same name, there is no diagram but an error.

## What is read

* Composition, tensor products, whiskerings and identities are read as they are written.
  Associators and unitors are straight wires.
* A multiplication, a unit, a comultiplication and a counit (`MonObj`, `ComonObj`) are points where
  wires meet; those of the unit and of the counit are small circles.
* The braiding of two wires and its inverse are crossings.
* The coevaluation and the evaluation of a pairing of two wires (`ExactPairing`) are a cap and a
  cup.
* Any other morphism is a box with its text as its name. A definition is unfolded at the outside
  only, so a definition with a name inside of `f` is a box with that name.
* A wire has the text of its object as its name, and `Xᘁ` and `ᘁX` are the dual wire of `X`.

The braiding `β_ X Y` has the wire of `X`, from the upper left, over the wire of `Y`. In a picture
of a braid word (`PILean.Topology.BraidWord.draw`) this is the crossing of an inverse generator: a
generator has the strand that goes to the left over the other one.

## Names

A text is written as LaTeX by `leanTeX`: a word of two letters or more is upright, and a space is
drawn. So the box of `F.map f`, for a functor `F`, has the name `F.map f`, and the wire of `F.obj X`
has the name `F.obj X`. For a long expression, define the morphism or the object with a short name
of its own, and use that name inside of `f`.

The variables of a section can occur in `f`; the diagram is that of the morphism as a function of
them.
-/

open Lean Meta Elab Term CategoryTheory

namespace PILean.Algebra.StringDiagram.Read

/-- A bracketed product of wires, given by their numbers. -/
inductive Shape where
  /-- A wire. -/
  | of (k : Nat)
  /-- The unit. -/
  | unit
  /-- A product. -/
  | tensor (a b : Shape)
  deriving Inhabited, BEq

/-- The numbers of the wires, from the left to the right. -/
def Shape.wires : Shape → List Nat
  | .of k => [k]
  | .unit => []
  | .tensor a b => a.wires ++ b.wires

/-- A morphism as it is read: how it is built, with its ends. -/
inductive Tree where
  /-- An identity. -/
  | id (a : Shape)
  /-- An associator or a unitor, by its lemma and the shapes that the lemma takes. -/
  | coherence (thm : Name) (args : Array Shape) (a b : Shape)
  /-- A composite through the shape `b`. -/
  | comp (a b c : Shape) (f g : Expr) (s t : Tree)
  /-- A tensor product of two morphisms. -/
  | tensor (a b c d : Shape) (f g : Expr) (s t : Tree)
  /-- The object `a` beside a morphism. -/
  | whiskerLeft (a b c : Shape) (f : Expr) (t : Tree)
  /-- A morphism beside the object `c`. -/
  | whiskerRight (a b c : Shape) (f : Expr) (t : Tree)
  /-- A piece, by the number of its entry in the legend. -/
  | piece (k : Nat)
  deriving Inhabited

/-- An entry of the legend, as it is read. -/
structure Entry where
  /-- The kind of the piece. -/
  kind : PieceKind
  /-- The end above. -/
  dom : Shape
  /-- The end below. -/
  cod : Shape
  /-- The morphism. -/
  hom : Expr
  deriving Inhabited

/-- The wires and the entries found so far. -/
structure State where
  /-- The wires with their objects. -/
  wires : Array (Wire × Expr) := #[]
  /-- The entries of the legend. -/
  entries : Array Entry := #[]

/-- The monad of the reader. -/
abbrev ReadM := StateRefT State MetaM

/-- A sign of Lean as LaTeX. -/
def charTeX (c : Char) : String :=
  match c with
  | '𝟙' => "\\mathbb{1}"
  | '𝒮' => "\\mathcal{S}"
  | '⊗' => "\\otimes "
  | '_' | '{' | '}' | '$' | '%' | '&' | '#' => "\\" ++ c.toString
  | c => if c.isWhitespace then "\\ " else c.toString

/-- A text of Lean as a formula of LaTeX: a word of two letters or more is upright, a letter alone
is a variable, and the spaces are drawn. -/
def leanTeX (s : String) : String :=
  let word := fun (cs : List Char) => match cs with
    | [] | [_] => String.ofList cs
    | _ => "\\mathrm{" ++ String.ofList cs.reverse ++ "}"
  let (out, cs) := s.toList.foldl (init := ("", ([] : List Char))) fun (out, cs) c =>
    if c.isAlpha then (out, c :: cs) else (out ++ word cs ++ charTeX c, [])
  out ++ word cs

/-- The text of an expression, as LaTeX. -/
def exprText (e : Expr) : MetaM String :=
  return leanTeX ((← ppExpr e).pretty (width := 1000))

/-- The number of the wire `w` with the object `X`. An object that is on a wire already, up to
reducible definitions, keeps that wire. -/
def addWire (w : Wire) (X : Expr) : ReadM Shape := do
  let ws := (← get).wires
  if let some k ← ws.findIdxM? fun (_, Y) => withReducible (isDefEq Y X) then return .of k
  match ws.findIdx? (·.1 == w) with
  | some k =>
    unless ← isDefEq ws[k]!.2 X do
      throwError "two different objects have the name {w.tex}:{indentExpr ws[k]!.2}\nand\
        {indentExpr X}"
    return .of k
  | none =>
    modify fun s => { s with wires := s.wires.push (w, X) }
    return .of ws.size

/-- The shape of an object. -/
partial def readObj (X : Expr) : ReadM Shape := do
  let X := (← instantiateMVars X).headBeta
  -- the name is the text of the object as it is written, and not that of its normal form
  let Y ← whnfR X
  let args := Y.getAppArgs
  match Y.getAppFn.constName? with
  | some ``MonoidalCategoryStruct.tensorObj =>
    return .tensor (← readObj args[args.size - 2]!) (← readObj args[args.size - 1]!)
  | some ``MonoidalCategoryStruct.tensorUnit => return .unit
  | some ``HasRightDual.rightDual | some ``HasLeftDual.leftDual =>
    addWire ⟨← exprText args[args.size - 2]!, true⟩ Y
  | _ => addWire ⟨← exprText X, false⟩ X

/-- The two ends of a morphism. -/
def ends (f : Expr) : MetaM (Expr × Expr) := do
  match (← whnfR (← inferType f)).getAppFnArgs with
  | (``Quiver.Hom, #[_, _, X, Y]) => return (X, Y)
  | _ => throwError "this is not a morphism of a category:{indentExpr f}"

/-- The number of the entry of the piece with the morphism `f`. Equal pieces must have equal
morphisms. -/
def addEntry (kind : PieceKind) (dom cod : Shape) (f : Expr) : ReadM Tree := do
  let es := (← get).entries
  match es.findIdx? fun e => e.kind == kind && e.dom.wires == dom.wires &&
      e.cod.wires == cod.wires with
  | some k =>
    unless es[k]!.dom == dom && es[k]!.cod == cod && (← isDefEq es[k]!.hom f) do
      throwError "two different morphisms are drawn as the same piece:{indentExpr es[k]!.hom}\nand\
        {indentExpr f}\nGive one of them another name."
    return .piece k
  | none =>
    modify fun s => { s with entries := s.entries.push ⟨kind, dom, cod, f⟩ }
    return .piece es.size

/-- Definitions of isomorphisms and morphisms that are read through. -/
def transparentNames : List Name :=
  [``Iso.trans, ``Iso.symm, ``Iso.refl, ``MonoidalCategory.whiskerLeftIso,
    ``MonoidalCategory.whiskerRightIso, ``MonoidalCategory.tensorIso,
    ``MonoidalCoherence.iso, ``MonoidalCategory.tensorμ, ``MonoidalCategory.tensorδ,
    ``monoidalComp, ``MonoidalCategory.leftAssocTensor]

/-- Reads a morphism. -/
partial def readHom (f : Expr) : ReadM Tree := do
  let f := (← instantiateMVars f).consumeMData.headBeta
  let args := f.getAppArgs
  let arg := fun (k : Nat) => args[args.size - k]!
  let shapes := do
    let (X, Y) ← ends f
    return (← readObj X, ← readObj Y)
  let box : ReadM Tree := do
    let (a, b) ← shapes
    addEntry (.box (← exprText f)) a b f
  let spider := fun (hollow : Bool) => do
    let (a, b) ← shapes
    addEntry (.spider hollow) a b f
  match f.getAppFn.constName? with
  | some ``CategoryStruct.id => return .id (← shapes).1
  | some ``CategoryStruct.comp =>
    let (a, _) ← shapes
    let s ← readHom (arg 2)
    let b ← readObj (← ends (arg 2)).2
    let t ← readHom (arg 1)
    return .comp a b (← shapes).2 (arg 2) (arg 1) s t
  | some ``MonoidalCategoryStruct.tensorHom =>
    let s ← readHom (arg 2)
    let t ← readHom (arg 1)
    let (X, Y) ← ends (arg 2)
    let (X', Y') ← ends (arg 1)
    return .tensor (← readObj X) (← readObj Y) (← readObj X') (← readObj Y') (arg 2) (arg 1) s t
  | some ``MonoidalCategoryStruct.whiskerLeft =>
    let a ← readObj (arg 4)
    let t ← readHom (arg 1)
    let (X, Y) ← ends (arg 1)
    return .whiskerLeft a (← readObj X) (← readObj Y) (arg 1) t
  | some ``MonoidalCategoryStruct.whiskerRight =>
    let t ← readHom (arg 2)
    let (X, Y) ← ends (arg 2)
    return .whiskerRight (← readObj X) (← readObj Y) (← readObj (arg 1)) (arg 2) t
  | some ``MonObj.mul | some ``ComonObj.comul => spider false
  | some ``MonObj.one | some ``ComonObj.counit => spider true
  | some ``ExactPairing.coevaluation =>
    match ← shapes with
    | (.unit, b@(.tensor (.of _) (.of _))) => addEntry .cap .unit b f
    | _ => box
  | some ``ExactPairing.evaluation =>
    match ← shapes with
    | (a@(.tensor (.of _) (.of _)), .unit) => addEntry .cup a .unit f
    | _ => box
  | some n =>
    if n == ``Iso.hom || n == ``Iso.inv then
      let hom := n == ``Iso.hom
      let e ← instantiateMVars (arg 1)
      let eargs := e.getAppArgs
      let (a, b) ← shapes
      match e.getAppFn.constName? with
      | some ``MonoidalCategoryStruct.associator =>
        return .coherence (if hom then ``Legend.shows_associator_hom
            else ``Legend.shows_associator_inv)
          #[← readObj eargs[eargs.size - 3]!, ← readObj eargs[eargs.size - 2]!,
            ← readObj eargs[eargs.size - 1]!] a b
      | some ``MonoidalCategoryStruct.leftUnitor =>
        return .coherence (if hom then ``Legend.shows_leftUnitor_hom
          else ``Legend.shows_leftUnitor_inv) #[← readObj eargs[eargs.size - 1]!] a b
      | some ``MonoidalCategoryStruct.rightUnitor =>
        return .coherence (if hom then ``Legend.shows_rightUnitor_hom
          else ``Legend.shows_rightUnitor_inv) #[← readObj eargs[eargs.size - 1]!] a b
      | some ``BraidedCategory.braiding =>
        match a, b with
        | .tensor (.of _) (.of _), .tensor (.of _) (.of _) => addEntry (.cross (some hom)) a b f
        | _, _ => box
      | some m =>
        if transparentNames.contains m then
          let e' ← if m == ``MonoidalCoherence.iso then withTransparency .instances (whnf e)
            else unfoldDefinition e
          let g := mkApp f.appFn! e'
          let g := (← whnfCore (← unfoldDefinition g))
          if g == f then box else readHom g
        else box
      | none => box
    else if transparentNames.contains n then readHom (← unfoldDefinition f)
    else box
  | none => box

/-! ### The terms -/

/-- The category of the morphism with its instances and levels. -/
structure Context where
  /-- The levels of `Category.{v, u} C`. -/
  levels : List Level
  /-- The category and its two instances. -/
  category : Array Expr
  /-- What was read. -/
  state : State

/-- A lemma or definition of `Legend` applied to the category. -/
def Context.app (c : Context) (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n c.levels) (c.category ++ args)

/-- The wire number `k`. -/
def Context.wire (c : Context) (k : Nat) : Expr :=
  let w := (c.state.wires[k]!).1
  mkApp2 (mkConst ``Wire.mk) (mkStrLit w.name) (toExpr w.dual)

/-- The type of the wires. -/
def wireType : Expr := mkConst ``Wire

/-- The list of the wires of a shape. -/
def Context.wireList (c : Context) (a : Shape) : MetaM Expr :=
  mkListLit wireType (a.wires.map c.wire)

/-- The bracketed product as an object of `FreeMonoidalCategory Wire`. -/
def Context.shape (c : Context) : Shape → Expr
  | .of k => mkApp2 (mkConst ``FreeMonoidalCategory.of [.zero]) wireType (c.wire k)
  | .unit => mkApp (mkConst ``FreeMonoidalCategory.unit [.zero]) wireType
  | .tensor a b => mkApp3 (mkConst ``FreeMonoidalCategory.tensor [.zero]) wireType (c.shape a)
      (c.shape b)

/-- The objects of the wires, as a function. -/
def Context.objects (c : Context) : MetaM Expr :=
  withLocalDeclD `w wireType fun w => do
    let C := c.category[0]!
    let unit ← mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[C, none, none]
    let body ← c.state.wires.size.foldRevM (init := unit) fun k _ acc => do
      mkAppM ``ite #[← mkEq w (c.wire k), (c.state.wires[k]!).2, acc]
    mkLambdaFVars #[w] body

/-- The kind of a piece as a term. -/
def kindExpr : PieceKind → Expr
  | .wire => mkConst ``PieceKind.wire
  | .box n => mkApp (mkConst ``PieceKind.box) (mkStrLit n)
  | .spider h => mkApp (mkConst ``PieceKind.spider) (toExpr h)
  | .cup => mkConst ``PieceKind.cup
  | .cap => mkConst ``PieceKind.cap
  | .cross o => mkApp (mkConst ``PieceKind.cross) (toExpr o)

/-- The entries of the legend. -/
def Context.entryExprs (c : Context) (ob : Expr) : Array Expr :=
  c.state.entries.map fun e =>
    c.app ``LegendEntry.mk #[ob, kindExpr e.kind, c.shape e.dom, c.shape e.cod, e.hom]

/-- A decidable proposition that evaluates to true, proved by the kernel. -/
def decideProof (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``true))

/-- The legend. -/
def Context.legend (c : Context) : MetaM Expr := do
  let ob ← c.objects
  let type := c.app ``LegendEntry #[ob]
  let es ← mkListLit type (c.entryExprs ob).toList
  let pieces ← mkAppM ``List.map #[c.app ``LegendEntry.piece #[ob], es]
  return c.app ``Legend.mk #[ob, es, ← decideProof (← mkAppM ``List.Nodup #[pieces])]

/-- The proof that the entry number `k` is in the list of entries. -/
def memProof (type : Expr) (es : List Expr) (k : Nat) : MetaM Expr := do
  match es, k with
  | e :: es, 0 => mkAppOptM ``List.Mem.head #[type, e, ← mkListLit type es]
  | e :: es, k + 1 => mkAppOptM ``List.Mem.tail #[type, none, e, none, ← memProof type es k]
  | [], _ => throwError "there is no such entry"

/-- The diagram and the proof that it shows the morphism, for the legend `L`. -/
partial def Context.build (c : Context) (L : Expr) : Tree → MetaM (Expr × Expr)
  | .id a => do
    return (mkApp (mkConst ``StringDiagram.id) (← c.wireList a), c.app ``Legend.shows_id
      #[L, c.shape a])
  | .coherence thm args a _ => do
    return (mkApp (mkConst ``StringDiagram.id) (← c.wireList a),
      c.app thm (#[L] ++ args.map c.shape))
  | .comp a b d f g s t => do
    let (D, p) ← c.build L s
    let (E, q) ← c.build L t
    return (mkAppN (mkConst ``StringDiagram.comp)
        #[← c.wireList a, ← c.wireList b, ← c.wireList d, D, E],
      c.app ``Legend.Shows.comp #[L, c.shape a, c.shape b, c.shape d, f, g, D, E, p, q])
  | .tensor a b a' b' f g s t => do
    let (D, p) ← c.build L s
    let (E, q) ← c.build L t
    return (mkAppN (mkConst ``StringDiagram.tensor)
        #[← c.wireList a, ← c.wireList b, ← c.wireList a', ← c.wireList b', D, E],
      c.app ``Legend.Shows.tensorHom
        #[L, c.shape a, c.shape b, c.shape a', c.shape b', f, g, D, E, p, q])
  | .whiskerLeft a b d f t => do
    let (E, q) ← c.build L t
    let A ← c.wireList a
    return (mkAppN (mkConst ``StringDiagram.tensor)
        #[A, A, ← c.wireList b, ← c.wireList d, mkApp (mkConst ``StringDiagram.id) A, E],
      c.app ``Legend.Shows.whiskerLeft #[L, c.shape a, c.shape b, c.shape d, f, E, q])
  | .whiskerRight a b d f t => do
    let (D, p) ← c.build L t
    let A ← c.wireList d
    return (mkAppN (mkConst ``StringDiagram.tensor)
        #[← c.wireList a, ← c.wireList b, A, A, D, mkApp (mkConst ``StringDiagram.id) A],
      c.app ``Legend.Shows.whiskerRight #[L, c.shape a, c.shape b, f, D, p, c.shape d])
  | .piece k => do
    let e := c.state.entries[k]!
    let ob ← c.objects
    let es := (c.entryExprs ob).toList
    let (A, B) := (← c.wireList e.dom, ← c.wireList e.cod)
    let D := match e.kind with
      | .box n => mkApp3 (mkConst ``StringDiagram.box) (mkStrLit n) A B
      | .spider h => mkApp3 (mkConst ``StringDiagram.spider) A B (toExpr h)
      | _ => mkApp (mkConst ``StringDiagram.piece)
        (mkApp3 (mkConst ``StringPiece.mk) (kindExpr e.kind) A B)
    let ne ← decideProof (← mkAppM ``Ne #[kindExpr e.kind, mkConst ``PieceKind.wire])
    return (D, c.app ``Legend.shows_entry
      #[L, es[k]!, ← memProof (c.app ``LegendEntry #[ob]) es k, ne])

/-- The diagram without the straight wires that identities, associators and unitors leave between
two pieces: the wires alone, if there is no piece, and else a diagram with the same rows as that of
`Context.build`. -/
partial def Context.tidy (c : Context) (L : Expr) : Tree → MetaM (Shape ⊕ Expr)
  | .id a | .coherence _ _ a _ => return .inl a
  | .comp a b d _ _ s t => do
    match ← c.tidy L s, ← c.tidy L t with
    | .inl a, .inl _ => return .inl a
    | .inl _, .inr E => return .inr E
    | .inr D, .inl _ => return .inr D
    | .inr D, .inr E =>
      let ws := #[← c.wireList a, ← c.wireList b, ← c.wireList d]
      return .inr (mkAppN (mkConst ``StringDiagram.comp) (ws ++ #[D, E]))
  | .tensor a b a' b' _ _ s t => do both a b a' b' (← c.tidy L s) (← c.tidy L t)
  | .whiskerLeft a b d _ t => do both a a b d (.inl a) (← c.tidy L t)
  | .whiskerRight a b d _ t => do both a b d d (← c.tidy L t) (.inl d)
  | t@(.piece _) => return .inr (← c.build L t).1
where
  /-- Two diagrams beside each other. -/
  both (a b a' b' : Shape) (s t : Shape ⊕ Expr) : MetaM (Shape ⊕ Expr) := do
    if let (.inl x, .inl y) := (s, t) then return .inl (.tensor x y)
    let ws := #[← c.wireList a, ← c.wireList b, ← c.wireList a', ← c.wireList b']
    return .inr (mkAppN (mkConst ``StringDiagram.tensor) (ws ++ #[← term s, ← term t]))
  /-- The diagram as a term. -/
  term : Shape ⊕ Expr → MetaM Expr
    | .inl a => return mkApp (mkConst ``StringDiagram.id) (← c.wireList a)
    | .inr D => return D

/-- What the reader makes of a morphism. -/
structure Result where
  /-- The type of the diagram. -/
  diagramType : Expr
  /-- The diagram. It has no free variables. -/
  diagram : Expr
  /-- The legend, as a function of the parameters of the morphism. -/
  legend : Expr
  /-- The statement that the diagram shows the morphism with a legend and a diagram, as a function
  of these two. -/
  statement : Expr → Expr → MetaM Expr
  /-- The proof. -/
  proof : Expr

/-- The morphism as a function with a body: a constant is unfolded. -/
partial def openMorphism (f : Expr) : MetaM Expr := do
  let f ← instantiateMVars f
  lambdaTelescope f fun xs b => do
    if b.getAppFn.isConst && (← whnfR (← inferType b)).isForall then
      forallTelescopeReducing (← inferType b) fun ys _ => do
        mkLambdaFVars (xs ++ ys) (mkAppN b ys)
    else return f

/-- Reads the diagram of the morphism `f`, a function of its category and its objects. `name?` is
the definition that is unfolded at the outside, if any. -/
def read (f : Expr) : MetaM Result := do
  let f ← openMorphism f
  let forallInfo ← lambdaTelescope f fun xs b => do
    -- a definition at the outside is unfolded, once
    let body ← match b.getAppFn.constName? with
      | some n =>
        if (transparentNames ++ [``CategoryStruct.comp, ``CategoryStruct.id,
            ``MonoidalCategoryStruct.tensorHom, ``MonoidalCategoryStruct.whiskerLeft,
            ``MonoidalCategoryStruct.whiskerRight]).contains n || (← isProjectionFn n) then pure b
        else pure ((← unfoldDefinition? b).getD b)
      | none => pure b
    let (X, _) ← ends b
    let C ← inferType X
    let levels := [← getDecLevel (← inferType b), ← getDecLevel C]
    let cat ← synthInstance (mkApp (mkConst ``Category levels) C)
    let mon ← synthInstance (← mkAppOptM ``MonoidalCategory #[C, cat])
    let ((tree, a, b'), state) ← (do
      let (X, Y) ← ends b
      let a ← readObj X
      let t ← readHom body
      return (t, a, ← readObj Y) : ReadM _).run {}
    let c : Context := ⟨levels, #[C, cat, mon], state⟩
    let L ← c.legend
    let (D₀, p₀) ← c.build L tree
    let D ← Context.tidy.term c (← c.tidy L tree)
    let rows := mkApp3 (mkConst ``StringDiagram.rows) (← c.wireList a) (← c.wireList b') D₀
    let p := c.app ``Legend.Shows.of_rows #[L, c.shape a, c.shape b', b, D₀, D, p₀,
      ← mkEqRefl rows]
    if D.hasFVar then throwError "the diagram depends on a variable"
    let type := mkApp2 (mkConst ``StringDiagram) (← c.wireList a) (← c.wireList b')
    let statement := fun (legend D : Expr) => do
      mkForallFVars xs (c.app ``Legend.Shows
        #[mkAppN legend xs |>.headBeta, c.shape a, c.shape b', b, D])
    -- the statement is made now, as functions of the legend and of the diagram
    let legend ← mkLambdaFVars xs L
    let legendType ← inferType legend
    let st ← withLocalDeclD `L legendType fun Lv => withLocalDeclD `D type fun Dv => do
      mkLambdaFVars #[Lv, Dv] (← statement Lv Dv)
    return (type, D, legend, st, ← mkLambdaFVars xs p)
  let (type, D, legend, st, p) := forallInfo
  return ⟨type, D, legend, fun L D => return (mkApp2 st L D).headBeta, p⟩

/-- Elaborates the morphism: a name of a definition stands for the definition with all its
parameters. The variables of the context that occur in the morphism are parameters too, with their
instances. -/
def elabMorphism (stx : Term) : TermElabM Expr := do
  let f ← match stx with
    | `($i:ident) =>
      if (← isLocalIdent? i).isSome then elabTerm stx none else
      match ← observing? (realizeGlobalConstNoOverloadWithInfo i) with
      | some n => mkConstWithFreshMVarLevels n
      | none => elabTerm stx none
    | _ => elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars (← levelMVarToParam (← instantiateMVars f))
  if f.hasExprMVar then throwErrorAt stx "the morphism has parts that are not known:{indentExpr f}"
  -- the variables of the morphism, and the instances that speak of them only
  let mut used ← (collectFVars {} f).addDependencies
  let mut xs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    if d.binderInfo.isInstImplicit && type.hasFVar &&
        (collectFVars {} type).fvarIds.all used.fvarSet.contains then
      used := used.add d.fvarId
    if used.fvarSet.contains d.fvarId then xs := xs.push d.toExpr
  mkLambdaFVars xs f

/-- The message when the kernel refuses the proof. -/
def refused (e : Kernel.Exception) : MessageData :=
  m!"the diagram that was read is not proved to show the morphism: {e.toMessageData {}}"

/-- `string_diagram% f` is the string diagram of the morphism `f`: a definition, or a function of a
category and its objects, in which variables of the section can occur. The kernel checks that the
diagram shows the morphism. -/
syntax (name := stringDiagramTerm) "string_diagram% " term:max : term

/-- The elaborator of `string_diagram%`. -/
@[term_elab stringDiagramTerm]
def elabStringDiagram : TermElab := fun stx _ => do
  -- the diagram has no universe levels, so those of the morphism are not kept
  let names ← getLevelNames
  let r ← read (← elabMorphism ⟨stx[1]⟩)
  setLevelNames names
  let st ← r.statement r.legend r.diagram
  match Kernel.check (← getEnv) {} (← mkExpectedTypeHint r.proof st) with
  | .ok _ =>
    if (← inferType r.diagram) == r.diagramType then return r.diagram
    else mkExpectedTypeHint r.diagram r.diagramType
  | .error e => throwError refused e

/-- `string_diagram d := f` defines `d` as the string diagram of the morphism `f`, `d.legend` as the
legend of its names, and proves `d.shows`: with this legend, the drawn rows of `d` have the value
`f`. The variables of the section that occur in `f` are parameters of `d.legend` and `d.shows`. -/
syntax (name := stringDiagramCommand) (docComment)? "string_diagram " ident " := " term : command

/-- The elaborator of the command `string_diagram`. -/
@[command_elab stringDiagramCommand]
def elabStringDiagramCommand : Command.CommandElab := fun stx => Command.runTermElabM fun _ => do
  let id := stx[2]
  let name := (← getCurrNamespace) ++ id.getId
  let f ← elabMorphism ⟨stx[4]⟩
  let r ← read f
  let mut us := (collectLevelParams {} f).params.toList
  addAndCompile <| .defnDecl
    { name, levelParams := [], type := r.diagramType, value := r.diagram, hints := .abbrev
      safety := .safe }
  let legend := name ++ `legend
  addDecl <| .defnDecl
    { name := legend, levelParams := us, type := ← inferType r.legend, value := r.legend
      hints := .abbrev, safety := .safe }
  let L := Lean.mkConst legend (us.map .param)
  let type ← r.statement L (Lean.mkConst name)
  try addDecl <| .thmDecl { name := name ++ `shows, levelParams := us, type, value := r.proof }
  catch e => throwError "the diagram that was read is not proved to show the morphism: \
    {e.toMessageData}"
  addTermInfo' id (Lean.mkConst name) (isBinder := true)
  addDocStringCore' name (← stx[0].getOptional?.mapM fun d => getDocStringText ⟨d⟩)
  addDocStringCore legend s!"The legend of `{name}`: the object of each wire and the morphism of \
    each piece."
  addDocStringCore (name ++ `shows) s!"With its legend, the rows of `{name}` have the value of the \
    morphism that it was read from."

end PILean.Algebra.StringDiagram.Read
