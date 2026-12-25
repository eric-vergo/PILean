/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import Lean

/-!
# Drawing pictures whose module imports Mathlib

A picture of an object of Mathlib is declared in a module that imports Mathlib. A program that
imports such a module would contain the code of Mathlib. This module reads the compiled module of
the picture when the program runs, and evaluates the picture there. The code of PILean is that of
the program, so the program contains nothing of Mathlib.

A program that uses it needs `supportInterpreter := true` in the lakefile, and `LEAN_PATH`, which
`lake exe` and `lake test` set.

## Main definitions

* `Drawable`, `Drawable.files`: a picture or a diagram, and its files, light and dark, as SVG and
  PNG.
* `pictureLists`: the modules with pictures, each with the constant that lists them.
* `readPictures`: the pictures of constants of compiled modules.
* `mathlibPictures`: the pictures of `pictureLists`.
-/

namespace PILeanMathlibTest

open Lean PILean

/-- What a gallery file is drawn from. -/
inductive Drawable where
  /-- A picture, as the function that draws it. -/
  | picture (draw : Picture.DrawOptions → Picture.Drawing)
  /-- A diagram. -/
  | diagram (d : Diagram.Diagram)

/-- The files of a picture or a diagram with the file stem `stem`: light and dark, as SVG and
PNG. -/
def Drawable.files (stem : String) (d : Drawable) : Array (String × Except String ByteArray) :=
  #[("", false), ("-dark", true)].flatMap fun (suffix, dark) =>
    let (svg, png) := match d with
      | .picture draw =>
        let out := draw { theme := if dark then .dark else .light }
        (out.toSvg, out.toPng)
      | .diagram d =>
        let fig := if dark then d.dark.toPlane else d.toPlane
        (.ok fig.toSvg, match fig.toPng with
          | some b => .ok b
          | none => .error "no pixels")
    #[(stem ++ suffix ++ ".svg", svg.map String.toUTF8), (stem ++ suffix ++ ".png", png)]

/-- The files of all of `ds`, drawn at the same time, in the order of `ds`. -/
def filesOf (ds : Array (String × Drawable)) : Array (String × Except String ByteArray) :=
  (ds.map fun (n, d) => Task.spawn fun _ => d.files n).flatMap (·.get)

/-- The modules with pictures of objects of Mathlib, each with the constant that lists them. -/
def pictureLists : List (Name × Name) :=
  [(`FiniteFigures, `finiteDiagrams), (`LatticeFigures, `latticePictures),
    (`GaloisFigures, `galoisPictures), (`LieTheoryFigures, `lieTheoryFigures),
    (`TriangleFigures, `triangleFigures), (`PointSetFigures, `pointSetFigures),
    (`NewtonFigures, `newtonFigures), (`SimplicialFigures, `simplicialFigures),
    (`ModularFigures, `modularFigures), (`FareyFigures, `fareyPictures),
    (`ObjectFigures, `objectPictures)].map fun (m, c) =>
      (`PILeanMathlib.Examples ++ m, `PILeanMathlib.Examples ++ c)

/-- A list of pictures by the names of their files. -/
abbrev DrawingList := List (String × (Picture.DrawOptions → Picture.Drawing))

/-- An array of pictures over the rational numbers by the names of their files. -/
abbrev PictureArray := Array (String × Picture Rat)

/-- An array of diagrams by the names of their files. -/
abbrev DiagramArray := Array (String × Diagram.Diagram)

/-- The pictures of the constant `const`: a `DrawingList`, a `PictureArray`, a `DiagramArray`, a
`Diagram`, or a `Picture K` for a field `K` of exact numbers. One picture has the last part of the
constant as its name. It is unsafe, because a value is used at the type that the constant has. -/
unsafe def evalPictures (const : Name) : MetaM (Array (String × Drawable)) := do
  let type := (← getConstInfo const).type
  let value := mkConst const
  let stem := const.getString!
  -- The types are written with the constants of PILean, because the modules that are read do not
  -- have those of this module.
  let drawType ← mkArrow (mkConst ``Picture.DrawOptions) (mkConst ``Picture.Drawing)
  let named := fun (t : Expr) => mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) t
  let drawingList := mkApp (mkConst ``List [0]) (named drawType)
  let pictureArray := mkApp (mkConst ``Array [0])
    (named (mkApp (mkConst ``Picture) (mkConst ``Rat)))
  let diagramArray := mkApp (mkConst ``Array [0]) (named (mkConst ``Diagram.Diagram))
  if ← Meta.isDefEq type drawingList then
    let ds ← Meta.evalExpr DrawingList type value
    return ds.toArray.map fun (n, d) => (n, .picture d)
  if ← Meta.isDefEq type pictureArray then
    let ps ← Meta.evalExpr PictureArray type value
    return ps.map fun (n, p) => (n, .picture (p.drawing ·))
  if ← Meta.isDefEq type diagramArray then
    let ds ← Meta.evalExpr DiagramArray type value
    return ds.map fun (n, d) => (n, .diagram d)
  if ← Meta.isDefEq type (mkConst ``Diagram.Diagram) then
    return #[(stem, .diagram (← Meta.evalExpr Diagram.Diagram type value))]
  if (← Meta.whnfR type).isAppOf ``Picture then
    let draw ← Meta.mkAppM ``Picture.drawing #[value]
    let d ← Meta.evalExpr (Picture.DrawOptions → Picture.Drawing) drawType draw
    return #[(stem, .picture d)]
  throwError "{const} is no picture, no diagram and no list of them"

/-- The implementation of `readPictures`. -/
unsafe def readPicturesImpl (modules consts : Array Name) : IO (Array (String × Drawable)) := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.map fun module => { module }) {} (loadExts := true)
  let act : MetaM (Array (String × Drawable)) := do
    let mut out := #[]
    for c in consts do out := out ++ (← evalPictures c)
    return out
  let ctx := { fileName := "<pictures>", fileMap := default, maxHeartbeats := 0 }
  return (← act.run'.toIO ctx { env }).1

/-- The pictures of the constants `consts` of the compiled modules `modules`. -/
@[implemented_by readPicturesImpl]
opaque readPictures (modules consts : Array Name) : IO (Array (String × Drawable))

/-- The pictures of `pictureLists`. -/
def mathlibPictures : IO (Array (String × Drawable)) :=
  readPictures (pictureLists.map (·.1)).toArray (pictureLists.map (·.2)).toArray

end PILeanMathlibTest
