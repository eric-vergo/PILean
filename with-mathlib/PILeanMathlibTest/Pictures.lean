/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import Lean

/-!
# Drawing pictures whose module imports Mathlib

A picture of an object of Mathlib is declared in a module that imports Mathlib. A program that
imports such a module would contain the code of Mathlib. This module reads the compiled module of
the picture when the program runs, and evaluates the list of its pictures there. The code of PILean
is that of the program, so the program contains nothing of Mathlib.

A program that uses it needs `supportInterpreter := true` in the lakefile, and `LEAN_PATH`, which
`lake exe` and `lake test` set.

## Main definitions

* `pictureLists`: the modules with pictures, each with the constant that lists them.
* `readPictures`: the pictures of one list.
* `pictureFiles`: the files of all of them, light and dark, as SVG and PNG.
-/

namespace PILeanMathlibTest

open Lean PILean

/-- A list of pictures by the names of their files, each as the function that draws it. -/
abbrev PictureList := List (String × (Picture.DrawOptions → Picture.Drawing))

/-- The modules with pictures of objects of Mathlib, each with the constant that lists them. -/
def pictureLists : List (Name × Name) :=
  [(`PILeanMathlib.Examples.TriangleFigures, `PILeanMathlib.Examples.triangleFigures),
    (`PILeanMathlib.Examples.PointSetFigures, `PILeanMathlib.Examples.pointSetFigures),
    (`PILeanMathlib.Examples.NewtonFigures, `PILeanMathlib.Examples.newtonFigures),
    (`PILeanMathlib.Examples.SimplicialFigures, `PILeanMathlib.Examples.simplicialFigures)]

/-- The type that the constant of a list must have. -/
def pictureListType : Expr :=
  mkApp (mkConst ``List [levelZero]) (mkApp2 (mkConst ``Prod [levelZero, levelZero])
    (mkConst ``String) (.forallE `a (mkConst ``Picture.DrawOptions)
      (mkConst ``Picture.Drawing) .default))

/-- The implementation of `readPictures`. It is unsafe, because the value of a constant is used at a
type that only the check of `pictureListType` justifies. -/
unsafe def readPicturesImpl (module const : Name) : IO PictureList := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  let some info := env.find? const | throw (.userError s!"{module} has no {const}")
  unless info.type == pictureListType do
    throw (.userError s!"{const} is not a list of pictures")
  IO.ofExcept (env.evalConst PictureList {} const)

/-- The list of pictures that is the constant `const` of the compiled module `module`. -/
@[implemented_by readPicturesImpl]
opaque readPictures (module const : Name) : IO PictureList

/-- The files of the pictures of `pictureLists`: name and bytes, in a fixed order. -/
def pictureFiles : IO (Array (String × Except String ByteArray)) := do
  let mut out := #[]
  for (module, const) in pictureLists do
    for (n, draw) in ← readPictures module const do
      for (suffix, theme) in [("", Picture.Theme.light), ("-dark", Picture.Theme.dark)] do
        let d := draw { theme }
        out := out.push (n ++ suffix ++ ".svg", d.toSvg.map String.toUTF8)
        out := out.push (n ++ suffix ++ ".png", d.toPng)
  return out

end PILeanMathlibTest
