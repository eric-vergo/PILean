/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.SineFigure
import PILeanMathlib.Examples.RealFigures
import PILeanMathlib.Examples.CombinatoricsFigures
import PILeanMathlib.Examples.AlgebraFigures
import PILeanMathlib.Examples.NumberTheoryFigures
import PILeanMathlib.Examples.AnalyticFigures
import PILeanMathlib.Examples.HyperbolicFigures
import PILeanMathlib.Examples.MoebiusFigures
import PILeanMathlib.Examples.LogicFigures
import PILeanMathlib.Examples.CategoryFigures
import PILeanMathlib.Examples.TopologyFigures
import PILeanMathlibTest.Pictures

/-!
# The files of the gallery

The pictures of the examples, light and dark, as SVG and PNG. This module and the programs built
from it import nothing from Mathlib. `files` has the figures whose modules do not import Mathlib:
the plots of real functions and of polynomials, the diagrams of combinatorics, algebra, number theory
and analysis, and the pictures of the hyperbolic plane, of logic, of categories and of topology.
`allFiles` also has the pictures of `PILeanMathlibTest.Pictures`, whose compiled modules are read
when the program runs.
-/

namespace PILeanMathlibTest

open PILean PILean.Plot PILeanMathlib.Examples

/-- The figures of the gallery: file stem and figure. -/
def figures : Array (String × Figure) :=
  #[("sine-proved", sineFigure), ("sine-proved-dark", { sineFigure with style := Style.dark })] ++
    (realFigures ++ analyticPlots).flatMap fun (n, f) =>
      #[(n, f), (n ++ "-dark", { f with style := Style.dark })]

/-- The diagrams of the gallery: file stem and diagram. -/
def diagrams : Array (String × PILean.Diagram.Diagram) :=
  PILeanMathlib.Examples.figures ++ algebraFigures ++ numberTheoryFigures ++ analyticDiagrams

/-- The pictures of the gallery over the rational numbers: file stem and picture. -/
def pictures : Array (String × Picture Rat) :=
  analyticPictures ++ hyperbolicPictures ++ moebiusPictures ++ logicFigures ++ categoryPictures ++
    topologyPictures

/-- The diagrams and the pictures of the gallery whose modules do not import Mathlib. -/
def drawables : Array (String × Drawable) :=
  diagrams.map (fun (n, d) => (n, .diagram d)) ++
    pictures.map (fun (n, p) => (n, .picture (p.drawing ·))) ++
    #[("roots-of-unity", .picture (rootsFigure.drawing ·))]

/-- The files of the figures whose modules do not import Mathlib: name and bytes, in a fixed
order. -/
def files : Array (String × Except String ByteArray) :=
  (figures.flatMap fun (n, f) =>
    #[(n ++ ".svg", .ok f.toSvg.toUTF8),
      (n ++ ".png", match f.toPng with
        | some b => .ok b
        | none => .error "no pixels")]) ++ filesOf drawables

/-- Every file of the gallery: name and bytes, in a fixed order. -/
def allFiles : IO (Array (String × Except String ByteArray)) :=
  return files ++ filesOf (← mathlibPictures)

/-- The number of pixels of the first panel of a figure that one unit of the ordinate covers. -/
def pixelsPerUnitOf (fig : Figure) : Float :=
  match fig.layout[0]? with
  | some l =>
    match l.pos ⟨0, 0⟩, l.pos ⟨0, 1⟩ with
    | some p, some q => (p.y - q.y).abs
    | _, _ => 0
  | none => 0

/-- The number of pixels of the first panel of `sineFigure` that one unit of the ordinate
covers. -/
def pixelsPerUnit : Float :=
  match sineFigure.layout[0]? with
  | some l =>
    match l.pos ⟨0, 0⟩, l.pos ⟨0, 1⟩ with
    | some p, some q => (p.y - q.y).abs
    | _, _ => 0
  | none => 0

end PILeanMathlibTest
