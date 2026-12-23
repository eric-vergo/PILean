/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Pictures of several panels

`together` is a commutative square beside a plot, with an arrow between them: linked, and the audit
draws it with its own renderer. `polygon` is a regular pentagon beside a plot, over the field of its
vertices: linked. `drawn` has a panel that is a finished drawing in floating point: an illustration,
which a package that builds on PILean can register.
-/

open PILean PILean.Exact PILean.Picture PILean.Trust

namespace Fig.Panels

/-- A square of four objects. -/
def square : Diagram.CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 1), (1, 1), (0, 0), (1, 0)]
  arrows := [{ src := 0, tgt := 1, label := "f" },
    { src := 0, tgt := 2, label := "g", swap := true }, { src := 1, tgt := 3, label := "h" },
    { src := 2, tgt := 3, label := "k", swap := true }]

/-- A parabola with a name for its last point. -/
def parabola : Panel Rat :=
  Axes.plot { x := .every (-2) 2, y := .every 0 4 }
    [curve "f" (samples (fun x => x ^ 2) (-2) 2), coord "top" at(2, 4)]

/-- The square beside the parabola, joined by an arrow. -/
def togetherValue : Picture Rat :=
  Panel.row [panel "cd" square, panel "plot" parabola]
    |>.add [arrow "cd.v1" "plot.top" |>.bend (3 / 10) |>.label "$F$"] |>.picture

/-- A figure. -/
@[figure] def together : Picture Rat := togetherValue

/-- Its equation. -/
theorem together_spec : together = togetherValue ∧ figure_pins% together := ⟨rfl, by figure_pins⟩

figure_links together together_spec

/-- A regular pentagon beside the parabola. -/
def polygonValue : Picture (PolygonField 5) :=
  Panel.row [panel "p" [polygon ((List.range 5).map fun k => .pt (vertex 5 k))],
    panel "plot" (parabola.over _)] |>.picture

/-- A figure over the field of the vertices. -/
@[figure] def polygon : Picture (PolygonField 5) := polygonValue

/-- Its equation. -/
theorem polygon_spec : polygon = polygonValue ∧ figure_pins% polygon := ⟨rfl, by figure_pins⟩

figure_links polygon polygon_spec

/-- A plot with its own renderer. -/
def wave : Plot.Figure where
  width := 240
  height := 160
  panels := #[{ series := #[.function "sine" Float.sin 0 6] }]

/-- The square beside a finished drawing. -/
@[figure illustration] def drawn : Picture Rat :=
  { Panel.row [panel "cd" square, panel "wave" { wave.drawn with perUnit := 40 }] |>.picture with
    unit := some 40 }

end Fig.Panels
