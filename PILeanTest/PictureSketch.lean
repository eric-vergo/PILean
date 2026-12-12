/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Samples

/-!
# Checks of the picture core's design

The signatures of `PILean.Picture.Sketch` and the sample pictures of `PILean.Picture.Samples`
elaborate (this module imports them), the samples resolve without a problem, and the rules of
`docs/design/picture-core.md` that the signatures already carry hold: an unknown name, a name
used before its element, a second element of one name, a modifier that does not apply and a false
right-angle mark are each reported; ids do not depend on the measure; a floating part is listed.

## Main results

* `pullback_center`: for every measure, the object `C` of the pullback square is at `(2, -1)`.
* `triangle_ids`: for every measure, the ids of the triangle's marks are `triangle.ids`.
* `triangle_exact`: the triangle has no floating part.
* `triangle_circumcenter`: the circumcenter of the triangle is `(3, 17 / 10)`.
-/

namespace PILeanTest.PictureSketch

open PILean PILean.Picture PILean.Picture.Samples

/-- A measure for the checks: six points for each character. -/
def measure : Measure := ⟨fun s _ => ⟨6 * s.length, 7, 2⟩, 3, 2⟩

/-- The sample pictures by name. -/
def samples : List (String × Picture Rat) :=
  [("triangle", triangle), ("pullback", pullback), ("automaton", automaton),
    ("parabola", parabola), ("rosette", rosette), ("lens", lens)]

/-- For every measure, the object `C` of the pullback square is at `(2, -1)`: a position on the
grid does not depend on the size of a label. -/
theorem pullback_center :
    ∀ m, (pullback.resolve m).center? `C = some (.exact { world := (2, -1) }) := by
  intro m; with_unfolding_all rfl

/-- For every measure, the ids of the triangle's marks are `triangle.ids`. -/
theorem triangle_ids : ∀ m, (triangle.marks m).map (·.id) = triangle.ids := by
  intro m; with_unfolding_all rfl

/-- The triangle has no floating part. -/
theorem triangle_exact : triangle.inexact = [] := by decide +kernel

/-- The circumcenter of the triangle is `(3, 17 / 10)`. -/
theorem triangle_circumcenter :
    circumcenter ((0, 0) : QPoint) (6, 0) (4, 5) = (3, 17 / 10) := by decide +kernel

/-- The problems of the elements `es` as a picture over the rationals. -/
def problemsOf (es : List (Elem Rat)) : List Problem :=
  ({ elems := es } : Picture Rat).problems measure

/-- The checks. -/
def checks : Array (String × Bool) :=
  let p : QPoint := (0, 0)
  let q : QPoint := (4, 0)
  let r : QPoint := (4, 3)
  let stroke (id : Lean.Name) := ((rosette.resolve measure).mark? id).bind (·.style.stroke)
  (samples.map fun (name, pic) =>
    (s!"picture sketch: {name} resolves without a problem, and its marks have its ids",
      (pic.problems measure).isEmpty && (pic.marks measure).map (·.id) == pic.ids &&
        !pic.ids.isEmpty)).toArray ++
  #[("picture sketch: only the lens has floating parts, the three elements at the meeting point",
      (samples.filter fun (_, pic) => !pic.inexact.isEmpty).map (·.1) == ["lens"] &&
        lens.inexact.length == 3 && lens.inexact.all (·.2 == [.meet])),
    ("picture sketch: an unknown name is reported",
      problemsOf [node `A "A", arrow `A `B] == [.unknownName (.num .anonymous 1) `B]),
    ("picture sketch: a name used before its element is reported",
      problemsOf [arrow `A `B, node `A "A", node `B "B"] ==
        [.unknownName (.num .anonymous 0) `A, .unknownName (.num .anonymous 0) `B]),
    ("picture sketch: a second element of one name is reported",
      problemsOf [node `A "A", node `A "B"] == [.duplicateName `A]),
    ("picture sketch: a modifier that does not apply is reported",
      problemsOf [dot p |>.bend] == [.misused (.num .anonymous 0) "bend"]),
    ("picture sketch: a false right-angle mark is reported, a true one is not",
      problemsOf [rightAngle p q r] == [] &&
        problemsOf [rightAngle q p r] == [.falseMark (.num .anonymous 0) "a right angle"]),
    ("picture sketch: a name in a scope is under the scope's name, and is found from inside",
      rosette.ids.contains `w.outline &&
        problemsOf [scope [node `A "A", arrow `A `A] |>.named `s, dot `s.A] == []),
    ("picture sketch: a named style changed in a scope changes that scope's elements only",
      stroke `w.outline == some (.accent 1) && stroke `e.outline == some (.accent 0)),
    ("picture sketch: the background layer is drawn first",
      ((rosette.drawOrder measure).map (·.id)).head? == some (.num .anonymous 4)),
    ("picture sketch: an anchor of a node is its center moved on the page by its box",
      (pullback.resolve measure).anchor? `C .north ==
        some { world := (2, -1), page := (0, 15 / 2) }),
    ("picture sketch: pictures are compared by value",
      decide (pullback = pullback) && decide (pullback ≠ automaton))]

end PILeanTest.PictureSketch
