/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Panels: exact places, names, numbers and planted defects

* **Places.** Where the boxes and the elements of a row, a column, an inset, a
  nested row and a scaled panel are, and that such a picture has no problem, no floating part and
  no feature that can hide a mark. A row over `QSqrt 2` has a rational panel in it.
* **Boxes.** The box of a circle, of an ellipse, of a Boolean path, of a curve, of a dot and of no
  mark; a text, a named coordinate and a border cut do not count.
* **Numbers.** An element of each kind, with every kind of coordinate, segment and step, keeps its
  resolved places under `Elem.mapNum Scalar.ofRat`, and `mapNum id` is the identity on it.
* **Trust.** An author can link a theorem to a picture of panels, with the class `linked`, and the
  kernel's value of the picture is that of its compiled code.
* **Drawing.** Every mark of the sample is seen in both themes. `Picture.crowded` lists panels that
  cross and a text that reaches into the panel beside it, and not panels whose boxes alone overlap.
* **Planted defects.** Two panels of one name, a second `box`, an inset below a tenth, a reference
  from a moved panel to an element outside it, and an arrow to a whole panel are each reported.

## Main definitions

* `sample`, `checks`, `writeFiles` (`pilean-test --panel-out DIR`).
-/

namespace PILeanTest.Panels

open Lean Meta PILean PILean.Exact PILean.Picture PILean.Trust

/-! ### Fixtures -/

/-- A unit circle about `(1, 1)`, whose box goes from the origin to `(2, 2)`. -/
def disc : List (Elem Rat) :=
  [disk at(1, 1) 1 |>.named "c", node "n" "$A$" |>.pos at(1, 1)]

/-- A segment with the box from `(-1, 0)` to `(3, 3)`. -/
def line : List (Elem Rat) :=
  [segment at(-1, 0) at(3, 3) |>.named "s", coord "X" at(1, 1), node "x" "$x$" |>.pos at(0, 2)]

/-- Two panels in a row with an arrow between them. -/
def sample : Picture Rat :=
  Panel.row [panel "a" disc, panel "b" line]
    |>.add [arrow "a.box-e" "b.X" |>.dashed |>.named "link"]
    |>.picture

/-- The world point of a named element of a picture. -/
def place {K : Type} [Scalar K] (pic : Picture K) (id : String) : Option (K × K) :=
  (pic.plan.center? id).bind SLoc.world?

/-! ### Places -/

/-- The example of the documentation of `PILean.Panel.Basic`. -/
def documented : Picture Rat :=
  Panel.row [panel "left" [disk at(0, 0) 1 |>.named "c"],
             panel "right" [rect at(0, 0) at(2, 1) |>.named "r"]]
    |>.add [arrow "left.box-e" "right.box-w"]
    |>.picture

/-- A column goes from top to bottom, each panel in the middle of its width. -/
def stack : Panel Rat := Panel.column [panel "a" disc, panel "b" line, panel "c" disc] 2

/-- An inset is scaled by one factor to fit its box and centered in it. -/
def withInset (lo hi : Rat × Rat) : Picture Rat :=
  (panel "p" line).inset (panel "in" disc) lo hi |>.picture

/-- A panel with a side at `√2` beside a rational panel. -/
def mixed : Picture (QSqrt 2) :=
  Panel.row [panel "r" [segment at(0, 0) at(⟨0, 1⟩, 1)], panel "b" ((panel "" line).over _)]
    |>.picture

/-! ### Numbers -/

/-- Elements with every kind of coordinate, segment, step and leaf. -/
def everything : List (Elem Rat) :=
  [node "a" "$a$", node "b" "$b$" |>.pos at(4, 0) |>.shape .circle,
    segment at(0, 1) at(4, 3) |>.named "p", segment at(0, 3) at(4, 1) |>.named "q",
    coord "m" (.meet "p" "q"), coord "l" (.along "p" (1 / 4)),
    coord "f" (.foot at(0, 3) at(0, 0) at(1, 1)),
    coord "lm" (.lineMeet at(0, 0) at(1, 1) at(0, 1) at(1, 0)),
    coord "po" (.polar (.shift "m" (1, 2)) 3 (1 / 4)),
    coord "mid" (.between "m" (.corner "l" at(5, 6)) (1 / 3)),
    coord "nu" (.nudge at(1, 1) (2, 3)), arrow "a" "b" |>.bend |>.label "$e$",
    draw (.segs [.move at(0, 0), .line at(1, 0), .hv at(2, 1), .vh at(3, 2),
      .quad at(4, 2) at(4, 3), .cubic at(4, 4) at(5, 4) at(5, 5), .conic at(6, 5) at(6, 6) 2,
      .bend at(7, 6) (1 / 5), .outIn at(8, 6) 0 (1 / 4), .close,
      .move at(1, 0), .arc at(0, 0) at(0, 1), .arcBy at(0, 0) (1 / 4),
      .circle at(0, 0) at(1, 0), .ellipse at(0, 0) at(2, 0) at(0, 1)]),
    fill (.ofName "p" ∪ .rect at(0, 0) at(1, 2)),
    rightAngle at(1, 0) at(0, 0) at(0, 1), angleMark at(1, 0) at(0, 0) at(0, 1) 2,
    cornerMark at(0, 0) at(1, 1), fit "box" ["a", "b"], coord "bad" at(0, 0) |>.dashed,
    raster at(0, 0) at(1, 1) ⟨1, 1, ⟨#[0, 0, 0, 255]⟩⟩,
    scope [dot at(1, 0) |>.named "d", circle at(0, 0) at(1, 1)]
      |>.clip (.rect at(0, 0) at(9, 9)) |>.rotate (1 / 4) (1, 1) |>.reflect (0, 0) (1, 2)
      |>.matrix 1 2 3 4 |>.scaleXY 2 3 |>.shift (5, 6) |>.placedAt at(7, 8) |>.named "s"]

/-- The exact world points of the marks and of the named coordinates of a list of elements. -/
def points {K : Type} [Scalar K] (es : List (Elem K)) : List (List (Option (K × K))) :=
  let plan := ({ elems := es } : Picture K).plan
  plan.marks.map (fun m => m.shape.locs.map SLoc.world?) ++
    [["m", "l", "f", "lm", "po", "mid", "nu", "s.d"].map fun n => (plan.center? n).bind SLoc.world?]

/-! ### Trust -/

/-- The sample as a figure. -/
@[figure] def linkedSample : Picture Rat := sample

/-- A statement for the test of the links: the figure is the sample. -/
theorem linkedSample_spec : linkedSample = sample ∧ figure_pins% linkedSample :=
  ⟨rfl, by figure_pins⟩

figure_links linkedSample linkedSample_spec

/-- info: "linked none none" -/
#guard_msgs in
#eval show MetaM String from do
  let c ← match ← linkClass ``linkedSample ``linkedSample_spec {} with
    | .ok .linked => pure "linked"
    | .ok _ => pure "of another class"
    | .error m => m.toString
  return s!"{c} {← compiledPictureProblem? ``sample} {← compiledPictureProblem? ``mixed}"

/-! ### Planted defects -/

/-- Two panels of one name. -/
def twice : Picture Rat := Panel.row [panel "a" disc, panel "a" line] |>.picture

/-- An element of a panel with the name of the center of its box. -/
def secondBox : Picture Rat :=
  Panel.row [panel "a" (disc ++ [coord "box" at(0, 0)]), panel "b" line] |>.picture

/-- A panel that is moved and names an element outside it. -/
def outside : Picture Rat :=
  Panel.row [panel "a" disc, panel "b" (line ++ [dot "a.n"])] |>.picture

/-- An arrow to a panel, not to a point of its box. -/
def toPanelItself : Picture Rat :=
  Panel.row [panel "a" disc, panel "b" line] |>.add [arrow "a" "b"] |>.picture

/-! ### Drawing -/

/-- Two panels, each two sides of a square, whose boxes overlap and whose ink does not. -/
def nested : Picture Rat :=
  { elems := [(panel "a" [polyline [at(0, 4), at(0, 0), at(4, 0)]]).elem,
      (panel "b" [polyline [at(1, 4), at(4, 4), at(4, 1)]]).elem] }

/-- Two panels that cross. -/
def crossing : Picture Rat :=
  { elems := [(panel "a" [segment at(0, 0) at(4, 4)]).elem,
      (panel "b" [segment at(0, 4) at(4, 0)]).elem] }

/-- A panel whose text reaches into the panel beside it, though the boxes are apart. -/
def longLabel (gap : Rat) : Picture Rat :=
  Panel.row [panel "a" [segment at(0, 0) at(0, 1), node "t" "a long text beside the line"
      |>.pos at(0, 1 / 2) .west], panel "b" [segment at(0, 0) at(0, 1)],
    panel "c" [segment at(0, 0) at(0, 1)]] gap |>.picture

/-- Facts that are computed: places, names and lists. -/
def dataChecks : Array (String × Bool) :=
  #[("panels: documented: no problem, no floating part, nothing that can hide a mark",
      decide (documented.problems = [] ∧ documented.inexact = [] ∧
        documented.hidden = [] ∧ ["left.box-e", "right.box-w"].map (place documented) =
          [some (2, 1), some (3, 1)])),
    -- Nothing in the sample is a problem, floating or a feature that can hide a mark.
    ("panels: sample: no problem, no floating part, nothing that can hide a mark",
      decide (sample.problems = [] ∧ sample.inexact = [] ∧ sample.hidden = [])),
    -- The boxes of the sample: the first ends at 2, the second starts at 3, and both have their
    -- middle at the height `3/2`.
    ("panels: sample places",
      decide (
        ["a.box-sw", "a.box-ne", "a.box-e", "a.n", "b.box-w", "b.box-nw", "b.box-se", "b.X"].map
          (place sample) =
        [some (0, 1 / 2), some (2, 5 / 2), some (2, 3 / 2), some (1, 3 / 2), some (3, 3 / 2),
          some (3, 3), some (7, 0), some (5, 1)])),
    -- The box of a row, whose panels have the names `a` and `b` below `top` when it has a name.
    ("panels: row box",
      decide (
        let r := Panel.row [panel "a" disc, panel "b" line] (1 / 2)
        r.lo = (0, 0) ∧ r.hi = (13 / 2, 3) ∧ r.name = "" ∧
          place (panel "top" r).picture "top.b.X" = some (9 / 2, 1) ∧
          place (panel "top" r).picture "top.box-ne" = some (13 / 2, 3))),
    ("panels: stack places",
      decide (stack.lo = (0, 0) ∧ stack.hi = (4, 11) ∧
        stack.picture.problems = [] ∧ stack.picture.hidden = [] ∧
        ["a.box-sw", "a.n", "b.box-sw", "b.X", "c.box-sw", "c.box-ne"].map (place stack.picture) =
          [some (1, 9), some (2, 10), some (0, 4), some (2, 5), some (1, 0), some (3, 2)])),
    ("panels: inset places",
      decide ((withInset (1, 0) (3, 1 / 2)).problems = [] ∧
        (withInset (1, 0) (3, 1 / 2)).hidden = [] ∧
        ["p.in.box-sw", "p.in.box-ne", "p.in.n", "p.in.box-n"].map
          (place (withInset (1, 0) (3, 1 / 2))) =
        [some (7 / 4, 0), some (9 / 4, 1 / 2), some (2, 1 / 4), some (2, 1 / 2)])),
    -- Scaling a panel scales its elements and its box.
    ("panels: scaled places",
      decide (
        let q := (panel "b" line).scaled 2
        q.lo = (-2, 0) ∧ q.hi = (6, 6) ∧ q.picture.problems = [] ∧
          place q.picture "b.X" = some (2, 2) ∧ place q.picture "b.box-ne" = some (6, 6))),
    ("panels: mixed places",
      decide (mixed.problems = [] ∧ mixed.inexact = [] ∧
        ["r.box-e", "b.box-sw", "b.X"].map (place mixed) =
          [some (⟨0, 1⟩, 3 / 2), some (⟨1, 1⟩, 0), some (⟨3, 1⟩, 1)])),
    -- Rows and columns of no panel, and the inset of a panel that is a point.
    ("panels: degenerate boxes",
      decide ((Panel.row [] : Panel Rat) = ⟨"", [], (0, 0), (0, 0)⟩ ∧
          (Panel.column [] : Panel Rat) = ⟨"", [], (0, 0), (0, 0)⟩ ∧
          place ((panel "p" line).inset (panel "d" [dot (K := Rat) at(5, 5) |>.named "o"])
            (0, 0) (2, 1)).picture "p.d.o" = some (1, 1 / 2))),
    -- An element of a panel that stays at its place can name an element before the panel.
    ("panels: unmoved reference",
      decide (
        ({ elems := [coord "o" at(1, 2), (panel "a" [segment at(0, 0) at(1, 1), dot "o"]).elem] } :
          Picture Rat).problems = [])),
    -- The boxes of single elements.
    ("panels: boxes",
      decide (Panel.boxOf [circle (K := Rat) at(0, 0) at(3, 4)] = ((-7, -7), (7, 7)) ∧
        Panel.boxOf [ellipse (K := Rat) at(1, 1) at(3, 1) at(1, 0)] = ((-1, 0), (3, 2)) ∧
        Panel.boxOf [circle (K := Rat) at(0, 0) at(1, 0) |>.scaleXY 2 1] = ((-2, -1), (2, 1)) ∧
        Panel.boxOf [fill (K := Rat) (.disk at(0, 0) 1 ∪ .rect at(0, 0) at(5, 1 / 2))] =
          ((-1, -1), (5, 1)) ∧
        Panel.boxOf [draw (K := Rat) (Path.start at(0, 0) |>.quadTo at(1, 4) at(2, 0))] =
          ((0, 0), (2, 4)) ∧
        Panel.boxOf [dot (K := Rat) at(2, 3)] = ((2, 3), (2, 3)) ∧
        Panel.boxOf ([] : List (Elem Rat)) = ((0, 0), (0, 0)) ∧
        Panel.boxOf [node (K := Rat) "a" "$a$", node "b" "$b$" |>.pos at(2, 0), arrow "a" "b",
          coord "far" at(9, 9)] = ((0, 0), (2, 0)))),
    -- Two panels of one name are a problem, and so is a second `box`.
    ("panels: planted names",
      decide (.duplicateName "a" ∈ twice.problems ∧
        .duplicateName "a.box" ∈ twice.problems ∧
        secondBox.problems = [.duplicateName "a.box"])),
    -- An inset at a tenth of its size is accepted, and one below is not.
    ("panels: planted inset",
      decide ((withInset (0, 0) (1 / 5, 1 / 5)).hidden = [] ∧
        (withInset (0, 0) (19 / 100, 1 / 5)).hidden.any (·.2 == .collapse) = true)),
    -- An inset in a box whose corners are in the other order, or without a height, is refused, and
    -- so is a scale that is not positive. The box of a flat panel can be flat.
    ("panels: planted turned",
      decide (
        let inset (lo hi : Rat × Rat) (es : List (Elem Rat)) :=
          ((panel "p" disc).inset (panel "z" es) lo hi).picture.problems
        let d : List (Elem Rat) := [segment at(0, 0) at(2, 2)]
        let boxes : List ((Rat × Rat) × (Rat × Rat)) :=
          [((3, 1), (2, 0)), ((3, 0), (2, 1)), ((2, 1), (3, 0)), ((2, 0), (3, 0))]
        (boxes.all fun (lo, hi) => inset lo hi d == [.misused "p.z" Panel.insetText]) = true ∧
          inset (2, 0) (3, 1) d = [] ∧ inset (2, 0) (3, 0) [segment at(0, 0) at(2, 0)] = [] ∧
          [-1, 0].all (fun k : Rat => ((panel "p" d).scaled k).picture.problems ==
            [.misused "p.#9" Panel.scaleText]) = true ∧
          ((panel "p" d).scaled 2).picture.problems = []))]

/-- The checks that run in compiled code. -/
def checks : Array (String × Bool) :=
  let built : DrawOptions := { engine := .lettering }
  let q (es : List (Elem Rat)) := Elem.mapNumList (Scalar.ofRat (K := QSqrt 2)) es
  dataChecks ++ #[("panels: an element of a moved panel cannot name an element outside it",
      outside.problems.any fun | .misused _ m => m == Impl.scopeName | _ => false),
    ("panels: an arrow to a whole panel is a problem",
      toPanelItself.problems.any fun | .wrongKind .. => true | _ => false),
    ("panels: elements of every kind keep their places over another field",
      points (q everything) == (points everything).map
        (·.map (·.map fun p => (Scalar.ofRat p.1, Scalar.ofRat p.2)))),
    ("panels: the elements of every kind have their places, all but the problems planted",
      ((points everything).getLast?.getD []).map Option.isSome ==
        [true, true, true, true, true, true, false, true]),
    ("panels: mapNum id is the identity on elements of every kind",
      Elem.mapNumList id everything == everything),
    ("panels: mapNum changes an element", Elem.mapNumList (· + 1) disc != disc),
    ("panels: the ids of the panels of a picture",
      Elem.panelsIn "" "" (panel "top"
        (Panel.row [panel "a" disc, panel "b" line])).picture.elems ==
          [("top", ""), ("top.a", "top"), ("top.b", "top")]),
    ("panels: every mark of the sample is seen, in both themes", sample.visibility.isEmpty),
    ("crowded: a row of panels is not", sample.crowded == []),
    ("crowded: panels that cross are", crossing.crowded built == [("a", "b")]),
    ("crowded: panels whose boxes overlap and whose ink does not are not",
      nested.crowded built == []),
    ("crowded: a long text reaches one panel, or two", (longLabel 1).crowded built != [] &&
      ((longLabel 1).crowded built).all (·.1 == "a") && (longLabel 40).crowded built == []),
    ("crowded: an inset is not compared with the panel that holds it",
      (withInset (0, 1) (2, 3)).crowded built == [])]

/-- Writes the pictures of the checks as PNG files into the folder `dir`, to look at. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, pic) in [("sample", sample), ("column", stack.picture), ("inset",
      withInset (1, 0) (3, 1 / 2)), ("long-label", longLabel 1), ("crossing", crossing),
      ("nested", nested)] do
    match pic.toPng with
    | .ok bytes => IO.FS.writeBinFile (dir / s!"panels-{name}.png") bytes
    | .error e => throw (.userError e)

end PILeanTest.Panels
