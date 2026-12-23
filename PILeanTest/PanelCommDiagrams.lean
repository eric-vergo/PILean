/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Panel.CommGrid
import PILean.Trust.Attr

/-!
# Commutative diagrams as panels: exact places, styles, gaps and planted defects

* **Objects and arrows.** The kernel computes what the panels of a square, of a pullback, of a cube
  and of a quiver draw, and that they have no problem and nothing that can hide a mark. The general
  statements are in `PILean.Panel.CommProofs`.
* **Beside other elements.** A square beside a list of elements, joined by an arrow, in one picture;
  a theorem about it is of the class `linked`.
* **Styles.** A chart of all arrow styles, with a golden file. Its marks are seen in both themes.
* **Gaps.** Which arrow has a gap at a crossing, and where; that the two shafts of an arrow and its
  pieces are one arrow; that no arrow is cut so near to an object that its end turns around.
* **Grids.** The columns and the rows of a grid, and the estimated sizes against the measured ones.
* **Claims.** The commutation claims of a diagram and the marks of its styles, for finite maps.
* **Planted defects.** An arrow to a wrong object, to an object that does not exist and to an empty
  cell, a claim that does not hold, and a hook on a map that is not injective are each found.

## Main definitions

* `square`, `pullback`, `cube`, `cells`, `snake`: the diagrams. `chart`: all styles.
* `checks`, `goldenChecks`, `writeFiles` (`pilean-test --panel-out DIR`).
-/

namespace PILeanTest.PanelCommDiagrams

open Lean Meta PILean PILean.Diagram PILean.Exact PILean.Picture PILean.Trust

/-! ### A square beside other elements -/

/-- A square with the claim that it commutes. -/
def square : CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 1), (1, 1), (0, 0), (1, 0)]
  arrows := [{ src := 0, tgt := 1, label := "f" },
    { src := 0, tgt := 2, label := "g", swap := true }, { src := 1, tgt := 3, label := "h" },
    { src := 2, tgt := 3, label := "k", swap := true }]
  paths := [(0, [0, 2], [1, 3])]

/-- The square, a circle with a point beside it, and an arrow from the object `B` to the point. -/
def beside : Picture Rat :=
  Panel.row [panel "cd" square,
      panel "disk" [disk at(0, 0) 1 |>.named "c", node "b" "$b$" |>.pos at(0, 0)]] 2
    |>.add [arrow "cd.v1" "disk.b" |>.dashed |>.named "link"]
    |>.picture

theorem beside_clean :
    beside.problems = [] ∧ beside.inexact = [] ∧ beside.hidden = [] := by
  decide +kernel

/-- The world point of a named element of a picture. -/
def place (pic : Picture Rat) (id : String) : Option (Rat × Rat) :=
  (pic.plan.center? id).bind SLoc.world?

/-- The objects of the panel are at `3/2` times their positions. -/
theorem beside_places :
    ["cd.v0", "cd.v1", "cd.v2", "cd.v3"].map (place beside) =
      [some (0, 3 / 2 + 1 / 4), some (3 / 2, 3 / 2 + 1 / 4), some (0, 1 / 4),
        some (3 / 2, 1 / 4)] := by
  decide +kernel

/-- The edges of the panel, computed. `CommDiagram.drawnArrows_panelWith` says it for all diagrams.
-/
theorem square_arrows :
    square.panel.drawnArrows =
      [(("a0", "v0"), "a0", "v1"), (("a1", "v0"), "a1", "v2"), (("a2", "v1"), "a2", "v3"),
        (("a3", "v2"), "a3", "v3")] := by
  decide +kernel

/-- The picture of the square that a theorem is linked to. -/
@[figure] def linkedSquare : Picture Rat := square.panel.picture

/-- The picture is that of the square: its objects are at their positions, its arrows join them, and
its two paths have the same ends. -/
theorem linkedSquare_spec :
    linkedSquare = square.panel.picture ∧ square.panel.drawnArrows.map (fun a => (a.1.2, a.2.2)) =
      [("v0", "v1"), ("v0", "v2"), ("v1", "v3"), ("v2", "v3")] ∧
      square.pathEnd [0, 2] 0 = square.pathEnd [1, 3] 0 ∧ figure_pins% linkedSquare :=
  ⟨rfl, by decide +kernel, by decide +kernel, by figure_pins⟩

figure_links linkedSquare linkedSquare_spec

/-- info: "linked none none" -/
#guard_msgs in
#eval show MetaM String from do
  let c ← match ← linkClass ``linkedSquare ``linkedSquare_spec {} with
    | .ok .linked => pure "linked"
    | .ok _ => pure "of another class"
    | .error m => m.toString
  return s!"{c} {← compiledPictureProblem? ``linkedSquare} {← compiledPictureProblem? ``beside}"

/-- An element after the panel at a point of one of its arrows: at the exact point, also in a panel
that is moved. -/
def onArrows : Picture Rat :=
  Panel.row [panel "one" square, panel "two" square]
    |>.add [coord "p" (square.onArrow 0 (1 / 3) "one"), coord "q" (square.onArrow 2 (1 / 3) "two"),
      arrow "p" "q" |>.bend (1 / 5)]
    |>.picture

theorem onArrows_places : onArrows.problems = [] ∧
    (place onArrows "p", place onArrows "q") = (some (1 / 2, 3 / 2), some (4, 1)) := by
  decide +kernel

/-! ### Diagrams with more marks -/

/-- A pullback square with a map to it from another object. -/
def pullback : CDGrid where
  rows := [["T", "", ""], ["", "X \\times_Z Y", "X"], ["", "Y", "Z"]]
  arrows :=
    [{ src := (0, 0), tgt := (1, 2), label := "x", style := { path := .bend (1 / 5) } },
      { src := (0, 0), tgt := (2, 1), label := "y", swap := true
        style := { path := .bend (-1 / 5) } },
      { src := (0, 0), tgt := (1, 1), label := "(x,y)"
        style := { dash := .dashed, label := some { text := "", side := .on } } },
      { src := (1, 1), tgt := (1, 2), label := "p" },
      { src := (1, 1), tgt := (2, 1), label := "q", swap := true },
      { src := (1, 2), tgt := (2, 2), label := "f" },
      { src := (2, 1), tgt := (2, 2), label := "g", swap := true }]
  corners := [((1, 1), (2, 2))]
  paths := [((1, 1), [3, 5], [4, 6]), ((0, 0), [2, 3], [0]), ((0, 0), [2, 4], [1])]
  rowSep := .large
  colSep := .large

/-- A pushout square: the corner mark is at its last object. -/
def pushout : CDGrid where
  rows := [["Z", "X"], ["Y", "X +_Z Y"]]
  arrows := [{ src := (0, 0), tgt := (0, 1) }, { src := (0, 0), tgt := (1, 0) },
    { src := (0, 1), tgt := (1, 1), style := .mono },
    { src := (1, 0), tgt := (1, 1), style := .epi }]
  corners := [((1, 1), (0, 0))]
  colSep := .huge
  rowSep := .points 30
  extraCol := [(0, 5)]

/-- A cube with one label in a gap; the front face goes over the back face. -/
def cube : CommDiagram where
  objects := #["A'", "B'", "C'", "D'", "A", "B", "C", "D"]
  pos := #[(0, 2), (2, 2), (0, 0), (2, 0), (1, 3), (3, 3), (1, 1), (3, 1)]
  arrows := [(4, 5), (4, 6), (5, 7), (6, 7), (0, 1), (0, 2), (1, 3), (2, 3), (4, 0), (5, 1), (6, 2),
    (7, 3)].map fun (a, b) => { src := a, tgt := b }

/-- The options of the cube. -/
def cubeOptions : CDOptions where
  unit := 1
  styles := [(4, { over := true, labels := [{ text := "f", side := .on, pos := 1 / 4 }] }),
    (6, { over := true })]

/-- Two and three functors with transformations between them. -/
def cells : CommDiagram where
  objects := #["\\mathcal{C}", "\\mathcal{D}", "\\mathcal{E}"]
  pos := #[(0, 0), (3 / 2, 0), (3, 0)]
  arrows := [{ src := 0, tgt := 1, label := "F", bend := 3 },
    { src := 0, tgt := 1, label := "G", bend := -3, swap := true },
    { src := 1, tgt := 2, label := "H", bend := 4 }, { src := 1, tgt := 2, label := "K" },
    { src := 1, tgt := 2, label := "L", bend := -4, swap := true }]
  twoCells := [⟨0, 1, "\\alpha"⟩, ⟨2, 3, "\\beta"⟩, ⟨3, 4, "\\gamma"⟩]

/-- The options of the 2-cells: one with three shafts, and a label near the start of an arrow. -/
def cellOptions : CDOptions where
  styles := [(3, { label := some { text := "", pos := 1 / 6 } })]
  cells := [(1, { style := { shaft := .triple } })]

/-- The snake lemma without its connecting map. -/
def snakeRows : CDGrid where
  rows := [["", "\\ker\\alpha", "\\ker\\beta", "\\ker\\gamma", ""], ["", "A", "B", "C", "0"],
    ["0", "A'", "B'", "C'", ""],
    ["", "\\operatorname{coker}\\alpha", "\\operatorname{coker}\\beta",
      "\\operatorname{coker}\\gamma", ""]]
  arrows := [((0, 1), (0, 2)), ((0, 2), (0, 3)), ((1, 1), (1, 2)), ((1, 2), (1, 3)),
    ((1, 3), (1, 4)), ((2, 0), (2, 1)), ((2, 1), (2, 2)), ((2, 2), (2, 3)), ((3, 1), (3, 2)),
    ((3, 2), (3, 3)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3)), ((1, 1), (2, 1)),
    ((1, 2), (2, 2)), ((1, 3), (2, 3)), ((2, 1), (3, 1)), ((2, 2), (3, 2)),
    ((2, 3), (3, 3))].map fun (a, b) => { src := a, tgt := b }
  extraRow := [(1, 12)]

/-- The snake lemma: the connecting map goes around the diagram and over three arrows. -/
def snake : CDGrid :=
  let y := ((snakeRows.center (1, 0)).2 + (snakeRows.center (2, 0)).2) / 2
  let right := (snakeRows.center (0, 4)).1 + 3 / 4
  let left := (snakeRows.center (0, 0)).1 - 3 / 4
  { snakeRows with arrows := snakeRows.arrows ++
      [{ src := (0, 3), tgt := (3, 1), label := "\\delta"
         style := { over := true, label := some { text := "", pos := 9 / 20 }
                    path := .through [(right, (snakeRows.center (0, 0)).2), (right, y), (left, y),
                      (left, (snakeRows.center (3, 0)).2)] } }] }

/-- Loops on the four sides, arrows beside each other, and a loop with two shafts. -/
def loops : CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 0), (1, 0), (2, 0), (3, 0)]
  arrows := [{ src := 0, tgt := 0, label := "a" }, { src := 1, tgt := 1, label := "b" },
    { src := 2, tgt := 2, label := "c", bend := -1 }, { src := 3, tgt := 3, label := "d" },
    { src := 0, tgt := 0 }, { src := 0, tgt := 1, label := "p" },
    { src := 1, tgt := 0, label := "q" }, { src := 1, tgt := 2 }, { src := 1, tgt := 2 },
    { src := 1, tgt := 2 }]

/-- The styles of the loops. -/
def loopOptions : CDOptions where
  styles := [(1, { path := .loop .below (3 / 2), shaft := .double }), (2, { source := .tail }),
    (3, { path := .loop .right, target := .twoHeads }), (4, { path := .loop .left })]

/-- A quiver with a loop. -/
def quiver : FinQuiver where
  vertices := #["1", "2", "3"]
  pos := #[(0, 0), (1, 0), (2, 0)]
  arrows := [(0, 1, "a"), (1, 2, "b"), (1, 1, "c")]

theorem more_clean :
    [pullback.picture, pushout.picture, (cube.panelWith cubeOptions).picture, snake.picture,
        (loops.panelWith loopOptions).picture].all
      (fun p => p.problems = [] ∧ p.inexact = [] ∧ p.hidden = []) = true ∧
    ((cells.panelWith cellOptions).picture.problems = [] ∧
      (cells.panelWith cellOptions).picture.hidden = []) := by
  decide +kernel

/-- The corner marks: in the pullback at its first object and open toward the opposite one, and in the
pushout at the last object and open toward the first. -/
theorem corner_marks :
    let corners (g : CDGrid) := g.panel.body.filterMap fun
      | .leaf (.annot n (.corner p q)) => some (n, p, q)
      | _ => none
    corners pullback = [("corner0", .anchor "v1", .anchor "v4")] ∧
    corners pushout = [("corner0", .anchor "v3", .anchor "v0")] := by
  decide +kernel

/-- The 2-cell from `F` to `G` goes straight down from a quarter to three quarters of the way between
the middles of the two arrows, in two lines on the two sides of that way, and its tip is there. -/
theorem cell_places :
    (cells.arrowPoint cellOptions 0 (1 / 2), cells.arrowPoint cellOptions 1 (1 / 2)) =
      ((9 / 8, 27 / 32), (9 / 8, -27 / 32)) ∧
    (cells.panel.body.filterMap fun
        | .leaf (.path "cell0" (.segs ss) ..) => some ss
        | _ => none) =
      [[.move (.nudge (.pt (9 / 8, 27 / 64)) (7 / 5, 0)),
        .line (.nudge (.pt (9 / 8, -27 / 64)) (7 / 5, 9 / 4)),
        .move (.nudge (.pt (9 / 8, 27 / 64)) (-7 / 5, 0)),
        .line (.nudge (.pt (9 / 8, -27 / 64)) (-7 / 5, 9 / 4))]] := by
  decide +kernel

/-- A style without a path keeps the bend and the loop of the data, and a loop is never drawn
between two objects. -/
theorem kept_paths :
    (loops.styleOf loopOptions 2).path = .loop .below (3 / 2) ∧
    (cells.styleOf { styles := [(0, .mono)] } 0).path = .bend (3 / 8) ∧
    (square.styleOf { styles := [(0, { path := .loop })] } 0).path = .straight ∧
    (loops.styleOf { styles := [(0, { path := .bend 1 })] } 0).path = .loop .above 1 := by
  decide +kernel

/-- Straight arrows between the same two objects stand 6 points apart, in both directions, and an
arrow with a shift of its own or on another path does not count. -/
theorem parallel_shifts :
    [5, 6, 7, 8, 9].map (fun k => loops.shiftOf loopOptions k (loops.arrows.getD k default)) =
      [3, 3, 6, 0, -6] ∧
    loops.shiftOf { styles := [(8, { shift := some 1 })] } 7 (loops.arrows.getD 7 default) = 3 := by
  decide +kernel

/-! ### Gaps -/

/-- Two arrows go over two others in the cube, each with a gap. -/
theorem cube_crossings :
    cube.crossings cubeOptions = [(4, 1, true), (6, 3, true)] ∧ cube.crossings = [] := by
  decide +kernel

/-- The arrow under another one has two pieces with exact places: the gap is about the middle of the
segment between the two centers, 3 points and half a shaft to each side. -/
theorem cube_gap :
    ((cube.panelWith cubeOptions).body.filterMap fun
        | .leaf (.path n (.segs ss) ..) => if (n.startsWith "a1") && n.length < 5 then some (n, ss)
          else none
        | _ => none).take 2 =
      [("a1", [.move (.border "v4" (.anchor "v6")),
          .line (.nudge (.between (.anchor "v4") (.anchor "v6") (1 / 2)) (0, 3))]),
        ("a1-1", [.move (.nudge (.between (.anchor "v4") (.anchor "v6") (1 / 2)) (0, -3)),
          .line (.border "v6" (.anchor "v4"))])] := by
  decide +kernel

/-- The connecting map of the snake lemma goes over three arrows. -/
theorem snake_crossings :
    snake.toCommDiagram.crossings snake.drawOptions =
      [(19, 13, true), (19, 14, true), (19, 15, true)] := by
  decide +kernel

/-- Two diagonals and a third arrow that crosses one of them close to its target. -/
def close : CommDiagram where
  objects := #["A", "B", "C", "D"]
  pos := #[(0, 1), (1, 1), (0, 0), (1, 0)]
  arrows := [{ src := 0, tgt := 3 }, { src := 2, tgt := 1 }, { src := 2, tgt := 3 }]

/-- The third arrow goes by a point near the target of the first one. -/
def closeOptions : CDOptions where
  styles := [(1, { over := true }), (2, { over := true, path := .through [(19 / 20, 1 / 10)] })]

/-- Where a gap would leave no end of an arrow there is none, and the list of the crossings says so.
So no tip of an arrow turns around. With a unit three times as large there is room for both. -/
theorem close_crossings :
    close.crossings closeOptions = [(1, 0, true), (2, 0, false), (2, 1, false)].filter (·.2.1 = 0) ∧
    close.crossings { closeOptions with unit := 9 / 2, scale := 60 } =
      [(1, 0, true), (2, 0, true)] := by
  decide +kernel

/-- Of two arrows that are both marked to go over, the later one does. -/
theorem both_over :
    close.crossings { styles := [(0, { over := true }), (1, { over := true })] } =
      [(1, 0, true)] := by
  decide +kernel

/-! ### Grids -/

/-- The columns of the pullback, in points, and its objects: empty cells have none. -/
theorem pullback_layout :
    pullback.filled.map (·.1) = [(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)] ∧
    pullback.colAt 1 - pullback.colAt 0 =
      (cdTextSize "$T$").1 / 2 + 36 + (cdTextSize "$X \\times_Z Y$").1 / 2 ∧
    pullback.toCommDiagram.Valid = true ∧
    (pushout.colGap 0, pushout.rowGap 0) = (53, 30) ∧
    { pushout with origins := true }.colAt 1 = 53 := by
  decide +kernel

/-! ### All styles -/

/-- The hooks and the harpoons at both ends, by the half of the tip that is drawn: seen from the source,
the left one is on the left at the target, and the tips at the source are set on the path turned
around. -/
theorem halves :
    ([CDEnd.hook, .hook true, .harpoon, .harpoon true].map fun e =>
      ((e.tips .single true).map (·.half), (e.tips .single false).map (·.half))) =
      [([.right], [.left]), ([.left], [.right]), ([.right], [.left]), ([.left], [.right])] := by
  decide +kernel

/-- The styles of the chart, by name. -/
def styles : List (String × CDStyle) :=
  let label (side : CDSide) (text : String) (pos : Rat := 1 / 2) : CDLabel := { text, side, pos }
  [("plain", {}), ("mono", .mono), ("epi", .epi), ("inclusion", .inclusion),
    ("hook right", .inclusion true), ("maps to", .mapsTo),
    ("equality", .equality), ("implies", .implies), ("triple", { shaft := .triple }),
    ("triple line", { shaft := .triple, target := .none }), ("harpoon", { target := .harpoon }),
    ("harpoon right", { target := .harpoon true }),
    ("both ends", { source := .head }),
    ("two harpoons", { source := .harpoon, target := .harpoon }),
    ("iff", { source := .head, shaft := .double }),
    ("double mono", { source := .tail, shaft := .double }),
    ("double epi", { target := .twoHeads, shaft := .double }),
    ("double hook", { source := .hook, shaft := .double }),
    ("double maps to", { source := .bar, shaft := .double }),
    ("double harpoon", { target := .harpoon, shaft := .double }),
    ("triple mono", { source := .tail, shaft := .triple }),
    ("triple both", { source := .head, shaft := .triple }),
    ("mono, epi, dashed", { source := .tail, target := .twoHeads, dash := .dashed }),
    ("dotted", { dash := .dotted }),
    ("squiggly", { squiggly := true }), ("double squiggly", { squiggly := true, shaft := .double }),
    ("double dashed", { dash := .dashed, shaft := .double }), ("bent", { path := .bend (1 / 4) }),
    ("bent double", { path := .bend (1 / 4), shaft := .double }),
    ("bent triple, cut", { path := .bend (1 / 4), shaft := .triple
                           labels := [label .on "\\beta"] }),
    ("out and in", { path := .outIn (1 / 4) (1 / 4) }),
    ("loose", { path := .outIn (1 / 4) (1 / 2) (3 / 2) }),
    ("description", { labels := [label .on "f"] }), ("marking", { labels := [label .over "/"] }),
    ("sloped", { path := .bend (1 / 4)
                 labels := [{ label .left "\\sim" (1 / 4) with sloped := true },
                   label .right "g" (3 / 4)] }),
    ("shifted", { shift := some 6 }),
    ("shortened", { shorten := (5, 10) }),
    ("through", { path := .through [(0, 1 / 2), (1, 1 / 2)] }),
    ("double through", { path := .through [(0, 1 / 2), (1, 1 / 2)], shaft := .double }),
    ("anchors", { sourceAnchor := some .north, targetAnchor := some .north
                  path := .curve (0, 2 / 3) (1, 2 / 3) }),
    ("accent", { ink := some (.accent 0) }),
    ("phantom", { phantom := true, labels := [label .on "\\vdots"] })]

/-- One arrow between two objects, in the style `st`. -/
def one (st : CDStyle) : Panel Rat :=
  CommDiagram.panelWith
    { objects := #["A", "B"], pos := #[(0, 0), (1, 0)], arrows := [{ src := 0, tgt := 1 }] }
    { styles := [(0, st)] }

/-- All styles, six in a row, with their names below. -/
def chart : Picture Rat where
  width := 520
  title := "The arrow styles of commutative diagrams"
  elems := styles.zipIdx.flatMap fun ((name, st), i) =>
    let x : Rat := 3 * (i % 6 : Nat)
    let y : Rat := -(3 / 2 : Rat) * (i / 6 : Nat)
    [(panel s!"p{i}" (one st)).elem |>.shift (x, y),
      node s!"t{i}" name |>.pos (.pt (x + 3 / 4, y - 1 / 2)) |>.textSize 7]

theorem chart_clean : chart.problems = [] ∧ chart.inexact = [] ∧ chart.hidden = [] := by
  decide +kernel

/-- Every style but the phantom draws one arrow, from its source to its target. -/
theorem styles_drawn : styles.all (fun (_, st) => (one st).drawnArrows =
    if st.phantom then [] else [(("a0", "v0"), "a0", "v1")]) = true := by
  decide +kernel

/-! ### Claims -/

/-- Maps for the square: `ℤ/4 → ℤ/2` and two maps to it. -/
def maps : FinMaps where
  card := #[4, 2, 4, 2]
  fn := #[#[0, 1, 0, 1], #[1, 2, 3, 0], #[1, 0], #[0, 1, 0, 1]]

/-- The styles that the maps of the square have: two are onto and one is a bijection. -/
def honest : CDOptions where
  styles := [(0, .epi), (1, { source := .hook, target := .twoHeads }), (2, .mono)]

theorem claims : maps.Commutes square = true ∧ maps.CDStylesHold square honest = true ∧
    maps.CDStylesHold square { styles := [(0, .mono)] } = false ∧
    maps.CDStylesHold square { styles := [(0, .inclusion)] } = false ∧
    maps.CDStylesHold square { styles := [(1, .equality)] } = false ∧
    maps.CDStylesHold square
      { styles := [(3, { labels := [{ text := "\\cong" }] })] } = false := by
  decide +kernel

/-- The label of an isomorphism is known in each way to write it: arrow 3 is not a bijection, and
arrow 1 is one. Another label states nothing. -/
theorem iso_labels :
    let holds (k : Nat) (s : String) : Bool :=
      maps.CDStylesHold square { styles := [(k, { labels := [{ text := s }] })] }
    ["\\cong", "$\\cong$", " $ \\cong $ ", "{\\cong}", "≅", "$≅$", "\\simeq", "$\\simeq$", "≃"].all
        (fun s => !holds 3 s && holds 1 s) = true ∧
      holds 3 "f" = true ∧ holds 3 "\\sim" = true := by
  decide +kernel

/-! ### Planted defects -/

/-- The square with its arrow `h` to the wrong object. -/
def wrongObject : CommDiagram :=
  { square with arrows := square.arrows.set 2 { src := 1, tgt := 2, label := "h" } }

/-- The square with an arrow to an object that does not exist. -/
def noObject : CommDiagram :=
  { square with arrows := square.arrows.set 2 { src := 1, tgt := 7, label := "h" } }

/-- The pullback with an arrow to an empty cell. -/
def emptyCell : CDGrid :=
  { pullback with arrows := pullback.arrows.set 3 { src := (1, 1), tgt := (0, 2) } }

/-- A panel in which the last line of one arrow is moved to another object. -/
def wrongLine : Panel Rat :=
  { square.panel with body := square.panel.body.map fun
      | .leaf (.path "a2" _ st ls) =>
        .leaf (.path "a2" (.segs [.move (.border "v1" (.anchor "v2")),
          .line (.border "v2" (.anchor "v1"))]) st ls)
      | e => e }

/-- An arrow to a wrong object is seen in what the panel draws, in the data or in a line of the
panel; and a diagram with an arrow to no object is not valid. -/
theorem planted :
    wrongObject.panel.drawnArrows ≠ square.panel.drawnArrows ∧
    wrongLine.drawnArrows ≠ square.panel.drawnArrows ∧
    maps.Commutes wrongObject = false ∧
    noObject.Valid = false ∧ emptyCell.Valid = false := by
  decide +kernel

/-! ### Checks in compiled code -/

/-- The texts whose estimated sizes are compared with the measured ones. -/
def texts : List String :=
  ["A", "X \\times_Z Y", "\\operatorname{Hom}(A,B)", "\\mathbb{Z}/12", "ℤ/12", "\\ker\\alpha",
    "\\operatorname{coker}\\beta", "H^n(X;\\mathbb{Z})", "\\mathcal{F}\\otimes\\mathcal{G}",
    "A_1 \\oplus A_2 \\oplus A_3", "\\varinjlim_i F_i", "\\pi_1(S^1 \\vee S^1)", "MMMM", "iiii",
    "\\operatorname{Spec} k[x,y]", "0", "L_{n+1}^{2}", "A'", "\\mathrm{GL}_n(\\mathbb{R})",
    "\\text{sheaves on } X", "π₆(S³)", "A\\,B"]

/-- The measure of the light theme with the text engine of the pictures. -/
def measure : Measure := Theme.light.measure .tex

/-- The pictures of the checks, by name. -/
def pictures : List (String × Picture Rat) :=
  [("beside", beside), ("square", linkedSquare), ("pullback", pullback.picture),
    ("pullback-measured", (pullback.measured measure).picture), ("pushout", pushout.picture),
    ("cube", (cube.panelWith cubeOptions).picture 240),
    ("cells", (cells.panelWith cellOptions).picture 260), ("snake", snake.picture),
    ("loops", (loops.panelWith loopOptions).picture),
    ("close", (close.panelWith closeOptions).picture 90),
    ("quiver", (panel "" quiver).picture),
    ("chart", chart)]

/-- The checks that need compiled code. -/
def checks : Array (String × Bool) :=
  (pictures.map fun (name, pic) =>
      (s!"commutative diagrams: every mark of `{name}` is seen, in both themes",
        pic.visibility.isEmpty)).toArray ++
    (texts.map fun s =>
      let b := measure.text (cdText s) none none
      let w := cdTextWidth (cdText s)
      (s!"commutative diagrams: the estimated size of `{s}` is near the measured one",
        b.width - 9 ≤ w && w ≤ b.width * (13 / 10) + 6 &&
          b.height + b.depth - 4 ≤ cdTextHeight (cdText s))).toArray ++
    #[("commutative diagrams: an arrow to an object that does not exist is a problem",
        noObject.panel.picture.problems == [.unknownName "a2" "v7"]),
      ("commutative diagrams: an arrow to an empty cell is a problem",
        emptyCell.picture.problems == [.unknownName "a3" "v5"]),
      ("commutative diagrams: the columns of a measured grid are as wide as their texts",
        let g := pullback.measured measure
        let b := measure.text "$X \\times_Z Y$" none none
        g.colWidth 1 == b.width + 2 * measure.innerSep && g.panel.drawnArrows ==
          pullback.panel.drawnArrows && g.picture.problems.isEmpty)]

/-- The golden files of the chart of the styles and of the snake lemma in `examples/`: the SVG of
each in the light and in the dark theme, and a PNG in the light one. `update` writes them. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r := #[]
  for (name, pic) in [("arrows", chart), ("snake", snake.picture)] do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      let stem := s!"panel-commutative-{name}{suffix}"
      let svg := ((pic.toSvg { theme }).toOption.getD "").toUTF8
      let png := if suffix.isEmpty then
        [(s!"{stem}.png", (pic.toPng { theme }).toOption.getD .empty)] else []
      for (file, bytes) in (s!"{stem}.svg", svg) :: png do
        let path : System.FilePath := "examples" / file
        if update then
          IO.FS.writeBinFile path bytes
          IO.println s!"wrote {path}"
        else
          let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
          r := r.push (s!"commutative diagrams golden {path}: same",
            !bytes.isEmpty && old.data == bytes.data)
  return r

/-- Writes the pictures of the checks as PNG files into the folder `dir`, to look at. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, pic) in pictures do
    match pic.toPng with
    | .ok bytes => IO.FS.writeBinFile (dir / s!"commutative-{name}.png") bytes
    | .error e => throw (.userError e)

end PILeanTest.PanelCommDiagrams
