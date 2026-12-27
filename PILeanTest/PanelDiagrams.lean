/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILeanTest.AlgebraDiagrams
import PILeanTest.ComplexDiagrams
import PILeanTest.NumberDiagrams
import PILeanTest.PanelReaders

/-!
# Diagrams as panels: exact shapes, names and planted defects

* **Every kind.** Each diagram of the test suites (graphs, orders, Young shapes and tableaux,
  permutations, trees, set systems, lattice paths, polyominoes, commutative diagrams, group tables
  and graphs, quivers, plots of sequences, cells of numbers, lattices of the plane, zeros and poles)
  is a panel beside a text. The picture has no problem and no floating part, its elements read back
  are the shapes of the marks, and each mark is at its exact points, moved with the panel.
* **What can hide a mark.** The diagrams whose filled cells or circles touch, or that have a double
  line, are listed by name with the routes. Without the insides only the double line is left.
* **Names.** The names of the marks of a commutative square, a two-cell and a tableau.
* **Trust.** An author can link a theorem to a picture of two diagrams with an arrow between them,
  by names, with the class `linked`.
* **Drawing.** Every mark of an order beside a tree is seen in both themes. Marks that draw one line
  twice are reported by `Picture.visibility`: the middle cell of a row of a tableau, whose sides are
  those of its neighbors, and an arrowhead, which is drawn on the end of its arrow.
* **Planted defects.** A moved mark, a changed text, a changed stroke and a dropped mark are each
  seen in what is read back; a rectangle with a moved corner, a leaf with a label and a named
  coordinate are no shape.

## Main definitions

* `sample`, `checks`, `writeFiles` (`pilean-test --panel-out DIR`).
-/

namespace PILeanTest.PanelDiagrams

open Lean Meta PILean PILean.Diagram PILean.Picture PILean.Trust PILeanTest.PanelReaders

/-! ### Fixtures -/

/-- The diagrams of the test suites, at least one of each kind. -/
def every : Array (String × Diagram) :=
  Diagrams.figures ++ AlgebraDiagrams.figures ++ NumberDiagrams.figures ++ ComplexDiagrams.figures

/-- A diagram beside a panel of one text, so that the diagram is moved. -/
def beside (d : Diagram) : Picture Rat :=
  Panel.row [panel "note" [node "n" "$x$" |>.pos at(0, 0)], panel "d" d] |>.picture

/-- A tableau. -/
def fillings : Tableau := { entries := [[1, 1, 2], [2, 3]] }

/-- A tree of three vertices. -/
def branches : Forest := { n := 3, parent := fun c => [none, some 0, some 0].getD c none }

/-- The example of the documentation of `PILean.Panel.Diagram`: a tableau beside a tree, with an
arrow from an entry to the root. -/
def sample : Picture Rat :=
  Panel.row [panel "shape" fillings.figure.outlined, panel "tree" branches.figure]
    |>.add [arrow "shape.t0-2" "tree.v0"]
    |>.picture

/-- The cube as an order beside the tree, with an arrow from a vertex to a vertex. -/
def joined : Picture Rat :=
  Panel.row [panel "order" Diagrams.cube, panel "tree" branches.figure]
    |>.add [arrow "order.v7" "tree.v0" |>.dashed]
    |>.picture

/-! ### Trust -/

/-- The sample as a figure. -/
@[figure] def linkedSample : Picture Rat := sample

/-- A statement for the test of the links: the figure is the sample. -/
theorem linkedSample_spec : linkedSample = sample ∧ figure_pins% linkedSample :=
  ⟨rfl, by figure_pins⟩

figure_links linkedSample linkedSample_spec

/-- info: "linked none" -/
#guard_msgs in
#eval show MetaM String from do
  let c ← match ← linkClass ``linkedSample ``linkedSample_spec {} with
    | .ok .linked => pure "linked"
    | .ok _ => pure "of another class"
    | .error m => m.toString
  return s!"{c} {← compiledPictureProblem? ``sample}"

/-! ### Checks -/

/-- The words of the routes by which marks of a picture can be hidden. -/
def routes (pic : Picture Rat) : List String := (pic.hidden.map (·.2.word)).eraseDups

/-- The diagrams in which a mark can be hidden, with the routes: those with tinted insides that
touch or cross each other, and the one with a double line. In the table, the line of a cell is also
on the inside of the cell beside it, in a color near its own. Each other diagram has none. -/
def covered : List (String × List String) :=
  [("diagram-young", ["covers"]), ("diagram-venn", ["covers"]), ("diagram-ferrers", ["covers"]),
    ("diagram-cayley-table", ["covers", "under"]), ("diagram-two-cell", ["covers"])]

/-- The same without the insides: the double line is left. -/
def doubled : List (String × List String) := [("diagram-two-cell", ["covers"])]

/-- The points of the marks of the panel `d` of `beside d`, each less those of the diagram: one
vector, when the diagram is moved and nothing else. -/
def moves (d : Diagram) : List (Option Diagram.QPoint) :=
  let locs := (beside d).plan.marks.drop 1 |>.map (·.shape.locs.map worldPoint?)
  let points := d.marks.map (·.shape.points)
  if locs.map (·.length) == points.map (·.length) then
    ((locs.flatten.zip points.flatten).map fun (a, b) => a.map fun a => (a.1 - b.1, a.2 - b.2))
      |>.eraseDups
  else []

/-- What the elements of a diagram tell after `f` has changed its marks. -/
def sees (f : List Mark → List Mark) (d : Diagram) : Bool :=
  let d' := { d with marks := f d.marks }
  (shapes? d'.elems).isSome && shapes? d'.elems != some (d.marks.map (drawnShape ·.shape))

/-- Facts that are computed: places, names and lists. -/
def dataChecks : Array (String × Bool) :=
  #[("panel diagrams: sample: no problem, no floating part, nothing that can hide a mark",
      decide (sample.problems = [] ∧ sample.inexact = [] ∧ sample.hidden = [])),
    -- The entry and the root are at the places of the tableau and of the tree, moved.
    ("panel diagrams: sample places",
      decide ((sample.plan.center? "shape.t0-2").bind SLoc.world? = some (5 / 2, 3 / 2) ∧
          (sample.plan.center? "tree.v0").bind SLoc.world? = some (9 / 2, 3 / 2))),
    ("panel diagrams: square names",
      decide (AlgebraDiagrams.square.names =
        ["a0", "a0-tip", "a0-tip-1", "a0-label", "a1", "a1-tip", "a1-tip-1", "a1-label",
          "a2", "a2-tip", "a2-tip-1", "a2-label", "a3", "a3-tip", "a3-tip-1", "a3-label",
          "v0", "v1", "v2", "v3"])),
    ("panel diagrams: twoCell names",
      decide (AlgebraDiagrams.twoCell.names =
        ["a0", "a0-tip", "a0-label", "a1", "a1-tip", "a1-label", "a2", "a2-tip", "a2-tail",
          "a2-label",
          "a3", "a3-tip", "a3-label", "cell0", "cell0-tip", "cell0-label", "v0", "v1", "v2"])),
    ("panel diagrams: fillings names",
      decide (fillings.figure.names =
        ["c0-0", "c0-1", "c0-2", "c1-0", "c1-1", "t0-0", "t0-1", "t0-2", "t1-0", "t1-1"])),
    -- The shapes of a square, read back from its elements, are those of its marks.
    ("panel diagrams: square shapes",
      decide (shapes? AlgebraDiagrams.square.elems =
        some (AlgebraDiagrams.square.marks.map (drawnShape ·.shape)))),
    -- Two arrows of one number and other ends have one key: the key has the number only.
    ("panel diagrams: arrow key",
      decide ((Part.arrow 1 0 2).key = (Part.arrow 1 3 4).key))]

/-- The checks of diagrams as panels. -/
def checks : Array (String × Bool) :=
  let sq := AlgebraDiagrams.square
  let at_ (k : Nat) (f : Shape → Shape) := (List.modify · k fun m => { m with shape := f m.shape })
  let rect := Shape.toLeaf "r" (.rect (0, 0) (1, 1))
  dataChecks ++ every.flatMap (fun (n, d) =>
    #[(s!"panel diagrams: {n}: no problem and no floating part",
        (beside d).problems.isEmpty && (beside d).inexact.isEmpty),
      (s!"panel diagrams: {n}: the elements read back are the marks",
        shapes? d.elems == some (d.marks.map (drawnShape ·.shape))),
      (s!"panel diagrams: {n}: a name for each mark, no two alike",
        d.names.length == d.marks.length && d.names.eraseDups.length == d.names.length),
      (s!"panel diagrams: {n}: every mark at its points, moved with the panel",
        (moves d).length == 1 && (moves d).all fun v => v.any (·.1 != 0)),
      (s!"panel diagrams: {n}: what can hide a mark",
        routes (beside d) == (covered.lookup n).getD []),
      (s!"panel diagrams: {n}: what can hide a mark without the insides",
        routes (beside d.outlined) == (doubled.lookup n).getD [])]) ++
  #[("panel diagrams: a moved mark is seen", sees (at_ 19 fun
      | .text s p side => .text s (p.1 + 1 / 1000, p.2) side
      | s => s) sq),
    ("panel diagrams: a changed text is seen", sees (at_ 19 fun
      | .text s p side => .text (s ++ "'") p side
      | s => s) sq),
    ("panel diagrams: a text on another side is seen", sees (at_ 3 fun
      | .text s p _ => .text s p .left
      | s => s) sq),
    ("panel diagrams: a dashed line is seen", sees (at_ 0 fun
      | .path ps _ => .path ps .dashed
      | s => s) sq),
    ("panel diagrams: a dropped mark is seen", sees (·.eraseIdx 5) sq),
    ("panel diagrams: the unchanged square is not", !sees id sq),
    ("panel diagrams: a rectangle is a shape", (shapeOfLeaf? rect).isSome),
    ("panel diagrams: a rectangle with a moved corner is not a rectangle",
      match rect with
      | .path n (.segs ss r) st ls =>
        shapeOfLeaf? (.path n (.segs (ss.set 1 (.line (.pt (2, 0)))) r) st ls) !=
          some (.rect (0, 0) (1, 1))
      | _ => false),
    ("panel diagrams: a node at a named coordinate is no shape",
      (shapeOfLeaf? (.node "n" (.anchor "a") "$x$" .center {} [] [])).isNone),
    ("panel diagrams: the circles of a set system are translucent",
      let fills := Diagrams.venn.elems.filterMap fun
        | .leaf (.path _ (.segs [.circle ..] _) st _) => some st.fillOpacity
        | _ => none
      fills == List.replicate 3 (some (3 / 10))),
    ("panel diagrams: every mark of an order, a tree and an arrow is seen, in both themes",
      joined.problems.isEmpty && joined.visibility.isEmpty),
    ("panel diagrams: in a tableau, only a cell whose sides are those of its neighbors is reported",
      sample.visibility.all fun m => (m.splitOn "shape.c0-1:").length == 2),
    ("panel diagrams: in a square, only an arrowhead on the end of its arrow is reported",
      (panel "sq" sq).picture.visibility.all fun m => (m.splitOn "-tip").length == 2)]

/-- Writes the diagrams as pictures of one panel, and the sample, as PNG files into the folder
`dir`, to look at. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, pic) in every.map (fun (n, d) => (n, (panel "d" d).picture)) ++
      #[("diagram-sample", sample), ("diagram-joined", joined)] do
    match pic.toPng with
    | .ok bytes => IO.FS.writeBinFile (dir / s!"panels-{name}.png") bytes
    | .error e => throw (.userError e)

end PILeanTest.PanelDiagrams
