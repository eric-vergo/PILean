/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Two explorers

Families of figures over a grid of two parameters (`Explorer.family₂`):

* `cayleyExplorer`: the Cayley graph of `ℤ/n` for one generator `a`, for `n = 5, …, 12` and
  `a = 1, …, 4` (32 frames, `a` played). The arrows go from `g` to `g + a mod n` for `g < n`, with
  one line for each pair `{g, g + a}` when `2a ≡ 0 mod n`.
* `latticeExplorer`: the lattice `ℤ (1, 0) + ℤ ω₂` in the window `[-3, 3] × [-2, 2]` as its
  second period `ω₂ = (x, y)` moves over `x = 0, 1/4, 1/2, 3/4` and `y = 1/2, 3/4, 1` (12
  frames, `y` played). The dots are the points `m ω₁ + n ω₂` of the window, and the fundamental
  parallelogram is `0, ω₁, ω₁ + ω₂, ω₂`.

`checks` compares the arrows with the additions (`dataChecks`) and renders the explorers.
-/

namespace PILeanTest.Explorers

open PILean PILean.Diagram

/-! ### Cayley graphs of `ℤ/n` -/

/-- Addition modulo `n` on `0, …, n - 1`, the elements named by their numbers. -/
def zmod (n : Nat) : FinMagma := { n, mul := fun a b => a + b }

/-- The generator `a mod n` as an element of `Fin n` (none for `n = 0`). -/
def generator (n a : Nat) : List (Fin n) := if h : 0 < n then [⟨a % n, Nat.mod_lt _ h⟩] else []

/-- The Cayley graph of `ℤ/n` for the generator `a`, the elements on a circle. -/
def cayleyData (n a : Nat) : CommDiagram :=
  (zmod n).cayley (generator n a) (FinMagma.circlePositions n)

/-- The figure of `(n, a)`: the Cayley graph, titled. -/
def cayleyDiagram (n a : Nat) : Diagram :=
  { (zmod n).cayleyFigure (generator n a) (FinMagma.circlePositions n) with
    title := s!"The Cayley graph of ℤ/{n} for the generator {a}", width := 300 }

/-- The moduli `n = 5, …, 12`. -/
def moduli : ExplorerParam Nat :=
  { name := "n", values := #[5, 6, 7, 8, 9, 10, 11, 12], label := toString }

/-- The generators `a = 1, …, 4`. -/
def generators : ExplorerParam Nat := { name := "a", values := #[1, 2, 3, 4], label := toString }

/-- The pairs `(g, g + a mod n)` for `g < n`. When `2a ≡ 0 mod n` (the generator is an
involution), only the pairs with `g < g + a mod n`, each pair once. -/
def cayleyPairs (n a : Nat) : List (Nat × Nat) :=
  (List.range n).filterMap fun g =>
    let t := (g + a) % n
    if (2 * a) % n == 0 && !(g < t) then none else some (g, t)

/-- The frame of `(n, a)`. -/
def cayleyFrame (n a : Nat) : ExplorerFrame := ExplorerFrame.ofPlane (cayleyDiagram n a).toPlane

/-- The Cayley graphs of `ℤ/n` for one generator, `n` on the slider and `a` played. -/
@[figure illustration]
def cayleyExplorer : Explorer := Explorer.family₂ moduli generators cayleyFrame

/-! ### A lattice whose second period moves -/

/-- The lattice of the periods `(1, 0)` and `(x, y)` in the window `[-3, 3] × [-2, 2]`. -/
def lattice (x y : Rat) : PlaneLattice :=
  { w1 := (1, 0), w2 := (x, y), lo := (-3, -2), hi := (3, 2) }

/-- The figure of `(x, y)`: the lattice, titled. -/
def latticeDiagram (x y : Rat) : Diagram :=
  { (lattice x y).figure with title := s!"The lattice ℤ(1, 0) + ℤ({x}, {y})" }

/-- The first coordinates of the second period. -/
def periodX : ExplorerParam Rat :=
  { name := "x", values := #[0, 1 / 4, 1 / 2, 3 / 4], label := toString }

/-- The second coordinates of the second period. -/
def periodY : ExplorerParam Rat :=
  { name := "y", values := #[1 / 2, 3 / 4, 1], label := toString }

/-- The frame of `(x, y)`. -/
def latticeFrame (x y : Rat) : ExplorerFrame := ExplorerFrame.ofPlane (latticeDiagram x y).toPlane

/-- The lattice `ℤ (1, 0) + ℤ (x, y)`, `x` on the slider and `y` played. -/
@[figure illustration]
def latticeExplorer : Explorer := Explorer.family₂ periodX periodY latticeFrame

/-- The explorers of this module by name. -/
def explorers : Array (String × Explorer) :=
  #[("explorer-cayley", cayleyExplorer), ("explorer-lattice", latticeExplorer)]

/-- The data of the figures at the points of the grid. -/
def dataChecks : Array (String × Bool) :=
  #[("explorer-cayley: the arrows join g and g + a mod n",
      moduli.values.all fun n => generators.values.all fun a =>
        (cayleyDiagram n a).arrows.map (fun x => (x.2.1, x.2.2)) == cayleyPairs n a &&
          (cayleyData n a).objects.toList == (List.range n).map toString),
    ("explorer-lattice: the periods are independent",
      periodX.values.all fun x => periodY.values.all fun y => (lattice x y).det != 0),
    ("a family has a frame for each value, in order: of one parameter, and of two parameters",
      let p : ExplorerParam Nat := { name := "p", values := #[1, 2, 3], label := toString }
      let q : ExplorerParam Nat := { name := "q", values := #[4, 5], label := toString }
      let frame := fun (w h : Nat) =>
        ({ cayleyFrame 5 1 with width := w.toFloat, height := h.toFloat } : ExplorerFrame)
      let sizes := fun (x : Explorer) => x.frames.map fun f => (f.width, f.height)
      sizes (.family p fun n => frame n 1) == #[(1, 1), (2, 1), (3, 1)] &&
        sizes (.family₂ p q frame) == #[(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)])]

/-- The checks of the explorers as a build renders them:
* each explorer is well formed and within the caps, and its count of frames is the count of its
  grid;
* every output renders (the poster's SVG, PNG and PDF, the SVG of every frame);
* the SVG of every frame is inert and is the inline picture of the poster's frame set;
* the frames have no layout problem;
* the page sees the name of the second parameter;
* the poster's PDF passes the structural check. -/
def checks : Array (String × Bool) :=
  dataChecks ++ explorers.flatMap fun (name, x) =>
    let os := Trust.ToOutputs.outputs x
    let fs := (os[0]?.bind fun o => o.frames ()).getD default
    #[(s!"{name}: well formed, within the caps", x.valid && x.svgBytes ≤ Explorer.maxBytes),
      (s!"{name}: every output renders", os.all fun o => (o.bytes ()).isOk),
      (s!"{name}: the outputs are the poster's SVG, PNG and PDF and one SVG per frame",
        os.map (·.format.name) == #["svg", "png", "pdf"] ++ Array.replicate x.frames.size "svg"),
      (s!"{name}: every frame is inert and is its file", (os.extract 3 os.size).zipIdx.all
        fun (o, k) => match o.bytes (), fs.frames[k]? with
          | .ok b, some i => Svg.isInert i.document && b == i.document.toUTF8
          | _, _ => false),
      (s!"{name}: no frame has a layout problem", x.problems.isEmpty),
      (s!"{name}: the page names both parameters", fs.axisName != "" && fs.stepName != "" &&
        fs.stepCaptions.size * fs.axisValues.size == fs.frames.size),
      (s!"{name}: the poster's PDF passes the structural check",
        match (os[2]?.map (·.bytes ()) : Option (Except String ByteArray)) with
        | some (.ok b) => (Pdf.check b).isOk
        | _ => false)]

end PILeanTest.Explorers
