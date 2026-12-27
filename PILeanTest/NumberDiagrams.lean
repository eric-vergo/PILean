/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILeanTest.Diagrams

/-!
# The gallery of plots of sequences, grids of numbers and lattices, and their checks

Figures of the kinds `SeqPlot`, `CellPlot` and `PlaneLattice`.

`checks` compares the values of a sequence on its range, the numbers marked in a grid, and the
lattice points that are drawn and marked with lists that are written out (`dataChecks`). The figures
pass the layout checks of plane figures in both themes. The points of a plot may stand closer than
markers of a geometric figure, but their discs never overlap. Hostile data is refused within the
caps.
-/

namespace PILeanTest.NumberDiagrams

open PILean PILean.Diagram PILeanTest.Diagrams

/-! ### Euler's totient -/

/-- Euler's totient: the number of `a < n` with `gcd n a = 1`. -/
def phi (n : Nat) : Nat := ((List.range n).filter fun a => Nat.gcd n a == 1).length

/-- Euler's totient on `1, …, 100`. -/
def totientPlot : SeqPlot := { lo := 1, hi := 100, series := [("φ(n)", fun n => phi n)] }

/-- The plot of Euler's totient. -/
@[figure illustration]
def totient : Diagram := { totientPlot.figure with title := "Euler's totient φ(n), 1 ≤ n ≤ 100" }

/-! ### A sieve of Eratosthenes -/

/-- True if `n` is prime: at least 2 and no divisor among `2, …, n - 1`. -/
def isPrime (n : Nat) : Bool := 2 ≤ n && (List.range' 2 (n - 2)).all fun d => n % d != 0

/-- The numbers `1, …, 100` in ten rows of ten, `1` at the top left, each written in its cell,
the primes marked. -/
def sievePlot : CellPlot where
  cells := (List.range 100).map fun i =>
    { key := i + 1, pos := ((i % 10 : Nat), -((i / 10 : Nat) : Int)), marked := isPrime (i + 1),
      text := toString (i + 1) }
  legend := "a prime"

/-- The sieve. -/
@[figure illustration]
def sieve : Diagram :=
  { sievePlot.figure with title := "The primes up to 100", width := 360 }

/-! ### The Gaussian primes -/

/-- True if the Gaussian integer `a + b i` is a Gaussian prime: on an axis, `|a + b|` is a prime
`≡ 3 (mod 4)`; elsewhere `a² + b²` is prime. -/
def gaussianPrime (a b : Int) : Bool :=
  if a = 0 || b = 0 then
    let k := (a + b).natAbs
    isPrime k && k % 4 == 3
  else isPrime (a.natAbs ^ 2 + b.natAbs ^ 2)

/-- The Gaussian integers `a + b i` with `|a|, |b| ≤ 4`, the Gaussian primes marked. -/
def gaussianLattice : PlaneLattice :=
  { w1 := (1, 0), w2 := (0, 1), lo := (-4, -4), hi := (4, 4), marked := gaussianPrime,
    plainInk := .faint }

/-- The Gaussian primes. -/
@[figure illustration]
def gaussian : Diagram :=
  { gaussianLattice.figure with title := "The Gaussian primes a + bi with |a|, |b| ≤ 4" }

/-! ### A lattice with a skew basis -/

/-- The lattice `ℤ (3/2, 1/2) + ℤ (1/2, 3/2)` in the window `[-3, 3]²`. -/
def skewLattice : PlaneLattice :=
  { w1 := (3 / 2, 1 / 2), w2 := (1 / 2, 3 / 2), lo := (-3, -3), hi := (3, 3) }

/-- The skew lattice. -/
@[figure illustration]
def skew : Diagram :=
  { skewLattice.figure with title := "The lattice ℤ(3/2, 1/2) + ℤ(1/2, 3/2)" }

/-! ### The gallery and the checks -/

/-- The figures by file stem. -/
def figures : Array (String × Diagram) :=
  #[("diagram-totient", totient), ("diagram-sieve", sieve), ("diagram-gaussian-primes", gaussian),
    ("diagram-skew-lattice", skew)]

/-- The gallery: each figure light and dark, as plane figures by file name. -/
def gallery : Array (String × Plane.Figure) :=
  figures.map (fun (n, d) => (n ++ ".svg", d.toPlane)) ++
    figures.map (fun (n, d) => (n ++ "-dark.svg", d.dark.toPlane))

/-- A plot of two sequences and a curve on `0, …, 12`, for the layout checks. -/
def smallPlot : SeqPlot :=
  { lo := 0, hi := 12,
    series := [("n mod 3", fun n => (n % 3 : Nat)), ("3 + n mod 5", fun n => (3 + n % 5 : Nat))],
    curves := [("n / 3", fun n => (n : Rat) / 3)] }

/-- The small plot. -/
def small : Diagram := smallPlot.figure

/-- The layouts have the properties they are drawn for. -/
def layoutChecks : Array (String × Bool) :=
  let L := totientPlot.layout
  #[("plot: the index axis of 1, …, 100 starts at 0 with ticks every 20",
      L.xlo == 0 && L.xstep == 20 && totientPlot.xticks L == [0, 20, 40, 60, 80, 100]),
    ("plot: the values 1, …, 96 are shown from 0 to 100 with ticks every 20",
      L.vlo == 0 && L.vhi == 100 && L.ystep == 20),
    ("plot: no point lies on an axis: the axes are a tenth of a unit outside the points",
      totient.data.length == 100 && totient.data.all fun (_, _, p) =>
        p.1 > SeqPlot.axisX L && p.2 > SeqPlot.axisY L),
    ("plot: the points of a plot of 100 indices are 1.35 pixels in radius, of 12 indices 3; \
        up to 140 indices, neighbours 450 / count apart keep a gap of more than half a point's \
        width",
      SeqPlot.dotRadiusFor 100 == 1.35 && SeqPlot.dotRadiusFor 12 == 3 &&
        [12, 50, 100, 140].all fun n =>
          450 / n.toFloat - 2 * SeqPlot.dotRadiusFor n > SeqPlot.dotRadiusFor n),
    ("grid: the sieve's cells are distinct", (sievePlot.cells.map (·.pos)).eraseDups.length == 100),
    ("lattice: the bound of the skew lattice covers its window: every point m ω₁ + n ω₂ with \
      |m|, |n| ≤ 20 in the window has |m|, |n| ≤ bound",
      let Λ := skewLattice
      ((List.range 41).flatMap fun (a : Nat) => (List.range 41).map fun (b : Nat) =>
        ((a : Int) - 20, (b : Int) - 20)).all fun (m, n) =>
          !Λ.inWindow (Λ.at_ m n) || (m.natAbs ≤ Λ.bound && n.natAbs ≤ Λ.bound)),
    ("lattice: the points on the axes record that they are on them",
      let fig := gaussian.toPlane
      let onAxes := fig.leaves.filter fun lf => lf.info.title == "vertex 4" ||
        lf.info.title == "vertex 36"
      onAxes.size == 2 && onAxes.all fun lf => lf.look.incidences.any fun r =>
        r.2 == "axis 0" || r.2 == "axis 1")]

/-- Hostile data is refused within the caps, before any work that grows with it. -/
def boundChecks : Array (String × Bool) :=
  let note := fun (d : Diagram) => d.marks.length == 1 && d.data.isEmpty && d.cells.isEmpty &&
    d.dots.isEmpty
  #[("bounds: a plot of a billion indices is a note",
      note (SeqPlot.figure { lo := 0, hi := 1000000000, series := [("n", fun n => n)] })),
    ("bounds: a plot of seven sequences is a note",
      note (SeqPlot.figure { lo := 0, hi := 3, series := List.replicate 7 ("n", fun n => n) })),
    ("bounds: a plot whose range is empty is a note",
      note (SeqPlot.figure { lo := 5, hi := 3, series := [("n", fun n => n)] })),
    ("bounds: a plot with a name of 10000 characters is a note",
      let long := String.ofList (List.replicate 10000 'a')
      note (SeqPlot.figure { lo := 0, hi := 3, series := [(long, fun n => n)] })),
    ("bounds: a plot of values near 10^40 is a note",
      let big : Nat → Rat := fun n => (10 : Rat) ^ 40 * n
      note (SeqPlot.figure { lo := 0, hi := 3, series := [("big", big)] })),
    ("bounds: a grid of a million cells is a note",
      let c : NumberCell := { key := 0, pos := (0, 0), marked := false }
      note (CellPlot.figure { cells := List.replicate 1000000 c })),
    ("bounds: a grid with a text of 10000 characters is a note",
      let long := String.ofList (List.replicate 10000 'a')
      note (CellPlot.figure { cells := [{ key := 0, pos := (0, 0), marked := false, text := long }] })),
    ("bounds: a lattice in a window of a billion units is a note",
      let Λ : PlaneLattice := { w1 := (1, 0), w2 := (0, 1), lo := (-1000000000, 0), hi := (1000000000, 1) }
      note Λ.figure),
    ("bounds: a lattice of dependent periods is a note",
      note (PlaneLattice.figure { w1 := (1, 2), w2 := (2, 4), lo := (-1, -1), hi := (1, 1) }))]

/-- The figures pass the layout checks of plane figures in both themes (a plot's points by
`plotProblems`). -/
def planeChecks : Array (String × Bool) :=
  (gallery.push ("small-plot.svg", small.toPlane)).map fun (n, f) =>
    let ps := plotProblems f
    (s!"layout checks: {n} has no problems ({ps})", ps.isEmpty)

/-- The data of the figures, computed. -/
def dataChecks : Array (String × Bool) :=
  #[("the data of `totient`",
      decide (totientPlot.lo = 1 ∧
        totientPlot.hi = 100 ∧
        totientPlot.names = ["φ(n)"] ∧
        totientPlot.series.map (fun s => totientPlot.indices.map s.2) =
          [[1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12,
            18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16,
            42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24,
            70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44,
            60, 46, 72, 32, 96, 42, 60, 40]] ∧
        totientPlot.curves.length = 0)),
    ("the data of `sieve`",
      decide (sievePlot.cells.map (·.key) = List.range' 1 100 ∧
        sievePlot.cells.all (fun c => c.text == toString c.key &&
          c.pos == ((((c.key - 1) % 10 : Nat) : Int), -(((c.key - 1) / 10 : Nat) : Int))) = true ∧
        (sievePlot.cells.filter (·.marked)).map (·.key) =
          [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
            89, 97] ∧
        sievePlot.headings = [] ∧
        sievePlot.solid = false ∧
        sievePlot.legend = "a prime" ∧
        sievePlot.ringed = none)),
    ("the data of `gaussian`",
      decide (gaussianLattice.w1 = (1, 0) ∧
        gaussianLattice.w2 = (0, 1) ∧
        gaussianLattice.lo = (-4, -4) ∧
        gaussianLattice.hi = (4, 4) ∧
        gaussianLattice.points = (List.range 9).flatMap (fun (a : Nat) => (List.range 9).map
          fun (b : Nat) => ((a : Int) - 4, (b : Int) - 4)) ∧
        gaussianLattice.plainInk = .faint ∧
        gaussianLattice.points.filter (fun (a, b) => gaussianLattice.marked a b) =
          [(-4, -1), (-4, 1), (-3, -2), (-3, 0), (-3, 2), (-2, -3), (-2, -1), (-2, 1), (-2, 3),
            (-1, -4), (-1, -2), (-1, -1), (-1, 1), (-1, 2), (-1, 4), (0, -3), (0, 3), (1, -4),
            (1, -2), (1, -1), (1, 1), (1, 2), (1, 4), (2, -3), (2, -1), (2, 1), (2, 3), (3, -2),
            (3, 0), (3, 2), (4, -1), (4, 1)])),
    ("the data of `skew`",
      decide (skewLattice.w1 = (3 / 2, 1 / 2) ∧
        skewLattice.w2 = (1 / 2, 3 / 2) ∧
        skewLattice.lo = (-3, -3) ∧
        skewLattice.hi = (3, 3) ∧
        skewLattice.points = [(-3, 3), (-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1,
          2),
          (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2,
            -1),
          (2, 0), (3, -3)] ∧
        skewLattice.points.all (fun (m, n) => !skewLattice.marked m n) = true ∧
        skewLattice.plainInk = .ink))]

/-- Every check of this module. -/
def checks : Array (String × Bool) :=
  dataChecks ++ layoutChecks ++ boundChecks ++ planeChecks

end PILeanTest.NumberDiagrams
