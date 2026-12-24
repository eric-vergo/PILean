/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.Bounds

/-!
# Changes to a figure that must break its specification

A figure's specification writes out what the figure draws, so that a change to the figure breaks
the build. `SpecMutation` describes one such change: edits to the source file of the figure, made
in its definitions (after an anchor and before the specification), and the specification they
must break. `check` compiles a copy of the file with the edits, with the `lean` of the build
(`LEAN`, which `lake test` sets), and holds when the copy fails to compile with every error inside
the specification or its `figure_links` line, and the unchanged copy compiles. The changes of
the core's figures are `mutations`; the LeAnTeX package checks its own with the same `check`.

## Main definitions

* `SpecMutation`, `SpecMutation.apply`, `errorLines`, `specLines`, `check`, `checkAll`,
  `diagramMutations`, `algebraMutations`, `numberMutations`, `explorerMutations`,
  `complexMutations`, `visibleMutations`, `pictureMutations`,
  `topologyMutations`, `algebraKindMutations`, `mutations`,
  `ioChecks`.
-/

namespace PILeanTest.SpecMutations

/-- A change to the definitions of a figure that its specification must catch. -/
structure SpecMutation where
  /-- The source file, relative to the package's root. -/
  file : System.FilePath
  /-- What the change does, as the check names it. -/
  what : String
  /-- The text after which the edits are made: it occurs once in the file, before the
  specification. -/
  anchor : String
  /-- Each edit replaces the first occurrence of its first text after the anchor with its
  second; every occurrence replaced must end before the specification. -/
  edits : List (String × String)
  /-- The name of the specification, as written after `theorem`. -/
  spec : String
  /-- Other specifications of the same file that the change breaks too (a name shared by two
  figures): errors are allowed inside their lines as well. -/
  others : List String := []

/-- The byte position of the first occurrence of `pat` in `s` at or after `start`. -/
def findFrom (s pat : String) (start : Nat) : Option Nat := Id.run do
  let b := s.toUTF8
  let p := pat.toUTF8
  if p.size == 0 then return none
  let mut i := start
  while i + p.size ≤ b.size do
    if (List.range p.size).all fun k => b[i + k]! == p[k]! then return some i
    i := i + 1
  return none

/-- The number of occurrences of `pat` in `s`. -/
def occurrences (s pat : String) : Nat := (s.splitOn pat).length - 1

/-- The text of `s` between the byte positions `a` and `b`. -/
def slice (s : String) (a b : Nat) : String :=
  (String.fromUTF8? (s.toUTF8.extract a b)).getD ""

/-- The file's text with the edits made, or why they cannot be: the anchor or the specification
does not occur exactly once, an edit's text is not found after the anchor, or an edit would
reach into the specification. -/
def SpecMutation.apply (m : SpecMutation) (text : String) : Except String String := do
  if occurrences text m.anchor != 1 then throw s!"the anchor {m.anchor.quote} is not unique"
  let specHead := s!"theorem {m.spec} "
  if occurrences text specHead != 1 then throw s!"no single theorem {m.spec}"
  let mut t := text
  for (old, new) in m.edits do
    let some a := findFrom t m.anchor 0 | throw "the anchor is gone"
    let some sp := findFrom t specHead 0 | throw "the specification is gone"
    let some i := findFrom t old a | throw s!"{old.quote} does not occur after the anchor"
    if i + old.utf8ByteSize > sp then throw s!"{old.quote} is not before the specification"
    t := slice t 0 i ++ new ++ slice t (i + old.utf8ByteSize) t.utf8ByteSize
  return t

/-- The lines (from 1) of the errors in the output of `lean` for the file `path`. -/
def errorLines (out : String) (path : String) : Array Nat :=
  (out.splitOn "\n").toArray.filterMap fun l =>
    if l.startsWith (path ++ ":") then
      match ((l.drop (path.length + 1)).toString.splitOn ":") with
      | line :: _ :: rest => if (":".intercalate rest).trimAsciiStart.startsWith "error" then
          line.toNat? else none
      | _ => none
    else none

/-- The lines (from 1) of the specification in `text`: from its docstring (Lean reports an error
of the whole declaration there) or, without one, its `theorem` line, to the `figure_links` line
that names it, with or without a clause `trusting`. A specification that no `figure_links` line
names ends at the last line before the first empty line after its `theorem` line. -/
def specLines (text spec : String) : Option (Nat × Nat) := do
  let ls := (text.splitOn "\n").toArray
  let thm ← ls.findIdx? (·.startsWith s!"theorem {spec} ")
  let linked := ls.findIdx? fun l =>
    l.startsWith "figure_links " && ((l.splitOn " trusting ")[0]!).endsWith s!" {spec}"
  let last ← match linked with
    | some i => some i
    | none =>
      let blank := (List.range ls.size).find? fun i => thm < i && (ls[i]!).trimAscii.isEmpty
      blank.map fun i => i - 1
  let above := if thm = 0 then "" else (ls[thm - 1]!).trimAsciiEnd.toString
  let first := if above.endsWith "-/" then
      ((List.range thm).reverse.find? fun i => (ls[i]!).startsWith "/--").getD thm
    else thm
  return (first + 1, last + 1)

/-- Runs the `lean` of the build on a file; its exit code and its output. -/
def compile (lean : String) (path : System.FilePath) : IO (UInt32 × String) := do
  let r ← IO.Process.output
    { cmd := lean, args := (← Bounds.leantexDynlibArgs) ++ #[path.toString] }
  return (r.exitCode, r.stdout ++ r.stderr)

/-- Checks that the change breaks the specification and nothing else: the copy with the edits fails
to compile, with at least one error and every error inside the specification's lines; and the
copy without them compiles. The copies are written to `scratch`. -/
def check (lean : String) (scratch : System.FilePath) (m : SpecMutation) (k : Nat) :
    IO (Except String Unit) := do
  let text ← IO.FS.readFile m.file
  let mutated ← match m.apply text with
    | .ok t => pure t
    | .error e => return .error e
  let some (lo, hi) := specLines mutated m.spec | return .error s!"no lines for {m.spec}"
  let others := m.others.filterMap (specLines mutated)
  let stem := (m.file.fileStem.getD "Spec")
  let plain := scratch / s!"{stem}Plain{k}.lean"
  let changed := scratch / s!"{stem}Changed{k}.lean"
  IO.FS.writeFile plain text
  IO.FS.writeFile changed mutated
  let (c0, out0) ← compile lean plain
  if c0 != 0 || !(errorLines out0 plain.toString).isEmpty then
    return .error s!"the unchanged copy does not compile: {(out0.take 400).toString}"
  let (c1, out1) ← compile lean changed
  let errs := errorLines out1 changed.toString
  if c1 == 0 || errs.isEmpty then return .error "the changed copy compiles"
  if errs.any (fun l => (l < lo || l > hi) && !others.any fun (a, b) => a ≤ l && l ≤ b) then
    return .error s!"an error outside {m.spec} (lines {lo} to {hi}) and {m.others}: errors at {errs}"
  if !errs.any (fun l => lo ≤ l && l ≤ hi) then
    return .error s!"no error inside {m.spec} (lines {lo} to {hi}): errors at {errs}"
  return .ok ()

/-- The checks of the changes, named `the change breaks SPEC: WHAT`, run side by side; each fails
with its reason printed. Without `LEAN` in the environment (set by `lake test` and `lake env`) the
check fails instead of running a `lean` of unknown origin. -/
def checkAll (ms : Array SpecMutation) : IO (Array (String × Bool)) := do
  let some lean ← IO.getEnv "LEAN"
    | return #[("the changes to the figures are checked (LEAN is not set)", false)]
  let scratch ← IO.FS.createTempDir
  let tasks ← ms.zipIdx.mapM fun (m, k) => IO.asTask (check lean scratch m k)
  let mut out := #[]
  for (m, t) in ms.zip tasks do
    let name := s!"the change breaks {m.spec}: {m.what}"
    match t.get with
    | .ok (.ok ()) => out := out.push (name, true)
    | .ok (.error why) => IO.eprintln s!"{name}: {why}"; out := out.push (name, false)
    | .error e => IO.eprintln s!"{name}: {e}"; out := out.push (name, false)
  IO.FS.removeDirAll scratch
  return out

/-- The changes to the gallery's combinatorial diagrams (`PILeanTest/Diagrams.lean`) that their
specifications must catch: an edge, a cover, a cell, an entry, an incidence, a step or a drawing
changed; a label, a set's name or a title that no longer says what is drawn; a mark added (also
under a decoration's part); a colour role changed. -/
def diagramMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "Diagrams.lean"
  #[{ file := f, what := "the Petersen graph loses the condition on its last pair",
      anchor := "def petersenGraph : FinGraph where",
      edits := [("a != c && a != d && b != c && b != d", "a != c && a != d && b != c")],
      spec := "petersen_spec" },
    { file := f, what := "the subsets are ordered by size instead of inclusion",
      anchor := "def booleanLattice : FinPoset where",
      edits := [("le i j := i.val &&& j.val == i.val", "le i j := decide (i.val ≤ j.val)")],
      spec := "cube_spec" },
    { file := f, what := "the Young diagram has the shape (5, 3, 2, 1)",
      anchor := "def shape5331 : YoungShape", edits := [("[5, 3, 3, 1]", "[5, 3, 2, 1]")],
      spec := "young_spec" },
    { file := f, what := "an entry of the tableau is 3 instead of 4",
      anchor := "def ssyt : Tableau", edits := [("[[1, 1, 2, 4],", "[[1, 1, 2, 3],")],
      spec := "tableau_spec" },
    { file := f, what := "the wiring figure draws the matrix",
      anchor := "def permWiring : Diagram :=",
      edits := [("perm.figure FinPerm.wiring", "perm.figure FinPerm.matrix")],
      spec := "permWiring_spec" },
    { file := f, what := "vertex 11 hangs from vertex 6", anchor := "def treeParents :",
      edits := [("some 7, some 7]", "some 7, some 6]")], spec := "tree_spec" },
    { file := f, what := "the third set is the multiples of 7",
      anchor := "def multiples : SetSystem",
      edits := [("[2, 3, 5].map", "[2, 3, 7].map")], spec := "venn_spec" },
    { file := f, what := "a line of the Fano plane is changed",
      anchor := "def fanoPlane : SetSystem",
      edits := [("[2, 4, 5]]", "[2, 4, 6]]")], spec := "fano_spec" },
    { file := f, what := "the Dyck word ends with two downs", anchor := "def dyckWord : List Bool",
      edits := [("true, false]", "false, false]")], spec := "dyck_spec" },
    { file := f, what := "the board has the shape (4, 2, 1)", anchor := "def board : Polyomino",
      edits := [("[4, 3, 1]", "[4, 2, 1]")], spec := "ferrers_spec" },
    { file := f, what := "the vertices are no longer named by their 2-subsets",
      anchor := "def petersenGraph : FinGraph where",
      edits := [("s!\"{a}{b}\"", "s!\"{a}{(b + 1) % 5}\"")], spec := "petersen_spec" },
    { file := f, what := "an eighth line label L8 is written into the Fano plane",
      anchor := "def fano : Diagram :=",
      edits := [("title := \"Points and lines of the Fano plane\" }",
        "title := \"Points and lines of the Fano plane\", marks := fanoPlane.incidenceFigure.marks \
          ++ [{ part := .vertex 14, shape := .text \"L8\" (0, 3) .center }, \
          { part := .vertex 14, shape := .dot (0, 3) }] }")], spec := "fano_spec" },
    { file := f, what := "the points of the Fano plane are named 7, …, 1 (an isomorphic relabelling)",
      anchor := "def fanoPlane : SetSystem where",
      edits := [("#[\"1\", \"2\", \"3\", \"4\", \"5\", \"6\", \"7\"]",
        "#[\"7\", \"6\", \"5\", \"4\", \"3\", \"2\", \"1\"]")], spec := "fano_spec" },
    { file := f, what := "the title of the cycle diagram states the cycles (1 3)(2)(4 5)",
      anchor := "def permCycles : Diagram :=",
      edits := [("(1 4)(2)(3 5)", "(1 3)(2)(4 5)")], spec := "permCycles_spec" },
    { file := f, what := "the labels {1} and {2} of the Boolean lattice are swapped",
      anchor := "def booleanLattice : FinPoset where",
      edits := [("\"\\\\{1\\\\}\", \"\\\\{2\\\\}\"", "\"\\\\{2\\\\}\", \"\\\\{1\\\\}\"")],
      spec := "cube_spec" },
    { file := f, what := "the braces of the subset {1,2} are those of LaTeX, which are not drawn",
      anchor := "def booleanLattice : FinPoset where",
      edits := [("\"\\\\{1,2\\\\}\"", "\"{1,2}\"")], spec := "cube_spec" },
    { file := f, what := "a parent link of the tree changed", anchor := "def treeParents :",
      edits := [("some 3, some 3, some 3, some 7, some 7]", "some 3, some 3, some 3, some 7, some 8]")],
      spec := "tree_spec" },
    { file := f, what := "the set 5ℤ is named 7ℤ", anchor := "def multiples : SetSystem",
      edits := [("\"5ℤ\"]", "\"7ℤ\"]")], spec := "venn_spec" },
    { file := f, what := "the title of the Dyck path names another word", anchor := "def dyck : Diagram",
      edits := [("The Dyck path UUDUUDDDUD", "The Dyck path UDUDUDUDUD")], spec := "dyck_spec" },
    { file := f, what := "a thirteenth box is drawn as a guide beside the Young diagram",
      anchor := "def young : Diagram :=",
      edits := [("width := 220 }", "width := 220, marks := shape5331.figure.marks ++ \
          [{ part := .guide, shape := .rect (5, -1) (6, 0) }] }")], spec := "young_spec" },
    { file := f, what := "the sets' names are replaced by false claims at other places",
      anchor := "def venn : Diagram :=",
      edits := [("title := \"Multiples of 2, 3 and 5 up to 12\" }",
        "title := \"Multiples of 2, 3 and 5 up to 12\", marks := multiples.vennFigure.marks.map \
          fun m => match m.part with | .note s => { m with shape := .text s!\"primes {s}\" (5, 5) \
          .center, ink := .ink } | _ => m }")], spec := "venn_spec" },
    { file := f, what := "the two-line notation's bar is drawn in accent 0",
      anchor := "def permTwoLine : Diagram :=",
      edits := [("in two-line notation\" }", "in two-line notation\", marks := \
          (perm.figure FinPerm.twoLine).marks.map fun m => if m.part == .guide then \
          { m with ink := .accent 0 } else m }")], spec := "permTwoLine_spec" },
    { file := f, what := "a strand of the wiring diagram is drawn in accent 2",
      anchor := "def permWiring : Diagram :=",
      edits := [("six inversions\" }", "six inversions\", marks := \
          (perm.figure FinPerm.wiring).marks.map fun m => if m.part == .strand 0 then \
          { m with ink := .accent 2 } else m }")], spec := "permWiring_spec" },
    { file := f, what := "a dot is added under a guide's part in the permutation matrix",
      anchor := "def permMatrix : Diagram :=",
      edits := [("width := 200 }", "width := 200, marks := (perm.figure FinPerm.matrix).marks ++ \
          [{ part := .guide, shape := .rect (0, 0) (1, 1), ink := .faint }] }")],
      spec := "permMatrix_spec" },
    { file := f, what := "an entry 7 is written in a cell of the tableau",
      anchor := "def tableau : Diagram :=",
      edits := [("width := 200 }", "width := 200, marks := ssyt.figure.marks ++ \
          [{ part := .entry 0 0, shape := .text \"7\" (cellCentre .french 0 0) .center }] }")],
      spec := "tableau_spec" },
    { file := f, what := "the steps of the Dyck path are drawn in the ink",
      anchor := "def dyck : Diagram :=",
      edits := [("title := \"The Dyck path UUDUUDDDUD\" }", "title := \"The Dyck path UUDUUDDDUD\", \
          marks := (LatticePath.ofDyck dyckWord).figure.marks.map fun m => \
          if m.part.isStep then { m with ink := .ink } else m }")], spec := "dyck_spec" },
    { file := f, what := "the cells of the board are tinted with accent 0",
      anchor := "def ferrers : Diagram :=",
      edits := [("width := 200 }", "width := 200, marks := board.draw.marks.map fun m => \
          { m with ink := .tint 0 } }")], spec := "ferrers_spec" },
    { file := f, what := "the binary tree's vertices are named from 0",
      anchor := "def bst : BinTree where",
      edits := [("names := #[\"1\", \"2\", \"3\", \"4\", \"5\", \"6\", \"7\", \"8\", \"9\"]",
        "names := #[\"0\", \"1\", \"2\", \"3\", \"4\", \"5\", \"6\", \"7\", \"8\"]")],
      spec := "binaryTree_spec" },
    { file := f, what := "the title of the Ferrers board names another partition",
      anchor := "def ferrers : Diagram :=",
      edits := [("(4, 3, 1)\"", "(4, 3, 2)\"")], spec := "ferrers_spec" }]

/-- The changes to the data of the gallery's diagrams of algebra
(`PILeanTest/AlgebraDiagrams.lean`) that their specifications must catch: a map, an arrow, a
generator, a name, a label, a title, a colour role or a loop changed. -/
def algebraMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "AlgebraDiagrams.lean"
  #[{ file := f, what := "the right map of the square reduces modulo 3",
      anchor := "def reductionMaps : FinMaps where",
      edits := [("reduction 6 2,", "reduction 6 3,")], spec := "square_spec" },
    { file := f, what := "the doubling sends 1 to 0, so it is not injective",
      anchor := "def exactMaps : FinMaps where",
      edits := [("#[0, 2]", "#[0, 0]")], spec := "exact_spec" },
    { file := f, what := "an edge of the cube joins ℤ/15 to ℤ/2",
      anchor := "def reductionCube : CommDiagram where",
      edits := [("{ src := 1, tgt := 4 }", "{ src := 1, tgt := 6 }")], spec := "cube_spec" },
    { file := f, what := "the names of (1 2) and (2 3) are exchanged", anchor := "def s3 : FinMagma",
      edits := [("\"(1 2)\", \"(2 3)\"", "\"(2 3)\", \"(1 2)\"")], spec := "cayleyTable_spec",
      others := ["cayleyGraph_spec"] },
    { file := f, what := "the Cayley graph is drawn for (1 3 2) instead of (1 2 3)",
      anchor := "def cayleyGraph : Diagram :=",
      edits := [("⟨4, by decide +kernel⟩] s3Positions", "⟨5, by decide +kernel⟩] s3Positions")],
      spec := "cayleyGraph_spec" },
    { file := f, what := "the loop is at the first vertex", anchor := "def quiverData : FinQuiver",
      edits := [("(2, 2, \"ℓ\")", "(0, 0, \"ℓ\")")], spec := "quiver_spec" },
    { file := f, what := "the object ℤ/6 of the square is labelled ℤ/5",
      anchor := "def reductionSquare : CommDiagram where",
      edits := [("\"ℤ/12\", \"ℤ/6\"", "\"ℤ/12\", \"ℤ/5\"")], spec := "square_spec" },
    { file := f, what := "the labels π₆ and π₄ of the square are swapped",
      anchor := "def reductionSquare : CommDiagram where",
      edits := [("label := \"π₆\"", "label := \"π₄\""), ("label := \"π₄\", style := .epi, swap",
        "label := \"π₆\", style := .epi, swap")], spec := "square_spec" },
    { file := f, what := "the doubling is labelled ·3", anchor := "def exactSequence : CommDiagram",
      edits := [("\"·2\"", "\"·3\"")], spec := "exact_spec" },
    { file := f, what := "a vertex of the cube is named ℤ/31", anchor := "def reductionCube :",
      edits := [("cubeMods.map fun m => s!\"ℤ/{m}\"", "cubeMods.map fun m => s!\"ℤ/{m + 1}\"")],
      spec := "cube_spec" },
    { file := f, what := "the 2-cell is labelled β", anchor := "def functors : CommDiagram",
      edits := [("label := \"α\"", "label := \"β\"")], spec := "twoCell_spec" },
    { file := f, what := "the title of the Cayley table names S₄", anchor := "def cayleyTable :",
      edits := [("Cayley table of S₃", "Cayley table of S₄")], spec := "cayleyTable_spec" },
    { file := f, what := "the generators of the Cayley graph come in the other order",
      anchor := "def cayleyGraph : Diagram :=",
      edits := [("[⟨1, by decide +kernel⟩, ⟨4, by decide +kernel⟩] s3Positions",
        "[⟨4, by decide +kernel⟩, ⟨1, by decide +kernel⟩] s3Positions")],
      spec := "cayleyGraph_spec" },
    { file := f, what := "an arrow of the square is drawn in accent 1",
      anchor := "def square : Diagram :=",
      edits := [("a commutative square\" }", "a commutative square\", marks := \
          reductionSquare.figure.marks.map fun m => if m.part.isArrow then \
          { m with ink := .accent 1 } else m }")], spec := "square_spec" },
    { file := f, what := "the quiver's dimension vector is (2, 3, 2)",
      anchor := "def quiverData : FinQuiver", edits := [("dims := #[2, 3, 1]", "dims := #[2, 3, 2]")],
      spec := "quiver_spec" }]

/-- The changes to the data of the gallery's plots, grids and lattices
(`PILeanTest/NumberDiagrams.lean`) that their specifications must catch: a value, a name, the
range, a marking, a text, a window, a period or a colour changed. -/
def numberMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "NumberDiagrams.lean"
  #[{ file := f, what := "the totient counts the a ≤ n", anchor := "def phi (n : Nat) : Nat :=",
      edits := [("(List.range n)", "(List.range (n + 1))")], spec := "totient_spec" },
    { file := f, what := "the plot ends at 99", anchor := "def totientPlot : SeqPlot :=",
      edits := [("hi := 100", "hi := 99")], spec := "totient_spec" },
    { file := f, what := "the sequence is named ϕ(n)", anchor := "def totientPlot : SeqPlot :=",
      edits := [("\"φ(n)\"", "\"ϕ(n)\"")], spec := "totient_spec" },
    { file := f, what := "the plot gains a curve", anchor := "def totientPlot : SeqPlot :=",
      edits := [("fun n => phi n)] }", "fun n => phi n)], curves := [(\"n\", fun n => n)] }")],
      spec := "totient_spec" },
    { file := f, what := "1 counts as a prime", anchor := "def isPrime (n : Nat) : Bool :=",
      edits := [("2 ≤ n &&", "1 ≤ n &&")], spec := "sieve_spec",
      others := ["gaussian_spec"] },
    { file := f, what := "each cell shows the number before its own", anchor := "def sievePlot :",
      edits := [("text := toString (i + 1)", "text := toString i")], spec := "sieve_spec" },
    { file := f, what := "the rows run from the bottom", anchor := "def sievePlot :",
      edits := [("-((i / 10 : Nat) : Int)", "((i / 10 : Nat) : Int)")], spec := "sieve_spec" },
    { file := f, what := "the primes 1 mod 4 count as Gaussian primes on the axes",
      anchor := "def gaussianPrime (a b : Int) : Bool :=",
      edits := [("k % 4 == 3", "k % 4 == 1")], spec := "gaussian_spec" },
    { file := f, what := "the window loses its lowest row", anchor := "def gaussianLattice :",
      edits := [("lo := (-4, -4)", "lo := (-4, -3)")], spec := "gaussian_spec" },
    { file := f, what := "the plain points are drawn in the ink", anchor := "def gaussianLattice :",
      edits := [("plainInk := .faint", "plainInk := .ink")], spec := "gaussian_spec" },
    { file := f, what := "the second period is (1/2, 5/4)", anchor := "def skewLattice :",
      edits := [("w2 := (1 / 2, 3 / 2)", "w2 := (1 / 2, 5 / 4)")], spec := "skew_spec" },
    { file := f, what := "the skew lattice marks its origin", anchor := "def skewLattice :",
      edits := [("hi := (3, 3) }", "hi := (3, 3), marked := fun m n => m == 0 && n == 0 }")],
      spec := "skew_spec" }]

/-- The changes to the explorers with linked theorems (`PILeanTest/Explorers.lean`) that their
theorems must catch: a value of a grid, a parameter's name, the generator, the elements' names,
the title, the window, the reference pairs. -/
def explorerMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "Explorers.lean"
  #[{ file := f, what := "the moduli reach 13", anchor := "def moduli : ExplorerParam Nat :=",
      edits := [("11, 12]", "11, 12, 13]")], spec := "cayleyExplorer_spec" },
    { file := f, what := "the generator is a + 1", anchor := "def generator (n a : Nat)",
      edits := [("⟨a % n,", "⟨(a + 1) % n,")], spec := "cayleyExplorer_spec" },
    { file := f, what := "the title speaks of generators",
      anchor := "def cayleyDiagram (n a : Nat)",
      edits := [("for the generator {a}", "for the generators {a}")],
      spec := "cayleyExplorer_spec" },
    { file := f, what := "an involution's pairs drawn twice",
      anchor := "def cayleyPairs (n a : Nat)",
      edits := [("== 0 && !(g < t)", "== 1 && !(g < t)")], spec := "cayleyExplorer_spec" },
    { file := f, what := "each frame draws the next generator's graph",
      anchor := "def cayleyFrame (n a : Nat)",
      edits := [("(cayleyDiagram n a).toPlane", "(cayleyDiagram n (a + 1)).toPlane")],
      spec := "cayleyExplorer_spec" },
    { file := f, what := "the slider writes n + 100", anchor := "def moduli : ExplorerParam Nat :=",
      edits := [("label := toString }", "label := fun n => toString (n + 100) }")],
      spec := "cayleyExplorer_spec" },
    { file := f, what := "each frame draws another lattice", anchor := "def latticeFrame (x y : Rat)",
      edits := [("(latticeDiagram x y).toPlane", "(latticeDiagram x (y + 1)).toPlane")],
      spec := "latticeExplorer_spec" },
    { file := f, what := "the window loses a row", anchor := "def lattice (x y : Rat)",
      edits := [("lo := (-3, -2)", "lo := (-3, -1)")], spec := "latticeExplorer_spec" },
    { file := f, what := "the second period's x reaches 1", anchor := "def periodX :",
      edits := [("1 / 2, 3 / 4]", "1 / 2, 3 / 4, 1]")], spec := "latticeExplorer_spec" },
    { file := f, what := "the second period's y starts at 0 (dependent periods)",
      anchor := "def periodY :", edits := [("#[1 / 2,", "#[0, 1 / 2,")],
      spec := "latticeExplorer_spec" },
    { file := f, what := "the slider's parameter is named m", anchor := "def moduli :",
      edits := [("name := \"n\"", "name := \"m\"")], spec := "cayleyExplorer_spec" },
    { file := f, what := "the played parameter is named b", anchor := "def generators :",
      edits := [("name := \"a\"", "name := \"b\"")], spec := "cayleyExplorer_spec" },
    { file := f, what := "the elements are named from 1", anchor := "def zmod (n : Nat)",
      edits := [("mul := fun a b => a + b }",
        "mul := fun a b => a + b, names := ((List.range n).map fun k => toString (k + 1)).toArray }")],
      spec := "cayleyExplorer_spec" },
    { file := f, what := "the second period's coordinates are named y and x",
      anchor := "def periodX :", edits := [("name := \"x\"", "name := \"y\"")],
      spec := "latticeExplorer_spec" }]

/-- The changes to the zeros and poles of the rational function (`PILeanTest/ComplexDiagrams.lean`)
that its theorem must catch: a multiplicity, a zero, a coefficient, the window. -/
def complexMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "ComplexDiagrams.lean"
  #[{ file := f, what := "the zero 1/2 is simple", anchor := "def rationalData : RationalPlot",
      edits := [("((1 / 2, 0), 2)]", "((1 / 2, 0), 1)]")], spec := "rationalFigure_spec" },
    { file := f, what := "the zero i is 2i", anchor := "def rationalData : RationalPlot",
      edits := [("((0, 1), 1),", "((0, 2), 1),")], spec := "rationalFigure_spec" },
    { file := f, what := "the pole −3/2 is −1/2", anchor := "def rationalData : RationalPlot",
      edits := [("((-3 / 2, 0), 1)]", "((-1 / 2, 0), 1)]")], spec := "rationalFigure_spec" },
    { file := f, what := "a coefficient of the numerator changed",
      anchor := "def rationalData : RationalPlot",
      edits := [("num := [1 / 4, -1,", "num := [1 / 4, -2,")], spec := "rationalFigure_spec" },
    { file := f, what := "the pole 1 − i left out", anchor := "def rationalData : RationalPlot",
      edits := [("((1, 1), 1), ((1, -1), 1),", "((1, 1), 1),")], spec := "rationalFigure_spec" },
    { file := f, what := "the window is narrower", anchor := "def rationalData : RationalPlot",
      edits := [("lo := (-2, -3 / 2)", "lo := (-1, -3 / 2)")], spec := "rationalFigure_spec" }]

/-- The changes to the fields a reader sees that the theorems pin only because they write out
the whole figure (`PILean.Trust.figurePinProblem?`): what an animation's frames draw, a series'
name (the legend's text), an axis's name, a width, an accessible description, a style's value, a
title. -/
def visibleMutations : Array SpecMutation :=
  let proved : System.FilePath := "PILeanTest" / "ProvedExamples.lean"
  let disks : System.FilePath := "PILeanTest" / "Examples.lean"
  let plane : System.FilePath := "PILeanTest" / "PlaneExact.lean"
  let explorers : System.FilePath := "PILeanTest" / "Explorers.lean"
  let diagrams : System.FilePath := "PILeanTest" / "Diagrams.lean"
  let numbers : System.FilePath := "PILeanTest" / "NumberDiagrams.lean"
  #[{ file := proved, what := "the clock's dot is orange", anchor := "def clockFrame (t : Float)",
      edits := [("⟨41, 98, 255, 255⟩", "⟨255, 98, 41, 255⟩")], spec := "provedClock_spec" },
    { file := proved, what := "the clock's dot is larger", anchor := "def clockFrame (t : Float)",
      edits := [("Canvas.circle c 12", "Canvas.circle c 16")], spec := "provedClock_spec" },
    { file := proved, what := "the clock's dot turns the other way",
      anchor := "def clockFrame (t : Float)",
      edits := [("100 + 70 * a.sin", "100 - 70 * a.sin")], spec := "provedClock_spec" },
    { file := proved, what := "the cubic's legend reads x^3 + x",
      anchor := "def cubicSeries : Series", edits := [("\"$x^3 - x$\"", "\"$x^3 + x$\"")],
      spec := "provedFunction_spec" },
    { file := proved, what := "the parabola is drawn solid",
      anchor := "def parabolaSeries : Series",
      edits := [(" (dash := #[5, 4])", "")], spec := "provedFunction_spec" },
    { file := proved, what := "the graph's nodes are numbered from 2",
      anchor := "def provedGraph : PILean.Graph",
      edits := [("properDivisor toString", "properDivisor (fun n => toString (n + 1))")],
      spec := "provedGraph_spec" },
    { file := disks, what := "the disks are drawn 560 pixels wide",
      anchor := "def disks : Plane.Figure where", edits := [("width := 520", "width := 560")],
      spec := "disks_spec" },
    { file := disks, what := "the disks' figure describes three disks",
      anchor := "def disks : Plane.Figure where",
      edits := [("info := { title := \"Two closed disks and the critical chord\" }",
        "info := { title := \"Two closed disks and the critical chord\", \
          description := \"three disks\" }")], spec := "disks_spec" },
    { file := disks, what := "the right disk's description names −1",
      anchor := "def rightDisk : Item :=", edits := [("about 1\"", "about −1\"")],
      spec := "disks_spec" },
    { file := plane, what := "the house style's markers are larger",
      anchor := "def houseStyle : Style",
      edits := [("markerRadius := 4.5", "markerRadius := 6")], spec := "reference_spec" },
    { file := plane, what := "the reference figure has no narrow rendition",
      anchor := "def reference : Plane.Figure where",
      edits := [("narrowWidth := some 360", "narrowWidth := none")], spec := "reference_spec" },
    { file := explorers, what := "the Cayley graphs are drawn 360 pixels wide",
      anchor := "def cayleyDiagram (n a : Nat)", edits := [("width := 300 }", "width := 360 }")],
      spec := "cayleyExplorer_spec" },
    { file := diagrams, what := "the Petersen graph is drawn 360 pixels wide",
      anchor := "def petersen : Diagram :=", edits := [("width := 340 }", "width := 360 }")],
      spec := "petersen_spec" },
    { file := diagrams, what := "the Petersen graph's inner star has radius 2/3",
      anchor := "def petersenLayout : Layout", edits := [("at_ (1 / 2) k", "at_ (2 / 3) k")],
      spec := "petersen_spec" },
    { file := numbers, what := "the totient's title says n ≤ 99", anchor := "def totient : Diagram",
      edits := [("1 ≤ n ≤ 100\"", "1 ≤ n ≤ 99\"")], spec := "totient_spec" }]

/-- Changes to the sample pictures of the picture core (`PILeanTest.PictureSamples`) that their
specifications must catch. -/
def pictureMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "PictureSamples.lean"
  #[{ file := f, what := "the vertex C of the triangle moves",
      anchor := "def triangle : Picture Rat where",
      edits := [("let C : QPoint := (4, 5)", "let C : QPoint := (3, 5)")], spec := "triangle_spec" },
    { file := f, what := "the triangle loses its right-angle mark",
      anchor := "def triangle : Picture Rat where",
      edits := [("rightAngle C F B,", "")], spec := "triangle_spec" },
    { file := f, what := "the object A of the square is three units from P",
      anchor := "def pullback : Picture Rat where",
      edits := [("|>.rightOf \"P\" 2", "|>.rightOf \"P\" 3")], spec := "pullback_spec" },
    { file := f, what := "an arrow of the square refers to a name that no object has",
      anchor := "def pullback : Picture Rat where",
      edits := [("arrow \"B\" \"C\"", "arrow \"B\" \"D\"")], spec := "pullback_spec" },
    { file := f, what := "the states of the automaton are 40 points apart",
      anchor := "def automaton : Picture Rat where",
      edits := [(".right 48", ".right 40")], spec := "automaton_spec" },
    { file := f, what := "the control point of the parabola moves",
      anchor := "def parabola : Picture Rat where",
      edits := [("quadTo at(1, 0) P", "quadTo at(1, 1) P")], spec := "parabola_spec" },
    { file := f, what := "the second petal is turned a half turn",
      anchor := "def rosette : Picture Rat where",
      edits := [("petal |>.rotate (deg 90)", "petal |>.rotate (deg 180)")],
      spec := "rosette_spec" },
    { file := f, what := "the second petal is turned by a turn that the rationals do not hold",
      anchor := "def rosette : Picture Rat where",
      edits := [("petal |>.rotate (deg 90)", "petal |>.rotate (deg 45)")],
      spec := "rosette_spec" },
    { file := f, what := "the second disk of the lens has the radius 4",
      anchor := "def lens : Picture Rat where",
      edits := [("let b := Path.disk B 5", "let b := Path.disk B 4")], spec := "lens_spec" },
    { file := f, what := "the point X of the lens is the second intersection",
      anchor := "def lens : Picture Rat where",
      edits := [("coord \"X\" (.meet \"a\" \"b\")", "coord \"X\" (.meet \"a\" \"b\" 1)")],
      spec := "lens_spec" }]

/-- Changes to the pictures of topology (`PILeanTest.TopologyPictures`) that their specifications
must catch. -/
def topologyMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "TopologyPictures.lean"
  #[{ file := f, what := "a letter of the braid has the opposite exponent",
      anchor := "def braidAndClosure : Picture Rat where",
      edits := [("(σ 1 * (σ 2)⁻¹) ^ 2", "(σ 1 * σ 2) ^ 2")], spec := "braidAndClosure_spec" },
    { file := f, what := "the third polygon is a torus",
      anchor := "def polygons : Picture Rat where",
      edits := [("EdgeWord.projectivePlane.draw", "EdgeWord.torus.draw")],
      spec := "polygons_spec" },
    { file := f, what := "a facet of the subdivided complex is missing",
      anchor := "def subdivision : Picture Rat where",
      edits := [("[[0, 1, 2], [1, 2, 3]]", "[[0, 1, 2]]")], spec := "subdivision_spec" }]

/-- Changes to the pictures of algebra (`PILeanTest.AlgebraPictures`) that their specifications must
catch. -/
def algebraKindMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "AlgebraPictures.lean"
  #[{ file := f, what := "the diagram of the type C₅ has the name of B₅",
      anchor := "def finiteTypes : Picture Rat where",
      edits := [("\"$C_5$\"", "\"$B_5$\"")], spec := "finiteTypes_spec" },
    { file := f, what := "the group of the pentagon has the number 6",
      anchor := "def pentagonGroup : Coxeter :=", edits := [(".I 5", ".I 6")],
      spec := "coxeterDiagrams_spec" },
    { file := f, what := "the diagram of the group H₃ is that of H₄",
      anchor := "def coxeterDiagrams : Picture Rat where",
      edits := [("icosahedronGroup.draw", "cellGroup.draw")], spec := "coxeterDiagrams_spec" },
    { file := f, what := "the cyclic group has the order 6",
      anchor := "def subgroupLattices : Picture Rat where",
      edits := [("cyclicGroup 12", "cyclicGroup 6")], spec := "subgroupLattices_spec" },
    { file := f, what := "the third page is drawn in place of the fifth one",
      anchor := "def pathFibration : Picture Rat where",
      edits := [("E.draw 5 |>", "E.draw 3 |>")], spec := "pathFibration_spec" }]

/-- Changes to the pictures of matrices, proofs and machines (`PILeanTest.LogicPictures`) that their
specifications must catch. -/
def logicMutations : Array SpecMutation :=
  let f : System.FilePath := "PILeanTest" / "LogicPictures.lean"
  #[{ file := f, what := "an entry of the first system is 3 in place of 2",
      anchor := "def elimination : Picture Rat where",
      edits := [("[[0, 2, 4], [1, 1, 3]]", "[[0, 3, 4], [1, 1, 3]]")], spec := "elimination_spec" },
    { file := f, what := "the last transition of the first automaton goes to the first state",
      anchor := "def machines : Picture Rat where",
      edits := [("(\"r_2\", \"1\", \"r_2\")", "(\"r_2\", \"1\", \"r_0\")")],
      spec := "machines_spec" },
    { file := f, what := "the network has no last comparator",
      anchor := "def sorting : Picture Rat where",
      edits := [("(1, 3), (1, 2)]", "(1, 3)]")], spec := "sorting_spec" }]

/-- The changes to the core's figures with specifications (`PILeanTest.Examples` and
`PILeanTest.PlaneExact`), with those of the diagrams' galleries, the proved explorers and the
fields a reader sees (`visibleMutations`). -/
def mutations : Array SpecMutation :=
  let disks : System.FilePath := "PILeanTest" / "Examples.lean"
  let plane : System.FilePath := "PILeanTest" / "PlaneExact.lean"
  #[{ file := disks, what := "the point E is not drawn", anchor := "def items : Array Item :=",
      edits := [("lowerCrossing, pointNegE, pointE,", "lowerCrossing, pointNegE,")],
      spec := "disks_spec" },
    { file := disks, what := "the label E is at -E", anchor := "def items : Array Item :=",
      edits := [("Plane.Exact.label \"E\" chordEnd", "Plane.Exact.label \"E\" (-chordEnd)")],
      spec := "disks_spec" },
    { file := disks, what := "the disks' colours are swapped", anchor := "def leftDisk : Item :=",
      edits := [("leftCentre critical |>.accent 0", "leftCentre critical |>.accent 1"),
        ("rightCentre critical |>.accent 1", "rightCentre critical |>.accent 0")],
      spec := "disks_spec" },
    { file := disks, what := "the angle mark's radius is 50 pixels",
      anchor := "def items : Array Item :=", edits := [("(some 46)", "(some 50)")],
      spec := "disks_spec" },
    { file := disks, what := "the upper crossing is a dot",
      anchor := "def upperCrossing : Item :=", edits := [("|>.marker .ring", "|>.marker .dot")],
      spec := "disks_spec" },
    { file := plane, what := "the point E is at 2E", anchor := "def items : Array Item :=",
      edits := [("pointZero, pointE,", "pointZero, Plane.Exact.point (E + E),")],
      spec := "reference_spec" },
    { file := plane, what := "the left circle's radius is 2", anchor := "def leftCircle : Item :=",
      edits := [("Plane.Exact.disk left R", "Plane.Exact.disk left (⟨⟨4, 0⟩⟩ : SqrtOf QSqrt5)")],
      spec := "reference_spec" },
    { file := plane, what := "the corners do not record the lens",
      anchor := "def cornerPoint (c : Zeta5) : Item :=",
      edits := [("\n    |>.incident .on \"the lens\"", "")], spec := "reference_spec" },
    { file := plane, what := "the first piece and its label are drawn in the other order",
      anchor := "def items : Array Item :=",
      edits := [("pieceS1, pieceLabel (-E) (-F) \"s1\" \"S₁\",",
        "pieceLabel (-E) (-F) \"s1\" \"S₁\", pieceS1,")], spec := "reference_spec" },
    { file := plane, what := "the second piece's label reads S₄",
      anchor := "def items : Array Item :=", edits := [("\"s2\" \"S₂\"", "\"s2\" \"S₄\"")],
      spec := "reference_spec" },
    { file := plane, what := "the steps are in accent 1", anchor := "def stepItems (j : Nat)",
      edits := [("then .accent 0 else", "then .accent 1 else")], spec := "zetaSteps_spec" },
    { file := plane, what := "the label of ζ² reads ζ2", anchor := "def stepLabel (j : Nat)",
      edits := [("\"ζ²\"", "\"ζ2\"")], spec := "zetaSteps_spec" },
    { file := plane, what := "the points do not record the window",
      anchor := "def stepPoint (j : Nat) : Item :=",
      edits := [("Plane.Exact.pointNearDisk (Zeta5.pow j) windowCentre windowRadius \"the window\"",
        "Plane.Exact.point (Zeta5.pow j)")], spec := "zetaSteps_spec" }] ++ diagramMutations ++
    algebraMutations ++ numberMutations ++ explorerMutations ++ complexMutations ++
    visibleMutations ++ pictureMutations ++ topologyMutations ++
    algebraKindMutations ++ logicMutations

/-- The checks of `mutations`. -/
def ioChecks : IO (Array (String × Bool)) := checkAll mutations

end PILeanTest.SpecMutations
