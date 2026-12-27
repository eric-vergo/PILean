/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.LogicPictures
import PILeanTest.PictureRender

/-!
# Checks of the pictures of matrices, proofs and machines

The checks of `PILean.Logic`. Expected values are typed here and not computed. Each kind has data
with a planted defect, and the check that names the defect must find it.

## Main definitions

* `checks`: the checks, by name. `goldenChecks`: the files of the gallery in `examples/`.

## Changes to the library that the checks catch

* `RowOp.rowAfter` that adds the row without its factor, and `Elimination.gaussFrom` that clears
  only the rows below: "the elimination ends in the reduced matrix".
* `RowOp.Valid` that permits the factor 0: "a row operation that cannot be undone is found".
* `RowOp.turns` that is always false: "a multiplication beside another operation has a small arrow
  back to its row".
* `Natural.check` that lets the rule for an implication close each hypothesis: "a rule that closes
  another formula is found".
* `Derivation.marked` that closes no hypothesis: "a hypothesis is open until its rule".
* `Automaton.next` for the transitions with each letter: "the words of an automaton with silent
  transitions in a circle".
* `Automaton.loopTracks` with the side above only: "a loop is off the arrows".
* `Automaton.onStates` that is zero: "an arrow goes round the states in its way".
* `Automaton.tagClash`, `Automaton.tagOnCurve` or `Automaton.curveClash` that is zero, and
  `Automaton.tagCost` without the states: "the labels of small automata are
  off the states, the arrows and each other".
* `SortingNetwork.compare` that never exchanges: "the values of a network".
* `SortingNetwork.columns` with one column: "comparators whose lines overlap are in two columns".
* `Venn.sides` with the whole circles: "the boundary has an arc for each change of the shading".
* `SyntaxTree.follows` that permits every leaf, and `SyntaxTree.words` with the empty word: "the
  empty word is a leaf without a word".
* `Automaton.along` that takes a transition with another letter, and `Automaton.traceFrom` that does
  not look for an accepting state: "the path of a word is an accepting one when there is one".
* `SortingNetwork.elems` with a line for each comparator: "a comparator that puts the greater value
  up is an arrow".
* `blocksFit` without the widths of the columns, or without those of the rows of a block: "blocks of
  different widths, and a block that is no rectangle, are problems".
* `Derivation.under` that packs the premises by their contours only: "the bar over a long premise is
  off the hypothesis beside its conclusion".
* `Elimination.layoutFrom` with the height of the first matrix of a line only: "matrices of
  different heights on two lines do not overlap".
* `Derivation.hypText` that puts words into a formula: "a closed hypothesis in words stays in
  words".
* `Places.block` that grows by the room between the columns: "a block stays between the delimiters".
* `Table.labelPlace` with the middle for each arrow: "the labels of arrows that cross are off the
  crossing".
* `Venn.frameOf` that does not look at the names: "a long name is off the circles and in the frame".
-/

namespace PILeanTest.LogicKinds

open PILean PILean.Picture PILean.Picture.Vec PILean.Exact PILean.Logic
open PILean.Logic.Natural (hyp impI impE andI andL andR orL orR orE botE raa)
open PILean.Logic.SyntaxTree (tree roof empty)
open scoped PILean.Logic.Formula PILean.Logic.SetExpr

/-- True if the picture has no problem and each of its places is exact. -/
def fine (p : Picture Rat) : Bool := p.problems.isEmpty && p.inexact.isEmpty

/-- True if the element is a problem of its picture. -/
def refused (e : Elem Rat) : Bool := !({ elems := [e] } : Picture Rat).problems.isEmpty

/-- The words `aⁿbⁿ`. -/
def anbn : Grammar := ⟨"S", [("S", ["a", "S", "b"]), ("S", [])]⟩

/-! ### Matrices -/

/-- The text that a table writes for the entry, or `none` when it writes nothing. -/
def written (e : Entry) : Option String := if e.isEmpty then none else some e.text

/-- The checks of matrices, tables and row operations. -/
def matrixChecks : List (String × Bool) :=
  [("the negative of a sum has parentheses, also when bars, braces, a font or words hold the terms",
      ["a+b", "a \\pm b", "P(A|B)+P(A|C)", "|a|-|b|", "(a+b)c-d", "\\mathbf{a+b}", "-x",
        "\\left.f\\right|_a-\\left.f\\right|_b"].all
          (fun s => written (-(Entry.tex s)) == some s!"$-({s})$") &&
        written (-(Entry.words "profit - cost")) == some "$-(\\text{profit - cost})$"),
    ("the negative of a formula without a sign outside of its delimiters has none",
      ["B", "(a+b)c", "\\frac{a+b}{c}", "|a-b|", "P(A-B|C)", "\\sqrt{a+b}", "A^{-1}", "A^+"].all
          (fun s => written (-(Entry.tex s)) == some s!"$-{s}$") &&
        written (-(Entry.words "well-known")) == some "$-\\text{well-known}$" &&
        written (-(3 : Entry)) == some "$-3$" && written (-("" : Entry)) == none),
    ("the elimination ends in the reduced matrix",
      (Elimination.gauss [[2, 1, -1, 8], [-3, -1, 2, -11], [-2, 1, 2, -3]] 3).last ==
        [[1, 0, 0, 2], [0, 1, 0, 3], [0, 0, 1, -1]]),
    ("a matrix of rank 1 has one leading entry",
      (Elimination.gauss [[0, 2, 4], [0, 1, 2]]).last == [[0, 1, 2], [0, 0, 0]]),
    ("a matrix with a gap in its staircase is not reduced",
      !decide (IsReduced 3 [[0, 1, 0], [1, 0, 0]]) && !decide (IsReduced 2 [[1, 2], [0, 1]]) &&
        decide (IsReduced 3 [[1, 2, 0], [0, 0, 1], [0, 0, 0]])),
    ("the inverse of an operation undoes it",
      [RowOp.swap 0 1, .scale 1 (-2 / 3), .add 1 0 5].all fun op =>
        op.inverse.apply (op.apply [[1, 2], [3, 4]]) == [[1, 2], [3, 4]]),
    ("the formulas of the operations",
      [RowOp.swap 0 1, .scale 1 (1 / 2), .add 1 0 (-3), .add 0 2 1].map RowOp.tex ==
        ["R_{1} \\leftrightarrow R_{2}", "\\tfrac{1}{2}R_{2}", "R_{2} - 3R_{1}",
          "R_{1} + R_{3}"]),
    ("a row operation that cannot be undone is found",
      !decide ((RowOp.scale 0 0).Valid 2) && !decide ((RowOp.add 1 1 2).Valid 2) &&
        !decide ((RowOp.swap 0 2).Valid 2) &&
        refused (Elimination.of [[1, 2]] [[.scale 0 0]]).draw &&
        refused ((matrix [[1, 2]]).withRowOps [.add 0 1 2])),
    ("a multiplication beside another operation has a small arrow back to its row",
      let t := matrix [[1, 2, 3], [4, 5, 6], [7, 8, 9]]
      let y := fun (i : Nat) => (t.places.row i).1
      -- the numbers of the operations with a small arrow, by the function and in the picture
      let turned := fun (ops : List RowOp) =>
        (List.range ops.length).filter fun k => (ops[k]?.map (·.turns y ops k)).getD false
      let drawn := fun (ops : List RowOp) =>
        let pic : Picture Rat := { elems := [t.withRowOps ops] }
        let ids := pic.plan.marks.map (·.id)
        (List.range ops.length).filter fun k => pic.problems.isEmpty && ids.contains s!"back{k}"
      let cases : List (List RowOp × List Nat) :=
        [([.add 2 0 3, .scale 1 2], [1]), ([.swap 0 2, .scale 1 2], [1]),
          ([.add 0 2 (-7), .scale 0 5, .scale 1 (-1 / 3)], [2]),
          ([.scale 1 2, .add 2 0 3], []), ([.add 1 0 3, .scale 1 2, .scale 2 5], []),
          ([.scale 1 3, .scale 1 2], [])]
      cases.all fun (ops, ks) => turned ops == ks && drawn ops == ks),
    ("rows of different lengths, and a mark outside of the matrix, are problems",
      refused (matrix [[1, 2], [3]]).draw && refused ((matrix [[1, 2]]).highlight (1, 0)).draw &&
        refused ((matrix [[1, 2]]).arrow (0, 0) (0, 2)).draw),
    ("blocks of different heights are a problem",
      refused (blocks [[[[1], [2]], [[3]]]]).draw),
    ("blocks of different widths, and a block that is no rectangle, are problems",
      refused (blocks [[[[1, 2]], [[3]]], [[[4]], [[5, 6]]]]).draw &&
        refused (blocks [[[[1], [2, 3]], [[4, 5], [6]]]]).draw &&
        !refused (blocks [[[[1, 2]], [[3]]], [[[4, 5]], [[6]]]]).draw),
    ("a block stays between the delimiters",
      let t := matrix [[1, 2], [3, 4]] |>.highlight (0, 0) (1, 0) |>.arrow (0, 0) (1, 1) "f"
      let bare := t.delimited .none
      let sides := fun (t : Table) => (t.elems : List (Elem Rat)).filterMap fun
        | .leaf (.path "block0" (.segs (_ :: .line (.pt p) :: _ :: .line (.pt q) :: _) _) _ _) =>
          some (q.1, p.1)
        | _ => none
      let ((x0, _), (x1, _)) := t.places.box
      (match sides t with
        | [(a, b)] => x0 - Logic.points 6 < a && a < x0 && b < x1
        | _ => false) &&
        (match sides bare with
        | [(a, _)] => a == x0 - Logic.points (48 / 5)
        | _ => false)),
    ("the labels of arrows that cross are off the crossing",
      let t := matrix [["a", "b"], ["c", "d"]] |>.arrow (0, 0) (1, 1) "+"
      let at_ := fun (t : Table) => t.arrows.zipIdx.map fun (a, k) => t.labelPlace t.places k a
      at_ t == [1 / 2] && at_ (t.arrow (0, 1) (1, 0) "-") == [1 / 4, 1 / 4] &&
        at_ (t.arrow (0, 1) (1, 0) "-" (pos := some (4 / 5))) == [1 / 4, 4 / 5] &&
        at_ (t.arrow (0, 0) (1, 0) "f") == [1 / 2, 1 / 2] &&
        refused (t.arrow (0, 1) (1, 0) "-" (pos := some 2)).draw),
    ("a solution has one coordinate for each unknown",
      decide (SolvesSystem [1, 2] [[1, 1, 3]]) && !decide (SolvesSystem [] [[1, 1, 3]]) &&
        !decide (SolvesSystem [1] [[1, 1, 3]]) && !decide (SolvesSystem [2, 2] [[1, 1, 3]]) &&
        !decide (SolvesSystem [1, 2, 0] [[1, 1, 3]])),
    ("an elimination of five steps has two rows of matrices",
      let E := Elimination.gauss [[2, 1, -1, 8], [-3, -1, 2, -11], [-2, 1, 2, -3]] 3
      let ys := E.layout.map fun (_, _, v, _) => v.2
      ys.eraseDups.length ≥ 2 && fine (E.picture)),
    ("matrices of different heights on two lines do not overlap",
      let diagonal := fun (q : Rat) =>
        (List.range 9).map fun i => (List.range 9).map fun j => if i = j then q else 0
      let scaled := fun (q : Rat) => (List.range 9).map (RowOp.scale · q)
      -- the bounds of each matrix, and whether it is above or on the left of each later one
      let apart := fun (E : Elimination) =>
        let bounds := E.layout.map fun (t, _, v, _) =>
          ((t.box.1.1 + v.1, t.box.1.2 + v.2), (t.box.2.1 + v.1, t.box.2.2 + v.2))
        bounds.zipIdx.all fun (a, i) => (bounds.drop (i + 1)).all fun b =>
          decide (a.2.1 < b.1.1) || decide (b.2.2 < a.1.2)
      [{ Elimination.gauss (diagonal (1 / 2)) with perRow := 1 },
        { Elimination.gauss (diagonal (1 / 2)) with perRow := 9 },
        { Elimination.of (diagonal (1 / 2)) [scaled 2] with perRow := 1 },
        { Elimination.of (diagonal 1) [[.swap 0 1], [.swap 0 1], scaled (1 / 2)]
          with perRow := 2 }].all fun E => apart E && fine E.picture)]

/-! ### Derivations and trees -/

/-- A checker of a user: `n + 2 ∈ E` from `n ∈ E`, and `0 ∈ E`. -/
def evenRules : Checker Nat := fun rule ps n => match rule, ps with
  | "0", [] => n = 0
  | "2", [⟨m, []⟩] => n = m + 2
  | _, _ => false

instance : Judgement Nat := ⟨fun n => s!"{n} \\in E"⟩

/-- The checks of derivations, and of syntax trees. -/
def treeChecks : List (String × Bool) :=
  let open_ : Derivation Formula := andI (hyp "A" "1") (hyp "B")
  let four : Derivation Nat := .infer "2" [.infer "2" [.infer "0" [] 0] 2] 4
  let G : Grammar := ⟨"S", [("S", ["a", "S", "b"]), ("S", ["a", "b"])]⟩
  [("a hypothesis is open until its rule",
      open_.openHyps == [.var "A", .var "B"] && (impI "1" "A" open_).openHyps == [.var "B"]),
    ("a rule that closes another formula is found",
      !decide ((impI "1" "C" (hyp "A" "1")).Valid Natural.check) &&
        decide ((impI "1" "A" (hyp "A" "1")).Valid Natural.check)),
    ("a wrong conclusion is found",
      !decide ((Derivation.infer "{\\land}\\mathrm{I}" [hyp "A", hyp "B"]
        (("B" ⋏ "A" : Formula))).Valid Natural.check) &&
        !decide ((impE (hyp ("A" ➝ "B")) (hyp "C")).Valid Natural.check)),
    ("an elimination of a formula of another form is found",
      !decide ((andL (hyp "A")).Valid Natural.check)),
    ("the reduction to absurdity is not intuitionistic",
      let D := raa "1" "A" (impE (hyp ∼∼"A") (hyp ∼"A" "1"))
      decide (D.Valid Natural.check) && !decide (D.Valid Natural.checkIntuitionistic)),
    ("a checker of a user", decide (four.Valid evenRules) &&
      !decide ((Derivation.infer "2" [.infer "0" [] 0] 3).Valid evenRules)),
    ("the formula of an implication has the parentheses that it needs",
      Judgement.tex ((("A" ➝ "B") ➝ ∼("A" ⋏ "B")) : Formula) ==
        "(A \\to B) \\to \\neg (A \\land B)"),
    ("a tree that follows a grammar has its words",
      let t := tree "S" ["a", tree "S" ["a", "b"], "b"]
      decide (t.Follows G) && t.words == ["a", "a", "b", "b"]),
    ("a tree with a rule that is not there is found",
      !decide ((tree "S" ["a", "S", "b"]).Follows G) &&
        !decide ((tree "S" ["b", "a"]).Follows G) && !decide ((roof "S" "ab").Follows G)),
    ("the empty word is a leaf without a word",
      let t := tree "S" ["a", tree "S" [empty], "b"]
      decide (t.Follows anbn) && t.words == ["a", "b"] && fine t.picture &&
        !decide ((tree "S" ["a", tree "S" [], "b"]).Follows anbn) &&
        !decide ((tree "S" [empty]).Follows G) &&
        !decide ((tree "S" ["a", empty, "S", "b"]).Follows anbn) &&
        !decide ((empty).Follows anbn)),
    ("a closed hypothesis in words stays in words",
      Derivation.hypText "$n$ is even" "1" == "$[n$ is even$]^{1}$" &&
        Derivation.hypText "all $M$ are $P$" "1" == "$[$all $M$ are $P]^{1}$" &&
        Derivation.hypText "A \\to B" "1" == "$[A \\to B]^{1}$" &&
        Derivation.hypText "$n$ is even" "" == "$n$ is even"),
    ("the name of a rule can have words",
      Derivation.ruleText "${\\to}$I" ["1"] == "${\\to}$I$^{1}$" &&
        Derivation.ruleText "by $f$" ["1", "2"] == "by $f^{1,2}$" &&
        Derivation.ruleText "{\\to}I" ["1"] == "{\\to}I^{1}" &&
        fine (Derivation.infer "${\\to}$I" [.assume "$n$ is even" "1"] "B" ["1"]).picture),
    ("no two labels of a level overlap",
      let t := tree "S" [tree "A" ["a long label", "b"], tree "B" [tree "C" ["c"]], "word"]
      let labels := (t.layout "" none none).labels
      labels.all fun a => labels.all fun b => a.place == b.place || a.level != b.level ||
        !(a.x ≤ b.x) || a.x + roomOf a.text / 2 < b.x - roomOf b.text / 2),
    ("a premise can be as wide as a word",
      fine (Derivation.infer "r" [.assume "a", .assume "a\\,long\\,judgement"] "b").picture),
    ("the bar over a long premise is off the hypothesis beside its conclusion",
      let long : Derivation String := .infer "r" [.assume "a very long premise of the rule"] "B"
      -- the middle of a text and the ends of a bar, from the elements of the picture
      let text := fun (D : Derivation String) (name : String) =>
        (D.elems : List (Elem Rat)).findSome? fun
          | .leaf (.node n (.pt p) _ _ _ _ _) => if n == name then some p.1 else none
          | _ => none
      let bar := fun (D : Derivation String) (name : String) =>
        (D.elems : List (Elem Rat)).findSome? fun
          | .leaf (.path n (.segment (.pt p) (.pt q)) _ _) =>
            if n == name then some (p.1, q.1) else none
          | _ => none
      let left : Derivation String := .infer "" [.assume "A", long] "C"
      let right : Derivation String := .infer "" [long, .assume "A"] "C"
      let half := roomOf "$A$" / 2
      fine left.picture && fine right.picture &&
        (match text left "v-0", bar left "bar-1" with
        | some x, some (a, _) => decide (x + half < a)
        | _, _ => false) &&
        (match text right "v-1", bar right "bar-0" with
        | some x, some (_, b) => decide (b < x - half)
        | _, _ => false))]

/-! ### Machines -/

/-- The automaton with an arrow over a state. -/
def over : Automaton :=
  { initial := ["p"], accepting := ["r"]
    transitions := [("p", "a", "q"), ("q", "a", "r"), ("p", "b", "r"), ("q", "b", "q")] }

/-- The automaton of the binary numbers that `n` divides. -/
def remainders (n : Nat) : Automaton :=
  .ofFun (List.range n) ["0", "1"] toString
    (fun r d => (2 * r + if d = "1" then 1 else 0) % n) 0 (· == 0)

/-- Automata with two to six states and many arrows: remainders, a product of two automata, and one
that is not deterministic, with long names of the letters. -/
def small : List Automaton :=
  [remainders 2, remainders 3, remainders 4, remainders 5, remainders 6,
    .ofFun ((List.range 6).map fun i => (i / 3, i % 3)) ["0", "1"] (fun s => s!"({s.1}, {s.2})")
      (fun (x, y) d => if d = "1" then ((x + 1) % 2, y) else (x, (y + 1) % 3)) (0, 0)
      (· == (0, 0)),
    { initial := ["none", "1"], accepting := ["2"], transitions :=
        [("0", "1"), ("1", "2"), ("2", "0"), ("none", "none"), ("0", "none"), ("1", "none"),
            ("2", "none")].flatMap (fun (p, q) => [(p, "false", q), (p, "true", q)]) ++
          [("none", "true", "0")] }]

/-- True if no label of the drawing is on a state, on an arrow or on another label, and no arrow is
on a state. -/
def labelsFree (A : Automaton) (how : Automaton.Arrange) : Bool :=
  let index := A.allStates.idxOf
  let edges := A.edges.map fun (p, q, as) => (index p, index q, Automaton.lettersTex as)
  let disks := A.disks (A.positions how) A.radius
  let rs := Automaton.routes disks (A.initial.map index)
    ((edges.filter fun e => e.1 = e.2.1).map (·.2)) (edges.filter fun e => e.1 ≠ e.2.1)
  rs.length == A.initial.length + edges.length && rs.all (·.cost < 200) &&
    rs.zipIdx.all fun (a, i) => a.tag.frame.all fun b =>
      disks.all (fun (c, r) => !b.nearDot c (r + 8)) && rs.zipIdx.all fun (o, j) =>
        i == j || (o.segs.all (fun (p, q) => !b.onSegment 16 p q) &&
          o.tag.frame.all fun c => !b.meets c 40)

/-- The checks of automata, and of sorting networks. -/
def machineChecks : List (String × Bool) :=
  let N : SortingNetwork := ⟨4, [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]⟩
  [("the words of an automaton with silent transitions in a circle",
      let A : Automaton := { initial := ["p"], accepting := ["r"], transitions :=
        [("p", "", "q"), ("q", "", "p"), ("q", "a", "r"), ("r", "", "p")] }
      A.accepts ["a"] && A.accepts ["a", "a"] && !A.accepts [] && !A.accepts ["b"] &&
        !A.accepts [""]),
    ("the path of a word is an accepting one when there is one",
      let A : Automaton := { initial := ["p"], accepting := ["r"], transitions :=
        [("p", "a", "p"), ("p", "b", "p"), ("p", "a", "q"), ("q", "b", "r")] }
      let B : Automaton := { initial := ["p"], accepting := ["r"], transitions :=
        [("p", "", "q"), ("q", "b", "r")] }
      A.trace ["a", "b"] == [("p", "a", "q"), ("q", "b", "r")] &&
        A.trace ["b", "a", "b"] == [("p", "b", "p"), ("p", "a", "q"), ("q", "b", "r")] &&
        B.trace ["b"] == [("p", "", "q"), ("q", "b", "r")]),
    ("the path of a word that is not accepted goes as far as it can be read",
      over.trace ["a", "b", "c", "a"] == [("p", "a", "q"), ("q", "b", "q")] &&
        over.trace ["c"] == [] && over.trace [] == [] &&
        ({ over with initial := [] } : Automaton).trace ["a"] == []),
    ("the arrows of the path of a word are marked",
      let B : Automaton := { initial := ["p"], accepting := ["r"], transitions :=
        [("p", "", "q"), ("q", "b", "r"), ("q", "c", "q")] }
      let widths := fun w => (B.elems (word := some w) : List (Elem Rat)).filterMap fun
        | .leaf (.path n _ st _) => if n.startsWith "e" then some (n, st.width) else none
        | _ => none
      let marked := fun w => ((widths w).filter (·.2 == some (13 / 10))).map (·.1)
      marked ["b"] == ["e0-1", "e1-2"] && marked [] == [] && !((widths []).isEmpty)),
    ("the path of the empty word is marked only when the word is given",
      let B : Automaton := { initial := ["p"], accepting := ["q"], transitions := [("p", "", "q")] }
      (B.elems : List (Elem Rat)) != B.elems (word := some []) &&
        (B.elems : List (Elem Rat)) == B.elems (word := some ["b"])),
    ("the states of an automaton are all that it names", over.allStates == ["p", "q", "r"]),
    ("two transitions from one state with one letter are not deterministic",
      !decide ({ over with transitions := ("q", "a", "p") :: over.transitions } :
        Automaton).Deterministic),
    ("an arrow goes round the states in its way",
      let disks : Automaton.Disks := [((0, 0), 90), ((450, 0), 90), ((900, 0), 90), ((1350, 0), 90)]
      let ways := (Automaton.routes disks [] [] [(0, 3, "$b$")]).map (·.way)
      ways.length == 1 && ways.all (· ≠ .bend 0)),
    ("a loop is off the arrows",
      let disks : Automaton.Disks := [((0, 0), 90), ((0, 450), 90)]
      (Automaton.routes disks [] [(0, "$a$")] [(0, 1, "$b$")]).map (·.way) ==
        [.side .below, .bend 0]),
    ("the arrows between two states do not lie on each other",
      let disks : Automaton.Disks := [((0, 0), 90), ((450, 0), 90)]
      let ways := (Automaton.routes disks [] [] [(0, 1, "$a$"), (1, 0, "$b$")]).map (·.way)
      ways.length == 2 && ways.all (· ≠ .bend 0)),
    ("the labels of small automata are off the states, the arrows and each other",
      small.all (labelsFree · .auto) && small.all (labelsFree · .circle)),
    ("wide names and letters move the states apart",
      let A := remainders 2
      let B : Automaton := { A with transitions := A.transitions.map fun (p, a, q) =>
        (p, "\\text{a long name of the letter " ++ a ++ "}", q) }
      A.pace == 2 && 3 < B.pace),
    ("places of another number of states, and two states at one place, are problems",
      refused (over.draw (.places [(0, 0)])) &&
        refused (over.draw (.places [(0, 0), (1, 0), (0, 0)])) &&
        !refused (over.draw (.places [(0, 0), (2, 0), (1, 2)]))),
    ("each arrangement of an automaton is a picture without a problem",
      [Automaton.Arrange.auto, .row, .circle, .columns].all fun how => fine (over.picture how)),
    ("a network without its last comparator does not sort",
      decide N.Sorts && !decide { N with comparators := N.comparators.dropLast }.Sorts),
    ("the known networks have the known sizes and sort",
      [(SortingNetwork.bubble 5, 10, 7), (.oddEven 5, 10, 5), (.batcher 2, 5, 3),
        (.batcher 3, 19, 6)].all fun (M, size, depth) =>
          decide M.Sorts && M.comparators.length == size && M.depth == depth),
    ("a comparator that puts the greater value up is an arrow",
      let one := fun (c : Nat × Nat) => ((SortingNetwork.mk 2 [c]).elems : List (Elem Rat))
      let tips := fun c => (one c).filterMap fun
        | .leaf (.path "cmp0" (.segs [.move (.pt p), .line (.pt q)] _) st _) =>
          some (p.2 < q.2, st.tips.any (!·.head.isEmpty))
        | _ => none
      tips (0, 1) == [(false, false)] && tips (1, 0) == [(true, true)] &&
        one (0, 1) != one (1, 0) &&
        fine ((SortingNetwork.mk 2 [(1, 0)]).picture [1, 2])),
    ("comparators whose lines overlap are in two columns",
      SortingNetwork.columns [(0, 0, 2), (1, 1, 3), (2, 4, 5)] ==
        [[(0, 0, 2), (2, 4, 5)], [(1, 1, 3)]]),
    ("the values of a network", N.values [3, 1, 4, 2] ==
      [[1, 3, 2, 4], [1, 3, 2, 4], [1, 2, 3, 4]]),
    ("a comparator without a wire and an input of another length are problems",
      refused (SortingNetwork.mk 2 [(0, 2)]).draw && refused (SortingNetwork.mk 2 [(1, 1)]).draw &&
        refused (N.draw [1, 2]))]

/-! ### Orders and sets -/

/-- The checks of Hasse diagrams and of Venn diagrams. -/
def setChecks : List (String × Bool) :=
  [("the covers of the divisors of 12",
      (hasse [1, 2, 3, 4, 6, 12] fun a b => b % a = 0).covers ==
        [(0, 1, 1), (0, 2, 1), (1, 3, 1), (1, 4, 1), (2, 4, 1), (3, 5, 1), (4, 5, 1)]),
    ("a relation that is no order, and a member that is there twice, are problems",
      refused ((hasse [1, 1, 2] fun a b => b % a = 0).draw (degrees := false)) &&
        refused ((hasse [1, 2, 3] fun a b => a ≤ b + 1).draw (degrees := false)) &&
        refused ((hasse [1, 2] fun a b => a < b).draw (degrees := false)) &&
        !refused ((hasse [1, 2, 3] fun a b => b % a = 0).draw (degrees := false))),
    ("a long name is off the circles and in the frame",
      let names := fun (n : Nat) => (List.range n).map fun _ => "\\text{Principal ideal domains}"
      [1, 2, 3].all fun n =>
        let ((x0, _), (x1, _)) := Venn.frameOf (names n)
        let room := roomOf "$\\text{Principal ideal domains}$"
        Venn.frameOf ((names n).map fun _ => "A") == Venn.frame n &&
        (List.range n).all fun i =>
          let (p, a) := Venn.namePlace n i
          -- the corner is off its circle, and the name goes away from there
          (Venn.centers n).zipIdx.all fun (c, k) =>
            let d := (p.1 - c.1, p.2 - c.2)
            klt (⟨25 / 16, 0⟩ : QSqrt 3) (d.1 * d.1 + d.2 * d.2) &&
              (k != i || (match a with
                | .southEast => klt d.1 0 && klt 0 d.2 && x0 < p.1.a - room
                | .southWest => klt 0 d.1 && klt 0 d.2 && p.1.a + room < x1
                | .northWest => klt 0 d.1 && klt d.2 0 && p.1.a + room < x1
                | _ => false))),
    ("the boundary has an arc for each change of the shading",
      let sides := fun e => (Venn.sides 3 e).length
      sides .empty == 0 && sides .univ == 0 && sides (.set 0) == 4 &&
        sides (.set 0 ⊓ .set 1 ⊓ .set 2) == 3 && sides (.set 0 ⊔ .set 1 ⊔ .set 2) == 3 &&
        sides (.set 0 ∆ .set 1 ∆ .set 2) == 12),
    ("each arc of a Venn diagram has its ends on its circle",
      [1, 2, 3].all fun n => (Venn.arcs n).all fun a => [a.src, a.tgt].all fun p =>
        let c := (Venn.centers n).getD a.circle (0, 0)
        let d := (p.1 - c.1, p.2 - c.2)
        d.1 * d.1 + d.2 * d.2 == (⟨25 / 16, 0⟩ : QSqrt 3)),
    ("each place is in the region that it is for",
      let regions := fun (n : Nat) => (SetExpr.allRegions n).map fun r =>
        (List.range n).filter fun i => r.getD i false
      [1, 2, 3].all fun n => (regions n).all fun r =>
        (Venn.centers n).zipIdx.all fun (c, i) =>
          let p := Venn.place n r
          let d := (p.1 - c.1, p.2 - c.2)
          klt (d.1 * d.1 + d.2 * d.2) (⟨25 / 16, 0⟩ : QSqrt 3) == r.contains i),
    ("different expressions have different regions",
      (SetExpr.set 0 ∖ .set 1).regions 2 != (SetExpr.set 0 ∆ .set 1).regions 2),
    ("four sets, and a set without a name, are problems",
      !(vennPicture ["A", "B", "C", "D"]).problems.isEmpty &&
        !(vennPicture ["A"] (.set 1)).problems.isEmpty &&
        (vennPicture ["A", "B"] (.set 1)).problems.isEmpty)]

/-- The checks of the data of the gallery, and of facts that hold for many data. -/
def dataChecks : List (String × Bool) :=
  let words := fun (n : Nat) => (List.range n).foldl (init := [[]]) fun ws _ =>
    ws ++ ws.flatMap fun w => [w ++ ["0"], w ++ ["1"]]
  let thirds := remainders 3
  let silent : Automaton :=
    { transitions := [("s", "", "a_1"), ("s", "", "b_1"), ("a_1", "0", "a_2"),
        ("a_2", "1", "a_1"), ("a_2", "0", "c"), ("b_1", "1", "b_2"), ("b_2", "0", "b_1"),
        ("b_2", "1", "c"), ("c", "0", "c"), ("c", "1", "c")]
      initial := ["s"], accepting := ["b_2", "c"] }
  let peirce := impI "2" (("A" ➝ "B") ➝ "A") (raa "1" "A" (impE (hyp ∼"A" "1")
    (impE (hyp (("A" ➝ "B") ➝ "A") "2")
      (impI "3" "A" (botE "B" (impE (hyp ∼"A" "1") (hyp "A" "3")))))))
  [("the matrix of blocks has the numbers of its blocks",
      (blocks [[[[1, 2], [3, 4]], [[5], [6]]], [[[0, 0]], [[7]]]]).numbers? ==
        some [[1, 2, 5], [3, 4, 6], [0, 0, 7]]),
    ("the row operations of an elimination keep the solution",
      let E := Elimination.gauss [[0, 2, 4], [1, 1, 3]] 2
      E.last == [[1, 0, 1], [0, 1, 2]] && decide (IsReduced 2 E.last) && E.problems.isEmpty &&
        decide (SolvesSystem [1, 2] E.start) && decide (SolvesSystem [1, 2] E.last) &&
        [RowOp.swap 0 1, .scale 1 (-2 / 3), .add 1 0 5].all fun op =>
          decide (SolvesSystem [1, 2] (op.apply E.start)) &&
            !decide (SolvesSystem [2, 1] (op.apply E.start))),
    ("the law of Peirce has a derivation without open hypotheses",
      decide (peirce.Valid Natural.check) && peirce.openHyps.isEmpty &&
        peirce.concl == ((("A" ➝ "B") ➝ "A") ➝ "A")),
    ("a derivation with a part left out is not valid",
      !decide ((Derivation.infer "\\mathrm{cut}" [.omitted "\\mathcal{D}" "A"] "B").Valid
        fun _ _ _ => true)),
    ("an automaton accepts the binary numbers that 3 divides",
      decide thirds.Deterministic && (words 6).all fun w => thirds.accepts w ==
        ((w.foldl (fun n d => 2 * n + if d = "1" then 1 else 0) 0) % 3 == 0)),
    ("the path of an accepted word reads the word and ends in an accepting state",
      !decide silent.Deterministic && silent.accepts ["0", "0"] && silent.accepts ["1"] &&
        !silent.accepts ["0", "1", "0"] && [thirds, silent].all fun A => (words 5).all fun w =>
          let p := A.trace w
          !A.accepts w || w.isEmpty || ((p.map (·.2.1)).filter (· != "") == w &&
            (p.head?.any fun t => A.initial.contains t.1) &&
            (p.getLast?.any fun t => A.accepting.contains t.2.2) &&
            p.all A.transitions.contains && (p.zip (p.drop 1)).all fun (s, t) => s.2.2 == t.1)),
    ("a network that sorts zeros and ones sorts integers and keeps the values",
      let values : List Int := [3, -1, 4, 1]
      let inputs := values.flatMap fun a => values.flatMap fun b => values.flatMap fun c =>
        values.map fun d => [a, b, c, d]
      [SortingNetwork.batcher 2, ⟨4, [(0, 1), (3, 2), (0, 2), (1, 3), (0, 1), (2, 3)]⟩].all fun M =>
        decide M.Sorts && inputs.all fun xs =>
          M.run (fun a b => decide (a ≤ b)) xs == xs.mergeSort fun a b => decide (a ≤ b)),
    ("the divisors of 60 have twenty covers, each by a prime number",
      let ds := [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
      let L := hasse ds fun a b => b % a = 0
      decide L.Valid && decide L.IsLattice && L.covers.length == 20 && L.covers.all fun e =>
        [2, 3, 5].any fun p => ds.getD e.2.1 0 == p * ds.getD e.1 0),
    ("the regions of a distributive law and of a law of De Morgan",
      (SetExpr.set 0 ⊓ (.set 1 ⊔ .set 2)).regions 3 ==
          [[true, false, true], [true, true, false], [true, true, true]] &&
        (SetExpr.set 0 ⊓ (.set 1 ⊔ .set 2)).regions 3 ==
          ((SetExpr.set 0 ⊓ .set 1) ⊔ (.set 0 ⊓ .set 2)).regions 3 &&
        (SetExpr.compl (.set 0 ⊓ .set 1)).regions 2 ==
          [[false, false], [false, true], [true, false]] &&
        (SetExpr.compl (.set 0 ⊓ .set 1)).regions 2 ==
          (SetExpr.compl (.set 0) ⊔ .compl (.set 1)).regions 2)]

/-- The checks of the gallery. -/
def galleryChecks : List (String × Bool) :=
  LogicPictures.pictures.map (fun (n, p) => (s!"the picture {n} is exact", fine p)) ++
    LogicPictures.irrationalPictures.map fun (n, p) =>
      (s!"the picture {n} is exact", p.problems.isEmpty && p.inexact.isEmpty)

/-- The checks, by name. -/
def checks : Array (String × Bool) :=
  (matrixChecks ++ treeChecks ++ machineChecks ++ setChecks ++ dataChecks ++
    galleryChecks).toArray.map
    fun (n, b) => ("logic: " ++ n, b)

/-- The golden files of the gallery over ℚ(√3), as `PictureRender.goldenChecks` does it over ℚ. -/
def irrationalChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r := #[]
  for (name, pic) in LogicPictures.irrationalPictures do
    for (suffix, theme) in [("", Theme.light), ("-dark", Theme.dark)] do
      let d := pic.drawing { theme }
      let stem := s!"picture-{name}{suffix}"
      let files : List (String × ByteArray) :=
        [(s!"{stem}.svg", d.svg.toUTF8), (s!"{stem}.pdf", d.pdf),
          (s!"{stem}.png", (d.toPng 2).toOption.getD .empty)]
      for (file, bytes) in files do
        let path : System.FilePath := "examples" / file
        if update then
          IO.FS.writeBinFile path bytes
          IO.println s!"wrote {path}"
        else
          let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
          r := r.push (s!"picture golden {path}: same", !bytes.isEmpty && old.data == bytes.data)
  return r

/-- The golden files of the gallery. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  return (← PictureRender.goldenChecks update LogicPictures.pictures) ++
    (← irrationalChecks update)

end PILeanTest.LogicKinds
