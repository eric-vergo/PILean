/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# The example's diagrams

Three more figures, of the kinds of `PILean.Diagram`, and one whose name a page must escape:

* `divisorHasse`: the Hasse diagram of the divisors of 12 under divisibility, linked to
  `divisorHasse_spec`;
* `reductionSquare`: a commutative square of reductions `ℤ/12 → ℤ/6 → ℤ/2`,
  `ℤ/12 → ℤ/4 → ℤ/2`, linked to `reductionSquare_spec`;
* `sketch`: the Young diagram of `(3, 2, 1)`, an illustration marked as one
  (`@[figure illustration]`): a picture with no theorem;
* `«hasse <b>"&'»`: the Hasse diagram of the divisors of 6, whose name holds markup, linked to
  `«hasse <b>"&'_spec»`.

The theorems write the figures out. They are there to show and to test `figure_links`.
-/

namespace Example

open PILean PILean.Diagram

/-! ### A Hasse diagram -/

/-- The divisors of 12, in increasing order. -/
def divisorsOf12 : Array Nat := #[1, 2, 3, 4, 6, 12]

/-- The divisors of 12 ordered by divisibility: `i ≤ j` when the `i`-th divides the `j`-th. -/
def divisibility : FinPoset where
  n := 6
  le i j := divisorsOf12[j]! % divisorsOf12[i]! == 0
  names := divisorsOf12.map toString

/-- The divisors of 12 ordered by divisibility. -/
@[figure]
def divisorHasse : Diagram :=
  { divisibility.figure with title := "The divisors of 12 under divisibility", width := 240 }

/-- The figure `divisorHasse` written out, with the definitions it is built from
(`PILean.Trust.figurePinProblem?`). -/
theorem divisorHasse_spec :
    divisorHasse = ({ divisibility.figure with
      title := "The divisors of 12 under divisibility", width := 240 } : Diagram) ∧
    divisibility = ({
      n := 6
      le i j := divisorsOf12[j]! % divisorsOf12[i]! == 0
      names := divisorsOf12.map toString } : FinPoset) ∧
    divisorsOf12 = (#[1, 2, 3, 4, 6, 12] : Array Nat) :=
  ⟨rfl, rfl, rfl⟩

figure_links divisorHasse divisorHasse_spec

/-! ### A commutative square -/

/-- Reduction modulo `m` on `{0, …, n - 1}`, as a table. -/
def reduction (n m : Nat) : Array Nat := ((List.range n).map (· % m)).toArray

/-- The square of reductions `ℤ/12 → ℤ/6 → ℤ/2` and `ℤ/12 → ℤ/4 → ℤ/2`. -/
def reductions : CommDiagram where
  objects := #["ℤ/12", "ℤ/6", "ℤ/4", "ℤ/2"]
  pos := #[(0, 0), (1, 0), (0, -1), (1, -1)]
  arrows := [{ src := 0, tgt := 1, label := "π₆", style := .epi },
    { src := 0, tgt := 2, label := "π₄", style := .epi, swap := true },
    { src := 1, tgt := 3, label := "π₂", style := .epi },
    { src := 2, tgt := 3, label := "π₂", style := .epi, swap := true }]
  paths := [(0, [0, 2], [1, 3])]

/-- The maps of the square: the reductions. -/
def reductionMaps : FinMaps where
  card := #[12, 6, 4, 2]
  fn := #[reduction 12 6, reduction 12 4, reduction 6 2, reduction 4 2]

-- The reductions make the square commute and are onto, as their tips `↠` say.
#guard reductionMaps.Commutes reductions && reductionMaps.StylesHold reductions

/-- The square of reductions of `ℤ/12`. -/
@[figure]
def reductionSquare : Diagram :=
  { reductions.figure with title := "Reductions of ℤ/12: a commutative square" }

/-- The figure `reductionSquare` written out, with the definitions it is built from
(`PILean.Trust.figurePinProblem?`). -/
theorem reductionSquare_spec :
    reductionSquare = ({ reductions.figure with
      title := "Reductions of ℤ/12: a commutative square" } : Diagram) ∧
    reductions = ({
      objects := #["ℤ/12", "ℤ/6", "ℤ/4", "ℤ/2"]
      pos := #[(0, 0), (1, 0), (0, -1), (1, -1)]
      arrows := [{ src := 0, tgt := 1, label := "π₆", style := .epi },
        { src := 0, tgt := 2, label := "π₄", style := .epi, swap := true },
        { src := 1, tgt := 3, label := "π₂", style := .epi },
        { src := 2, tgt := 3, label := "π₂", style := .epi, swap := true }]
      paths := [(0, [0, 2], [1, 3])] } : CommDiagram) :=
  ⟨rfl, rfl⟩

figure_links reductionSquare reductionSquare_spec

/-! ### An illustration -/

/-- The partition `(3, 2, 1)` of 6. -/
def partition321 : YoungShape := { rows := [3, 2, 1] }

/-- The Young diagram of the partition `(3, 2, 1)` of 6: shown for what it shows, with no
theorem about it. -/
@[figure illustration]
def sketch : Diagram :=
  { partition321.figure with width := 160, title := "The partition (3, 2, 1)" }

/-! ### A name that holds markup -/

/-- The divisors of 6 ordered by divisibility. -/
def divisibility6 : FinPoset where
  n := 4
  le i j := #[1, 2, 3, 6][j]! % #[1, 2, 3, 6][i]! == 0
  names := #["1", "2", "3", "6"]

/-- The divisors of 6, under a name that holds markup a page must escape. -/
@[figure]
def «hasse <b>"&'» : Diagram := { divisibility6.figure with title := "<b>divisors</b> & \"6\"" }

/-- The figure written out, with the definitions it is built from
(`PILean.Trust.figurePinProblem?`). -/
theorem «hasse <b>"&'_spec» :
    «hasse <b>"&'» = { divisibility6.figure with title := "<b>divisors</b> & \"6\"" } ∧
    divisibility6 = {
      n := 4
      le i j := #[1, 2, 3, 6][j]! % #[1, 2, 3, 6][i]! == 0
      names := #["1", "2", "3", "6"] } :=
  ⟨rfl, rfl⟩

figure_links «hasse <b>"&'» «hasse <b>"&'_spec»

end Example
