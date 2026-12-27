/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanManual

#doc (Manual) "Attach a Theorem to a Figure" =>
%%%
tag := "trust"
%%%

```lean -show
namespace PILeanManual.AttachGuide
open PILean PILean.Trust
```

You can attach a Lean theorem of your own to a figure. PILean then records with the figure that the
theorem exists and that Lean checked it. PILean does not say that the theorem says enough about the
picture. A statement can be true and say very little. A reader must read the statement and judge it.

PILean's own pictures are tested, not proved.

# The Commands
%%%
tag := "proofs-link"
%%%

The module `PILean.Trust.Attr` has the attribute `@[figure]` and these commands:

* `figure_links fig thm` attaches the theorem `thm` to the figure `fig`. The statement must have an
  equation `fig = …` without a hypothesis in front of it, and it must write out each definition of
  your project that the figure uses. If not, the command is an error and tells you what is absent.
* `figure_links_weak fig thm` attaches another theorem whose statement names the figure.
* `figure_pins% fig` writes the values of these definitions into a statement, and the tactic
  `figure_pins` gives their proofs.

```leanText
import PILean
import PILean.Trust.Attr

open PILean.Plot in
@[figure]
def squares : Figure :=
  { panels := #[{ series :=
      #[.ofIntPoints "k²" [(0, 0), (1, 1), (2, 4), (3, 9)]] }] }

open PILean.Plot in
theorem squares_eq :
    squares =
      { panels := #[{ series :=
          #[.ofIntPoints "k²" [(0, 0), (1, 1), (2, 4), (3, 9)]] }] } ∧
    figure_pins% squares :=
  ⟨rfl, by figure_pins⟩

figure_links squares squares_eq
```

This theorem repeats the definition of the plot. It tells the data, and nothing about the lines that
a reader sees.

A theorem is accepted only when its proof uses no `sorry` and no axiom other than `propext`,
`Classical.choice` and `Quot.sound`. A `PILean.Picture` in which one mark can cover another mark, or
with a mark that is hard to see, is accepted by `figure_links_weak` only.

# What Is Recorded
%%%
tag := "proofs-labels"
%%%

PILean gives each figure one of these words. The word is in the source record of its files, in the
manifest and on the figure's page of a site:

:::table +header
*
  * Word
  * What PILean checked
*
  * `linked`
  * The statement has an equation of the figure without a hypothesis.
*
  * `linked-floating`
  * The same, and the renderer places some parts of the picture in floating point.
*
  * `partial`
  * The statement names the figure and has no hypothesis in front of it. It can be trivially true.
*
  * `conditional`
  * There is a hypothesis in front of the statement. The hypothesis can be false.
*
  * `illustration`
  * No theorem is attached to the figure, or PILean did not accept it.
:::

The word tells the form of the statement only. It does not tell that the picture is correct, that a
mark is visible, or how the numbers become pixels.

# The Audit
%%%
tag := "proofs-establish"
%%%

The build of a project writes the word, so the author of the project controls it. A reader can use
the program `pilean-audit`, from a copy of PILean that the reader got independently. The audit reads
the compiled files of the project, sends the theorems and their proofs to the kernel of Lean again,
and compares the result with the manifest:

```shellText
lake build pilean-audit
.lake/build/bin/pilean-audit --project PROJECT --manifest PROJECT/figures/manifest.json
```

The audit does not judge the statement. `docs/TRUST.md` tells how to run it safely, and has the
exact rules of the commands.

```lean -show
end PILeanManual.AttachGuide
```
