/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanTest.Explorers
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Explorers" =>
%%%
tag := "explorers"
%%%

```lean -show
namespace PILeanManual.ExplorersGuide
```

An {name}`PILean.Explorer` shows a figure as a function of one or two parameters over a finite
grid of values. Lean calculates each frame when the explorer is built. The page only changes
between the frames that it got. There is no calculation in the page, so what it shows is what
the build drew, frame by frame.

The code of this chapter is in a file that starts with these lines:

```leanText
import PILean
```

```lean
open PILean PILean.Diagram
```

A parameter is an {name}`PILean.ExplorerParam`: a name, its values in order, and how a value is
written. {name}`PILean.Explorer.family` makes the frames of one parameter, played with previous,
play and next, and a slider. {name}`PILean.Explorer.family₂` makes the frames of two parameters.
The first parameter is on a slider. The second parameter is played, and it is on its own slider:

```lean
/-- A regular polygon with `k` sides inscribed in a circle of radius `r`. -/
def polygonAt (k : Nat) (r : Float) : Plane.Figure :=
  { width := 240, items := #[Plane.regularPolygon ⟨0, 0⟩ r k] }

/-- Polygons of 3 to 6 sides, the radius from 1/2 to 1. -/
def polygons : Explorer :=
  Explorer.family₂
    { name := "k", values := #[3, 4, 5, 6], label := toString }
    { name := "r", values := #[0.5, 0.75, 1], label := toString }
    fun k r => ExplorerFrame.ofPlane (polygonAt k r)
```

```lean (name := explorerEx)
#eval (polygons.frames.size, polygons.values, polygons.steps,
  polygons.valid)
#eval polygons.frameName 7
```

```leanResult explorerEx
```

Each frame of the family is the function at its point of the grid, axis-major. Each point has its
frame.

# On a Page
%%%
tag := "explorer-page"
%%%

`:::figure_explorer` puts all frames of an explorer into the page as inline SVG, and shows one at
a time. The controls are plain HTML:

* a slider for each parameter. You can operate it with the arrow keys, and it names its value to
  a screen reader.
* previous, play and next, for the played parameter
* zoom.

The script of the site (`pilean-explorer.js`: no network, no `eval`, no `innerHTML`) only changes
which frame is shown. Thus the page works under a content policy that permits the scripts of the
site and no other scripts. A reader who asks for reduced motion gets no play button. With scripts
off, the poster frame is shown first, across the width, and the other frames come after it.

Each frame is a file of the figures folder with its own source record. The manifest lists it with
its SHA-256 and fingerprint (`-frame-k`). Thus `pilean-verify` checks each picture that the page
can show, and the check of the site connects each inline frame to its file.

An explorer has {name}`PILean.Explorer.maxFrames` frames or fewer. The SVG of its frames together
is {name}`PILean.Explorer.maxBytes` bytes or less. A build refuses an explorer that goes past one
of these limits.

# Two Explorers
%%%
tag := "explorer-examples"
%%%

The first explorer has two parameters, the modulus `n` and the generator `a`. The second one has the
two coordinates of a period of a lattice. The link under each explorer goes to its page, which shows
its declaration.

:::figure_explorer PILeanTest.Explorers.cayleyExplorer (label := "cayley-explorer") (alt := "The Cayley graph of the integers modulo n for one generator a. It has n dots on a circle, numbered from 0, with an arrow from each g to g + a modulo n. A slider sets n from 5 to 12, and a plays from 1 to 4. The arrows form gcd(n, a) cycles. When 2a is a multiple of n, they are lines that join pairs.")
The Cayley graph of `ℤ/n` for the generator `a`.
:::

:::figure_explorer PILeanTest.Explorers.latticeExplorer (label := "lattice-explorer") (alt := "The lattice spanned by (1, 0) and (x, y) in the window from -3 to 3 by -2 to 2. Its points are dots, and its fundamental parallelogram is outlined. A slider sets x from 0 to 3/4, and y plays from 1/2 to 1.")
The lattice `ℤ (1, 0) + ℤ (x, y)` as its second period moves.
:::


