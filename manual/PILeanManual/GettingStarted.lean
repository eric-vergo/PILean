/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "Getting Started" =>
%%%
tag := "getting-started"
htmlSplit := .never
%%%

```lean -show
namespace PILeanManual.Start
```

This page adds PILean to a project and makes a picture, a plot and an animation. The code of this
page is in one file, which starts with these lines:

```leanText
import PILean
import PILean.Trust.Attr
```

```lean
open PILean PILean.Picture
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone: without it, leave out the lines `@[figure]`.

# Adding PILean to a Project
%%%
tag := "install"
%%%

If you have no project yet, this command makes one in the new folder `pictures`:

```shellText
lake new pictures
```

The settings of the project are in its `lakefile.toml`. (`lake new pictures .lean` makes a
`lakefile.lean` instead.)

Write the Lean version of PILean into the file `lean-toolchain` of the project. It must be the same
as in the `lean-toolchain` of the repository at the commit that you use. When this manual was built,
it was {toolchain}[]. A new project can have a newer version. With a different version, the build can
stop with errors in files of PILean, for example in `PILean/Euclid/Proofs.lean`.

Then add the repository at a commit. Here `<commit>` is a full commit hash. The command
`git ls-remote https://github.com/eric-vergo/PILean refs/heads/main` prints the newest commit. In a
`lakefile.lean`, add this line:

```leanText
require pilean from git "https://github.com/eric-vergo/PILean" @ "<commit>"
```

In a `lakefile.toml`, add these lines at the end:

```tomlText
[[require]]
name = "pilean"
git = "https://github.com/eric-vergo/PILean"
rev = "<commit>"
```

Run `lake update` in the folder of the project. Then make a file in this folder, for example
`First.lean`, with the first lines of this page. The first picture, the first plot and the first
animation below go into this file, one after another. To run the file, open it in the editor, or use
this command:

```shellText
lake lean First.lean
```

The first run also builds PILean. A definition alone writes no file. For each example, you add a
line that starts with `#eval`, and then you run the file again.

The pictures go into the current folder. In the editor, this is usually the folder of the project.
The editor does not show a preview of a picture yet: open the file that the program writes.

`import PILean` uses only the Lean libraries `Init` and `Std`, and LeAnTeX, a Lean package that sets
the text and the formulas of the pictures. You do not need Mathlib or a LaTeX program.

To use Mathlib in the same project, put its line first, and then the line for PILean. The tag of
Mathlib is the Lean version. For example, for Lean 4.36.0, in a `lakefile.lean`:

```leanText
require mathlib from
  git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"
require pilean from git "https://github.com/eric-vergo/PILean" @ "<commit>"
```

In a `lakefile.toml`:

```tomlText
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.36.0"

[[require]]
name = "pilean"
git = "https://github.com/eric-vergo/PILean"
rev = "<commit>"
```

After `lake update`, the command `lake exe cache get` downloads the compiled files of Mathlib. To draw
the objects of Mathlib, use the package `pilean-mathlib` in place of `pilean`
({ref "mathlib-objects-start"}[Drawing Mathlib Objects]).

Each optional package of the repository is in its own folder. To add an optional package, write
its folder after the commit (`/ "verso/manual"`, `/ "with-mathlib"`, …). Refer to
{ref "packages"}[Optional Packages].

# A First Picture
%%%
tag := "first-picture"
%%%

First define the mathematical objects, each with its own name. Then define the picture that draws
them. The objects of this example are points, and a point is a pair of rational numbers. The
circumcenter and the foot of the altitude are exact points, because they are calculated in the
rational numbers. The picture is a list of elements.

```lean
/-- The vertices of the triangle. -/
def A : QPoint := (0, 0)
def B : QPoint := (6, 0)
def C : QPoint := (4, 5)

/-- The circumcenter of the triangle. -/
def O : QPoint := Geo.circumcenter A B C

/-- The foot of the altitude from `C`. -/
def F : QPoint := Geo.foot C A B

/-- The triangle with its circumcircle and an altitude. -/
@[figure]
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    [ circle O A |>.faint,
      polygon [A, B, C],
      segment C F |>.dashed,
      rightAngle C F B,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above,
      dot F |>.label "$F$" .below,
      dot O |>.label "$O$" .right |>.faint ]

def writeTriangle : IO Unit := do
  IO.FS.writeFile "triangle.svg" (← IO.ofExcept triangle.toSvg)
```

:::figure PILeanManual.Start.triangle (alt := "A triangle A B C with the gray circle through its vertices and the center O of the circle. A dashed line goes from C straight down to the point F on the side A B, with the mark of a right angle at F.") (width := "70%")
A triangle with its circumcircle, the circumcenter `O`, and the altitude from `C` to its foot `F`.
:::

To write the file `triangle.svg`, add this line, and run the file again:

```leanText
#eval writeTriangle
```

{ref "pictures"}[Pictures]
describes the elements, and {ref "picture-drawing"}[Drawing a Picture] describes the files.

# A First Plot
%%%
tag := "first-plot"
%%%

A plot is a value of the type {name}`PILean.Plot.Figure`. It has a size, a title, a style and
panels. Each panel has two axes and a list of series. This plot has two series, and each series
is the graph of a function:

```lean (name := firstPlotEx)
open PILean.Plot in
/-- The sine and the cosine on [-3.14, 3.14]. -/
@[figure]
def trig : Figure where
  title := "Trigonometric functions"
  panels := #[{
    x := { label := "x" }, y := { label := "y" },
    series := #[.function "sin x" Float.sin (-3.14) 3.14,
      .function "cos x" Float.cos (-3.14) 3.14] }]

#eval trig.toSvg.length
#eval (trig.toSvg.splitOn "\n").take 2
```

```leanResult firstPlotEx
```

{name}`PILean.Plot.Figure.toSvg` writes the SVG document as a string. If you write the same
value again, you get the same bytes. The manual draws the figure from the declaration:

:::figure PILeanManual.Start.trig (alt := "Two curves on one plot: the sine and the cosine of x from -3.14 to 3.14, between -1 and 1. A legend names them.") (label := "first-plot")
:::

This program writes the plot in the light and in the dark theme, and as a PNG file:

```lean
open PILean.Plot in
def writeTrig : IO Unit := do
  IO.FS.writeFile "trig.svg" trig.toSvg
  IO.FS.writeFile "trig-dark.svg" { trig with style := Style.dark }.toSvg
  match trig.toPng with
  | some png => IO.FS.writeBinFile "trig.png" png
  | none => IO.eprintln "the figure could not be drawn as PNG"
```

To write the files, add this line after the code above in the same file, and run the file again:

```leanText
#eval writeTrig
```

This plot has no theorem. {name}`PILean.Plot.Series.function` takes samples of a floating-point
function adaptively, and this method is tested, not proved. The plots that have a theorem are
the plots of exact functions on the rationals and of exact data
({ref "plot-exact"}[Exact Functions], {ref "proofs"}[What a Picture Proves]).

# A First Animation
%%%
tag := "first-animation"
%%%

A scene is an animation as a value. Its stage is a list of elements, and an element that moves has a
name. Its play is a list of clips. This scene shows the theorem of Pythagoras. The objects are four
right triangles, each a list of its vertices. Each move is an exact translation.

```lean
/-- Four copies of a right triangle in the corners of a square of side 7. -/
def p : List QPoint := [(0, 0), (4, 0), (0, 3)]
def q : List QPoint := [(4, 0), (7, 0), (7, 4)]
def r : List QPoint := [(7, 4), (7, 7), (3, 7)]
def s : List QPoint := [(0, 3), (3, 7), (0, 7)]

open PILean.Scene in
/-- Four copies of a right triangle in a square leave the area `c²`.
After three moves they leave `a² + b²`. -/
@[figure]
def pythagoras : Scene Rat where
  title := "The theorem of Pythagoras by rearrangement"
  frame := { center := (7 / 2, 7 / 2), height := 15 / 2, aspect := 1 }
  width := 360
  stage :=
    [ rect at(0, 0) at(7, 7),
      polygonOf p |>.tint |>.named "p",
      polygonOf q |>.tint |>.named "q",
      polygonOf r |>.tint,
      polygonOf s |>.tint |>.named "s",
      formula "c" "c^2" |>.pos at(7 / 2, 7 / 2) |>.textSize 24,
      formula "a" "a^2" |>.pos at(3 / 2, 11 / 2) |>.textSize 24,
      formula "b" "b^2" |>.pos at(5, 2) |>.textSize 24 ]
  play :=
    [ wait 1, fadeOut "c",
      slide "p" (3, 4), slide "s" (0, -3), slide "q" (-4, 0),
      together [fadeIn "a", fadeIn "b"], wait 2 ]
  loop := some (.crossfade 1)

def writePythagoras : IO Unit := do
  let film ← IO.ofExcept pythagoras.web
  IO.FS.writeFile "pythagoras.svg" film.svg
```

:::figure PILeanManual.Start.pythagoras (alt := "A large square with four blue right triangles in its corners. The free area in the middle is a square with the label c². Three triangles move, and then the free area is two squares with the labels a² and b².") (width := "60%")
:::

To write the file `pythagoras.svg`, add this line, and run the file again:

```leanText
#eval writePythagoras
```

Open the file in a web browser to see the animation. It is one animated SVG file without scripts. It
has the light and the dark theme. {ref "scenes"}[Scenes] describes the clips and the other outputs: GIF, video and slides.

# A Whole Program
%%%
tag := "first-program"
%%%

This program is a separate file, `FirstPictures.lean`, in the folder of the project. It has the
three examples and writes their files:

```fileText "manual/FirstProgram/FirstPictures.lean"
```

In a `lakefile.lean`, add these lines after the `package` declaration, for example at the end of the
file:

```leanText
lean_exe «first-pictures» where
  root := `FirstPictures
```

In a `lakefile.toml`, add these lines at the end:

```tomlText
[[lean_exe]]
name = "first-pictures"
root = "FirstPictures"
```

Then `lake exe first-pictures` builds the program. The program writes `triangle.svg`, `trig.svg`,
`trig-dark.svg`, `trig.png` and `pythagoras.svg` into the folder that it runs from. The compiled
program is much faster than `#eval`, which interprets the code. Use a program for long animations.

# Where to Go Next
%%%
tag := "next"
%%%

* The {ref "guide"}[guide] starts with the drawing tools and then goes through the fields of
  mathematics. {ref "what-can-i-draw"}[What Can I Draw?] is the short list.
* {ref "mathlib-objects"}[Drawing Mathlib Objects] is for a project that uses Mathlib.
* {ref "trust"}[Trust and Proofs] tells what a theorem about a picture says, and where floating
  point starts.
* The {ref "api"}[API reference] lists each public declaration of the library with its
  docstring.

```lean -show
end PILeanManual.Start
```
