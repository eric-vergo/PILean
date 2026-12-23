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
page is in a file that starts with these lines:

```
import PILean
import PILean.Trust.Attr
```

```lean
open PILean
```

The second import is for `@[figure]`, which records a figure ({ref "trust"}[Trust and Proofs]). You
do not need it for a picture alone.

# Adding PILean to a Project
%%%
tag := "install"
%%%

In the `lakefile.lean` of the project, add the repository at a commit. Here `<commit>` is a full
commit hash. The command `git ls-remote https://github.com/eric-vergo/PILean refs/heads/main`
prints the newest commit.

```
require pilean from git "https://github.com/eric-vergo/PILean" @ "<commit>"
```

or, in a `lakefile.toml`:

```
[[require]]
name = "pilean"
git = "https://github.com/eric-vergo/PILean"
rev = "<commit>"
```

The `lean-toolchain` of the project must name the same toolchain as the `lean-toolchain` of the
repository at that commit. When this manual was built, that toolchain was {toolchain}[]. Then
write `import PILean` in a file of the project.

`import PILean` uses only the Lean libraries `Init` and `Std`, and LeAnTeX, a Lean package that sets
the text and the formulas of the pictures. You do not need Mathlib or a LaTeX program.

Each optional package of the repository is in its own folder. To add an optional package, write
its folder after the commit (`/ "verso/manual"`, `/ "with-mathlib"`, …). Refer to
{ref "packages"}[Optional Packages].

# A First Picture
%%%
tag := "first-picture"
%%%

A picture is a list of elements. Points are pairs of rational numbers. The circumcenter and the foot
of the altitude are exact points, because they are calculated in the rational numbers.

```lean
open PILean.Picture in
@[figure]
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    let A : QPoint := (0, 0)
    let B : QPoint := (6, 0)
    let C : QPoint := (4, 5)
    let O := Geo.circumcenter A B C
    let F := Geo.foot C A B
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

To write the file from the editor, add the line `#eval writeTriangle`. {ref "pictures"}[Pictures]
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
/-- The sine and the cosine on one period. -/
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

This plot has no theorem. {name}`PILean.Plot.Series.function` takes samples of a floating-point
function adaptively, and this method is tested, not proved. The plots that have a theorem are
the plots of exact functions on the rationals and of exact data
({ref "plot-exact"}[Exact Functions], {ref "proofs"}[What a Picture Proves]).

# A First Animation
%%%
tag := "first-animation"
%%%

A scene is an animation as a value. Its stage is a list of elements, and an element that moves has a
name. Its play is a list of clips. This scene shows the theorem of Pythagoras. Each move is an exact
translation.

```lean
open PILean.Picture PILean.Scene in
/-- Four copies of a right triangle in a square leave the area `c²`.
After three moves they leave `a² + b²`. -/
@[figure]
def pythagoras : Scene Rat where
  title := "The theorem of Pythagoras by rearrangement"
  frame := { center := (7 / 2, 7 / 2), height := 15 / 2, aspect := 1 }
  width := 360
  stage :=
    [ rect at(0, 0) at(7, 7),
      polygon [at(0, 0), at(4, 0), at(0, 3)] |>.tint |>.named "p",
      polygon [at(4, 0), at(7, 0), at(7, 4)] |>.tint |>.named "q",
      polygon [at(7, 4), at(7, 7), at(3, 7)] |>.tint,
      polygon [at(0, 3), at(3, 7), at(0, 7)] |>.tint |>.named "s",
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

The file is one animated SVG file without scripts. It has the light and the dark theme. {ref "scenes"}[Scenes]
describes the clips and the other outputs: GIF, video and slides.

# A Whole Program
%%%
tag := "first-program"
%%%

This program is a separate file, `Main.lean`. It has the three examples and writes their files:

```fileText "manual/FirstProgram/Main.lean"
```

In the `lakefile.lean` of the project, add these lines next to the `require` line. The TOML form
is below.

```
lean_exe «first-pictures» where
  root := `Main
```

Then `lake exe first-pictures` builds the program. The program writes `triangle.svg`, `trig.svg`,
`trig-dark.svg`, `trig.png` and `pythagoras.svg` into the folder that it runs from. The compiled
program is much faster than `#eval`, which interprets the code. Use a program for long animations.

In a `lakefile.toml`, the executable is `[[lean_exe]]` with `name =
"first-pictures"` and `root = "Main"`.

# Where to Go Next
%%%
tag := "next"
%%%

* The {ref "guide"}[guide] starts with the drawing tools and then goes through the fields of
  mathematics. {ref "what-can-i-draw"}[What Can I Draw?] is the short list.
* {ref "trust"}[Trust and Proofs] tells what a theorem about a picture says, and where floating
  point starts.
* The {ref "api"}[API reference] lists each public declaration of the library with its
  docstring.

```lean -show
end PILeanManual.Start
```
