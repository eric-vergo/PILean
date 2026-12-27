/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlibTest.ChapterCode
import PILeanMathlibTest.Files

/-!
# The test driver

`lake test` (from this folder) builds the library and the modules of `PILeanMathlibCalls`, whose
tests run when they are built, and then checks:

* **goldens**: every file of `PILeanMathlibTest.allFiles` is byte for byte its file in `examples/`,
  drawing it twice gives the same bytes, and `examples/` has no other picture;
  `lake exe pilean-mathlib-test --update` rewrites the goldens;
* **floating point**: the 97 points of the figure's series, which are floating-point numbers,
  have the abscissae `-3 + k / 16`, lie within `1e-6` of the platform's `Float.sin`, the
  midpoints of consecutive points lie within `1 / 2000` of it, and every point has a position
  on the page;
* **pixels**: one unit of the ordinate is 142.5 pixels at the gallery size, so
  `1 / 2000` is under a tenth of a pixel;
* **the plots of real functions**: the points of the plots of the exponential, the cosine, the
  logarithm, the arctangent and the square root are as many as the grid's, within `1e-6` of the
  platform's function, their midpoints within the tolerance that `approximantPlots` gives, and each
  tolerance under a tenth of a pixel at the gallery size;
* **the PNG files**: each has two pixels to a pixel of its SVG file, and no pixel of its edge is
  translucent;
* **the pin**: `lakefile.lean` and `lake-manifest.json` name the same Mathlib revision;
* **the diagrams**: each diagram passes the layout checks of plane figures in both themes;
* **the pictures**: no picture has an error or a text outside its place, and those of categories and
  of topology have nothing inexact;
* **the modules**: every file below `PILeanMathlib/` on disk is imported by
  `PILeanMathlib/Axioms.lean`, whose axiom check covers the modules it imports, so a new file is
  reported even when that module's build comes from the cache;
* **the stored code**: the files in `examples/code/`, which the manual shows, are the code of the
  source files (`lake exe pilean-mathlib-export --check` in the folder `export/`);
* **the manual's chapter**: the objects and figures of its examples compile after the lines that the
  chapter gives (`PILeanMathlibTest.chapterChecks`);
* **`pilean-mathlib-show`**: it reads a picture, a diagram and a plot by their names, and its
  messages for a wrong name say what to write.
-/

open PILean PILean.Plot PILeanMathlib PILeanMathlib.Examples

namespace PILeanMathlibTest

/-- True if `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The checks on the floating-point points of the figure and on its page. -/
def floatChecks : Array (String × Bool) :=
  let ps := sineSeries.points
  let pairs := ps.toList.zip (ps.toList.drop 1)
  #[("points: 97 of them, from -3 to 3 in steps of 1/16",
      ps.size == 97 && (List.range 97).all fun k =>
        (ps[k]?.map (·.x)) == some (-3 + k.toFloat / 16)),
    ("points: within 1e-6 of the platform's sine",
      ps.all fun p => (p.y - Float.sin p.x).abs ≤ 1e-6),
    ("segments: the midpoints are within 1/2000 of the platform's sine",
      pairs.all fun (p, q) => ((p.y + q.y) / 2 - Float.sin ((p.x + q.x) / 2)).abs ≤ 1 / 2000),
    ("page: every point has a position on the panel",
      match sineFigure.layout[0]? with
      | some l => ps.all fun p => (l.pos p).isSome
      | none => false),
    ("pixels: one unit of the ordinate is 142.5 pixels, so 1/2000 is under a tenth of a pixel",
      (pixelsPerUnit - 142.5).abs < 1e-6 && pixelsPerUnit / 2000 < 0.1)]

/-- The plots of the kind `ApproximantPlot` with the platform's floating-point function of each, and
the tolerance of the comparison at the midpoints. -/
def approximantPlots : Array (ApproximantPlot × (Float → Float) × Rat) :=
  #[(expPlot, Float.exp, 1 / 1000), (cosPlot, Float.cos, 1 / 2000), (logPlot, Float.log, 1 / 8000),
    (arctanPlot, Float.atan, 1 / 5000), (sqrtPlot, Float.sqrt, 1 / 4000)]

/-- The checks on the floating-point points of these plots and on their pages: the points are `steps
+ 1`, within `1e-6` of the platform's function, the midpoints of consecutive points within the
tolerance of it, and the tolerance is under a tenth of a pixel in the gallery's picture (640 × 400
pixels; the tolerance times the pixels per unit of the vertical axis, printed). -/
def approximantChecks : IO (Array (String × Bool)) := do
  let mut out := #[]
  for (c, f, tolerance) in approximantPlots do
    let ps := c.series.points
    let pairs := ps.toList.zip (ps.toList.drop 1)
    let d := PILean.Exact.toFloat tolerance
    let ppu := pixelsPerUnitOf c.figure
    IO.println s!"{c.name}: the tolerance {tolerance} is {d * ppu} pixels at the gallery size \
      ({ppu} pixels per unit)"
    out := out ++ #[
      (s!"{c.name}: {c.steps + 1} points", ps.size == c.steps + 1),
      (s!"{c.name}: the points are within 1e-6 of the platform's function",
        ps.all fun p => (p.y - f p.x).abs ≤ 1e-6),
      (s!"{c.name}: the midpoints are within {tolerance} of the platform's function",
        pairs.all fun (p, q) => ((p.y + q.y) / 2 - f ((p.x + q.x) / 2)).abs ≤ d),
      (s!"{c.name}: the tolerance is under a tenth of a pixel",
        ppu > 0 && d * ppu < 0.1 && c.figure.width == 640 && c.figure.height == 400)]
  return out

/-- The golden checks: each file is its file in `examples/` and is drawn the same twice, and
`examples/` has no picture that is not drawn; with `update`, the files are rewritten. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut out := #[]
  let first ← allFiles
  let again ← allFiles
  for h : i in [0:first.size] do
    let (name, bytes) := first[i]
    match bytes with
    | .error m => out := out.push (s!"golden {name}: {m}", false)
    | .ok b =>
      let path : System.FilePath := "examples" / name
      if update then IO.FS.writeBinFile path b
      let same ← (do pure ((← IO.FS.readBinFile path) == b)) <|> pure false
      out := out.push (s!"golden examples/{name}", same)
      out := out.push (s!"deterministic {name}", match again[i]? with
        | some (_, .ok b') => b' == b
        | _ => false)
  let names := first.map (·.1)
  let other := (← System.FilePath.readDir "examples").filterMap fun e =>
    if (e.fileName.endsWith ".svg" || e.fileName.endsWith ".png") && !names.contains e.fileName
    then some e.fileName else none
  out := out.push (s!"examples/ has no other picture {other}", other.isEmpty)
  out := out.push ("no two pictures have one name", names.toList.eraseDups.length == names.size)
  return out

/-- The number in the attribute `name` of the root element of an SVG document. -/
def svgNumber (svg name : String) : Option Float := do
  let root ← ((svg.splitOn "<svg").drop 1).head?
  let tag ← (root.splitOn ">").head?
  let after ← ((tag.splitOn s!" {name}=\"").drop 1).head?
  Raster.parseNumber? (← (after.splitOn "\"").head?)

/-- True if no pixel of the first and the last row and column of the image is translucent. -/
def opaqueEdge (im : Image) : Bool :=
  im.width > 0 && im.height > 0 &&
    (List.range im.width).all (fun x =>
      (im.getpixel x 0).a == 255 && (im.getpixel x (im.height - 1)).a == 255) &&
    (List.range im.height).all fun y =>
      (im.getpixel 0 y).a == 255 && (im.getpixel (im.width - 1) y).a == 255

/-- The PNG files of the gallery have two pixels to a pixel of their SVG files, and an opaque edge.
`pilean-mathlib-show` writes the same files (`filesOf`). -/
def pngChecks : IO (Array (String × Bool)) := do
  let all ← allFiles
  let table : Std.HashMap String ByteArray := all.foldl (init := {}) fun m (n, b) =>
    match b with
    | .ok b => m.insert n b
    | .error _ => m
  let one (name : String) (png : ByteArray) : Bool := (do
    let svg ← table[(name.dropEnd 4).toString ++ ".svg"]?
    let svg ← String.fromUTF8? svg
    let im ← (Image.readPng png).toOption
    let size := Canvas.imageSize (← svgNumber svg "width") (← svgNumber svg "height") 2
    return size == (im.width, im.height) && opaqueEdge im).getD false
  let pngs := all.filterMap fun (n, b) =>
    if n.endsWith ".png" then b.toOption.map fun b => (n, Task.spawn fun _ => one n b) else none
  return (pngs.map fun (n, ok) => (s!"png {n}: twice the size of the SVG, with an opaque edge",
    ok.get)).push ("png: the gallery has PNG files", !pngs.isEmpty)

/-- The Mathlib revision of `lakefile.lean` is the one of `lake-manifest.json`. -/
def pinChecks : IO (Array (String × Bool)) := do
  let rev := "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
  let lakefile ← (IO.FS.readFile "lakefile.lean") <|> pure ""
  let manifest ← (IO.FS.readFile "lake-manifest.json") <|> pure ""
  return #[("pin: lakefile.lean and lake-manifest.json name the same Mathlib revision",
    has lakefile rev && has manifest s!"\"rev\": \"{rev}\"")]

/-- Every file below `PILeanMathlib/` but `PILeanMathlib/Axioms.lean` is named by an `import`
line of `PILeanMathlib/Axioms.lean`. -/
def moduleChecks : IO (Array (String × Bool)) := do
  let mods ← (PILean.Trust.modulesBelow "PILeanMathlib" `PILeanMathlib) <|> pure #[]
  let axioms ← (IO.FS.readFile ("PILeanMathlib" / "Axioms.lean")) <|> pure ""
  let imports := (axioms.splitOn "\n").filterMap fun l =>
    if l.startsWith "import " then some (l.drop 7).trimAscii.toString else none
  let missing := mods.filter fun m =>
    m != `PILeanMathlib.Axioms && !imports.contains m.toString
  unless missing.isEmpty do
    IO.eprintln s!"modules below PILeanMathlib/ that the axiom check does not import: {missing}"
  return #[("modules: every file below PILeanMathlib/ is imported by the axiom check",
    !mods.isEmpty && missing.isEmpty)]

/-- The program in the folder `export/` finds that the files in `examples/code/` are current. It is
a package of its own, so its `lake` runs in that folder. -/
def storedChecks : IO (Array (String × Bool)) := do
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let run ← IO.Process.output
    { cmd := lake, cwd := "export", args := #["exe", "pilean-mathlib-export", "--check"] }
  unless run.exitCode == 0 do IO.eprintln s!"{run.stdout}{run.stderr}"
  return #[("stored code: the files in examples/code/ are the code of the source files",
    run.exitCode == 0)]

/-- The diagrams pass the layout checks of plane figures in both themes (the points of a plot as
`PILean.Diagram.plotProblems` checks them), and the pictures have no error and no text outside its
place. -/
def layoutChecks : IO (Array (String × Bool)) := do
  let mut out := #[]
  for (n, d) in drawables ++ (← mathlibPictures) do
    match d with
    | .diagram d =>
      let light := PILean.Diagram.plotProblems d.toPlane
      let dark := PILean.Diagram.plotProblems d.dark.toPlane
      out := out ++ #[(s!"layout checks: {n} has no problems {light}", light.isEmpty),
        (s!"layout checks: {n}-dark has no problems {dark}", dark.isEmpty)]
    | .plot _ => pure ()
    | .picture draw =>
      let problems := (draw {}).errors ++ (draw {}).inkProblems
      out := out.push (s!"layout checks: the picture {n} has no problems {problems}",
        problems.isEmpty)
  return out

/-- `pilean-mathlib-show` reads a picture, a diagram and a plot by their names, and says what is
wrong with a name that it does not find. -/
def showChecks : IO (Array (String × Bool)) := do
  let examples (module name : String) : IO (Except String (Array (String × Drawable))) :=
    (·.mapError toString) <$> (readPictures #[s!"PILeanMathlib.Examples.{module}".toName]
      #[name.toName]).toBaseIO
  let picture ← examples "LieTheoryFigures" "PILeanMathlib.Examples.e8Figure"
  let diagram ← examples "FiniteFigures" "PILeanMathlib.Examples.permutohedronFigure"
  let plot ← examples "SineFigure" "PILeanMathlib.Examples.sineFigure"
  let short ← examples "SineFigure" "sineFigure"
  let module ← examples "NoFigures" "sineFigure"
  let says (what : String) (r : Except String (Array (String × Drawable))) : Bool :=
    match r with
    | .ok _ => false
    | .error e => (e.splitOn what).length > 1
  return #[("show: a picture is read", picture matches .ok #[(_, .picture _)]),
    ("show: a diagram is read", diagram matches .ok #[(_, .diagram _)]),
    ("show: a plot is read, with its files", match plot with
      | .ok #[(n, .plot f)] => (Drawable.plot f |>.files n).all fun (_, b) => (b matches .ok _)
      | _ => false),
    ("show: a name without its namespace gives the full name",
      says "such as PILeanMathlib.Examples.sineFigure" short),
    ("show: a module that is not compiled gives the command that compiles it",
      says "run `lake build PILeanMathlib.Examples.NoFigures`" module)]

/-- The pictures of categories and of topology have nothing inexact. -/
def exactChecks : Array (String × Bool) :=
  (categoryPictures ++ topologyPictures).map fun (n, p) =>
    (s!"exact: the picture {n}", p.inexact.isEmpty)

/-- All checks; with `update` the goldens are rewritten first. -/
def checks (update : Bool) : IO (Array (String × Bool)) :=
  return floatChecks ++ (← approximantChecks) ++ (← goldenChecks update) ++ (← pngChecks) ++
    (← pinChecks) ++ (← moduleChecks) ++ (← storedChecks) ++ (← chapterChecks) ++
    (← layoutChecks) ++ (← showChecks) ++ exactChecks

/-- Prints the results and gives the exit code. -/
def report (all : Array (String × Bool)) : IO UInt32 := do
  let mut failed := 0
  for (name, ok) in all do
    if ok then IO.println s!"ok {name}" else
      IO.println s!"FAIL {name}"
      failed := failed + 1
  IO.println s!"{all.size - failed} of {all.size} checks pass"
  return if failed == 0 then 0 else 1

end PILeanMathlibTest

open PILeanMathlibTest in
/-- Runs the checks. `--update` rewrites the goldens. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--update"] => report (← checks (args == ["--update"]))
  | _ =>
    IO.eprintln "usage: pilean-mathlib-test [--update]"
    return 1
