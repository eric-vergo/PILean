/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr
import PILean.Trust.AuditSources
import PILean.Trust.Opacity
import PILean.Text.TeXFull
import PILeanTest.ProvedExamples
import PILeanTest.Color
import PILeanTest.Units
import PILeanTest.Examples
import PILeanTest.Raster
import PILeanTest.Blur
import PILeanTest.Png
import PILeanTest.Image
import PILeanTest.Anim
import PILeanTest.Video
import PILeanTest.VideoSamples
import PILeanTest.H264Data
import PILeanTest.VideoH264
import PILeanTest.Plots
import PILeanTest.Lettering
import PILeanTest.Graphs
import PILeanTest.GraphOrder
import PILeanTest.GraphQuality
import PILeanTest.GraphDot
import PILeanTest.Exact
import PILeanTest.Enclosures
import PILeanTest.RealCyc
import PILeanTest.FigureChecks
import PILeanTest.GraphRoutes
import PILeanTest.GraphBundles
import PILeanTest.Plane
import PILeanTest.PlaneExact
import PILeanTest.Trust
import PILeanTest.TrustBuild
import PILeanTest.Inert
import PILeanTest.SpecMutations
import PILeanTest.DivisionMutations
import PILeanTest.Bounds
import PILeanTest.Tools
import PILeanTest.Diagrams
import PILeanTest.AlgebraDiagrams
import PILeanTest.NumberDiagrams
import PILeanTest.Standing
import PILeanTest.Picture
import PILeanTest.PictureKernel
import PILeanTest.PictureRender
import PILeanTest.Scenes
import PILeanTest.SceneChecks
import PILeanTest.Morphs
import PILeanTest.SceneTheorems
import PILeanTest.SceneCamera
import PILeanTest.SceneCameraChecks
import PILeanTest.SceneCameraTheorems
import PILeanTest.SceneFigure
import PILeanTest.SceneWeb
import PILeanTest.SceneOutput
import PILeanTest.Panels
import PILeanTest.Geometry
import PILeanTest.GeometrySamples
import PILeanTest.SceneWebCamera
import PILeanTest.AxesChecks
import PILeanTest.PanelDiagrams
import PILeanTest.PanelCommDiagrams
import PILeanTest.PanelSamples
import PILeanTest.PanelGraphs
import PILeanTest.PanelDrawn
import PILeanTest.StandingRules
import PILeanTest.TrustBoundary
import PILeanTest.TrustStructure
import PILeanTest.Pdf
import PILeanTest.Explorers
import PILeanTest.ComplexDiagrams
import PILeanTest.Timeline
import PILeanTest.Motion
import PILeanTest.MotionFigures
import PILeanTest.MotionTrust
import PILeanTest.MotionPanels
import PILeanTest.Compositor
import PILeanTest.Readme
import PILeanTest.FolderNames
import PILeanTest.PngFiles
import PILeanTest.AuditChecks
import PILeanTest.AuditRelay
import PILeanTest.TeX
import PILeanTest.TeXExamples
import PILeanTest.HidingChecks
import PILeanTest.PanelPlane
import PILeanTest.PictureTrust
import PILeanTest.AlgebraKinds
import PILeanTest.AlgebraPictures
import PILeanTest.LogicKinds
import PILeanTest.LogicPictures
import PILeanTest.Topology
import PILeanTest.TopologyPictures
import PILeanTest.LeantexTrust
import PILeanTest.VisibilityChecks
import PILeanTest.DecodeChecks

/-!
# The axioms of the library, checked by the build

`#assert_standard_axioms PILean PILeanTest` goes through every declaration (theorems,
definitions, opaque constants, inductive types with their constructors and recursors alike) of
every imported module whose name starts with one of the given prefixes and fails, and with it
the build of the tests, if one of them depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` (`sorryAx`), a
`native_decide` or a `bv_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) in the library
would be such an axiom. The check does not rely on a list of theorem names, so a theorem added
later is covered without anyone remembering to list it. It sees the modules this file imports:
`PILean` (whose root file imports every module of the library but `PILean.Trust.Attr`, imported
here), and the test modules listed above. A check below fails if a module of the library is
missing, and `Axioms.coverageChecks`, which the test driver runs with the test modules of its own
imported environment (`test_modules%`), fails if a test module the driver imports is not among
those this file was compiled against.

An `axiom` declared in one of those modules, or in this one, is reported too, whether anything
uses it or not.

`#assert_modules_imported PILean` runs when this file is compiled. `Axioms.ioChecks`, which the
test driver runs on every `lake test`, compares the files below `PILean/` on disk at that moment
with the modules this file was compiled against, so a new library file that nothing imports is
reported even when the build of this file comes from the cache.

`Axioms.ioChecks` also reads the `import` lines of the sources and fails if `import PILean` reaches
`Lean` or `PILean.Trust.Attr`, or any module outside `Init`, `Std` and LeAnTeX, and if the modules
of LeAnTeX that it reaches (read in `.lake/packages/leantex`) reach any module outside `Init` and
`Std`; and if `PILean.Trust.LeantexBuild` imports a module or is not the library
`PILeanLeantexBuild` of its own (a precompiling package, such as Verso Blueprint, would then find a
cycle between PILean's shared library and the one that holds the module).

`#assert_figure_links` checks every link made by `figure_links` in the imported modules again,
by the check of `figure_links` (`PILean.Trust.figureTheoremProblem?`).

`#assert_figures_pinned PILeanTest except PILeanTest.Standing` checks that every theorem linked to
a figure of the test modules writes out the whole figure, with every definition of the test
modules it is built from (`PILean.Trust.figurePinProblem?`); the fixtures of the standing, whose
theorems are weak on purpose, are left out.

`#assert_standard_axioms` and `#assert_modules_imported` are defined in `PILean.Trust.Attr`, so
that a package built on PILean can run them on its own modules; the Mathlib package does.
-/

open Lean Elab Command PILean.Trust

namespace PILeanTest

-- An axiom declared in a checked module is reported even when nothing uses it, and so is a
-- theorem that uses one, and an inductive type, its constructor and its recursor whose types
-- mention one. The declarations are made and checked inside `withoutModifyingEnv`,
-- so they are not part of this module.
#guard_msgs in
run_cmd do
  let bad ← withoutModifyingEnv do
    let (bare, used, usesIt) := (mkIdent `_root_.PILeanTest.Planted.bare,
      mkIdent `_root_.PILeanTest.Planted.used, mkIdent `_root_.PILeanTest.Planted.usesIt)
    elabCommand (← `(axiom $bare : Nat))
    elabCommand (← `(axiom $used : 1 = 2))
    elabCommand (← `(theorem $usesIt : 1 = 2 := $(mkIdent `PILeanTest.Planted.used)))
    let (ty, ctorAx) := (mkIdent `_root_.PILeanTest.Planted.T, mkIdent `_root_.Planted.inCtor)
    elabCommand (← `(axiom $ctorAx : Nat))
    elabCommand (← `(inductive $ty where
      | $(mkIdent `mk):ident : Fin $(mkIdent `Planted.inCtor) → $(mkIdent `PILeanTest.Planted.T)))
    liftCoreM (nonStandardAxioms (`PILeanTest).isPrefixOf)
  for p in [(`PILeanTest.Planted.bare, `PILeanTest.Planted.bare),
      (`PILeanTest.Planted.used, `PILeanTest.Planted.used),
      (`PILeanTest.Planted.usesIt, `PILeanTest.Planted.used),
      (`PILeanTest.Planted.T, `Planted.inCtor), (`PILeanTest.Planted.T.mk, `Planted.inCtor),
      (`PILeanTest.Planted.T.rec, `Planted.inCtor)] do
    unless bad.contains p do throwError "{p.2} was not reported for {p.1}"

/-- `#assert_figure_links n` fails unless the imported modules link at least `n` theorems to
figures with `figure_links` and each link still passes the check of `figure_links`
(`PILean.Trust.figureTheoremProblem?`). -/
elab "#assert_figure_links " n:num : command => do
  let env ← getEnv
  let figures := (PILean.Trust.registeredFigures env).map (·.decl)
  let mut links := 0
  for fig in figures do
    for thm in PILean.Trust.figureTheorems env fig do
      links := links + 1
      if let some msg ← liftCoreM (PILean.Trust.figureTheoremProblem? fig thm) then
        throwError "the link from {fig} to {thm}: {msg}"
  unless n.getNat ≤ links do
    throwError "{links} links from figures to theorems, expected at least {n.getNat}"

/-- `checked_modules%` is the `Array Name` of the modules of `PILean` this module imports, as
they were when it was compiled. -/
elab "checked_modules%" : term => do
  let names := (← getEnv).header.moduleNames.filter (`PILean).isPrefixOf
  return toExpr names

/-- The modules of `PILean` the checks of this file cover. -/
def checkedModules : Array Name := checked_modules%

/-- `test_modules%` is the `Array Name` of the modules of `PILeanTest` that the module it is
written in imports, directly or not, read from its imported environment when it is compiled. -/
elab "test_modules%" : term => do
  let names := (← getEnv).header.moduleNames.filter (`PILeanTest).isPrefixOf
  return toExpr names

/-- The modules of `PILeanTest` the checks of this file cover. -/
def checkedTestModules : Array Name := test_modules%

/-- The modules of `driver` other than this one that are not in `checked`. -/
def uncoveredModules (driver checked : Array Name) : Array Name :=
  driver.filter fun m => m != `PILeanTest.Axioms && !checked.contains m

/-- The checks that the axiom check covers every test module of the test driver, given the
modules the driver imports (`test_modules%` written in the driver); and that a module missing
from the check is reported. -/
def Axioms.coverageChecks (driver : Array Name) : Array (String × Bool) :=
  let missing := uncoveredModules driver checkedTestModules
  #[(s!"axioms: every test module the test driver imports is covered by the axiom check \
      (not covered: {missing})", missing.isEmpty && driver.contains `PILeanTest.Axioms &&
      driver.size > 10),
    ("axioms: a test module of the driver that the check does not import is reported",
      uncoveredModules #[`X.A, `X.B, `PILeanTest.Axioms] #[`X.A] == #[`X.B])]

/-- The modules a source file imports: the lines `import M` that follow its licence comment. -/
def headerImports (src : String) : Array Name := Id.run do
  let mut out := #[]
  let mut started := false
  for line in src.splitOn "\n" do
    if !started then
      started := line.trimAscii.toString == "-/"
    else if line.startsWith "import " then
      out := out.push (line.drop 7).trimAscii.toString.toName
    else if !line.trimAscii.isEmpty then
      break
  return out

/-- The modules `root` imports, directly or not, among those whose names start with a name of
`roots` (`root` by default) and whose sources are found from the folder `base` (`A.B` as
`A/B.lean`), and the modules outside that tree that they import (`Init`, `Std` and the like). -/
partial def importClosure (root : Name) (base : System.FilePath := ".")
    (roots : Array Name := #[root]) : IO (Array Name × Array Name) := do
  let mut seen : Array Name := #[]
  let mut external : Array Name := #[]
  let mut todo := #[root]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    unless seen.contains m do
      seen := seen.push m
      let file : System.FilePath := (m.components.foldl (· / ·.toString) base : System.FilePath)
        |>.withExtension "lean"
      if roots.any (·.isPrefixOf m) && (← file.pathExists) then
        todo := todo ++ headerImports (← IO.FS.readFile file)
      else
        external := external.push m
  return (seen, external)

/-- The checks of the test driver: every `.lean` file below `PILean/` on disk when `lake test`
runs is one of the modules this file checked when it was compiled, so that a new file that no
module imports is reported even when this file is not rebuilt; and the comparison reports a
stray file in a scratch folder. -/
def Axioms.ioChecks : IO (Array (String × Bool)) := do
  let missing ← unknownModules "PILean" `PILean checkedModules
  unless missing.isEmpty do
    IO.eprintln s!"modules below PILean/ that the axiom check does not cover: {missing}"
  let dir ← IO.FS.createTempDir
  let stray ← try
      IO.FS.createDirAll (dir / "X" / "B")
      IO.FS.writeFile (dir / "X" / "A.lean") ""
      IO.FS.writeFile (dir / "X" / "B" / "C.lean") ""
      IO.FS.writeFile (dir / "X" / "notes.txt") ""
      unknownModules (dir / "X") `X #[`X.A]
    finally IO.FS.removeDirAll dir
  let (closure, external) ← importClosure `PILean
  let initStd := fun (m : Name) => m == `Init || m == `Std || (`Std).isPrefixOf m
  let leantex := fun (m : Name) => (`LeAnTeX).isPrefixOf m || (`LeAnTeXFonts).isPrefixOf m
  let leanFree := external.all fun m => initStd m || leantex m
  -- LeAnTeX's modules that PILean imports, followed in LeAnTeX's own sources
  let (texClosure, texExternal) ← importClosure `LeAnTeX (".lake" / "packages" / "leantex")
    #[`LeAnTeX, `LeAnTeXFonts]
  let texRoots := (external.filter leantex)
  let (texClosure, texExternal) ← texRoots.foldlM (init := (texClosure, texExternal))
    fun (c, e) m => do
      let (c', e') ← importClosure m (".lake" / "packages" / "leantex") #[`LeAnTeX, `LeAnTeXFonts]
      return (c ++ c', e ++ e')
  return #[
    ("imports: `import PILean` reaches Init, Std and LeAnTeX only, not Lean",
      leanFree && closure.size > 50 && !external.isEmpty && !closure.contains `PILean.Trust.Attr &&
        !texRoots.isEmpty),
    ("imports: the modules of LeAnTeX that PILean imports reach Init and Std only",
      texClosure.size > 50 && texExternal.all initStd),
    ("imports: `import PILean` reaches Init and Std only, not Lean",
      leanFree && closure.size > 50 && !external.isEmpty && !closure.contains `PILean.Trust.Attr),
    ("imports: the module with the attribute `figure` imports Lean",
      headerImports (← IO.FS.readFile "PILean/Trust/Attr.lean") |>.contains `Lean),
    ("imports: the module of the build's record of LeAnTeX imports no module and is a library of \
        its own, so that PILean's shared library and its own do not need each other",
      (headerImports (← IO.FS.readFile "PILean/Trust/LeantexBuild.lean")).isEmpty &&
        ((← IO.FS.readFile "lakefile.lean").splitOn ("lean_lib PILeanLeantexBuild where\n" ++
          "  roots := #[`PILean.Trust.LeantexBuild]")).length == 2),
    ("axioms: every module below PILean/ is covered by the axiom check",
      missing.isEmpty && checkedModules.contains `PILean.Trust.Attr),
    ("axioms: a module file that is not imported is reported", stray == #[`X.B.C])]

#assert_modules_imported PILean

#assert_standard_axioms PILean PILeanTest

#assert_typesetter_opaque PILean PILeanTest PILeanTestAux

-- Statements that depend on LeAnTeX are reported: a theorem on the implementation of the measure,
-- a private one, definitions whose type is a proposition (an instance of a class of propositions
-- among them), and theorems on LeAnTeX's math layout, on the pieces of a label and on its font
-- data. The declarations are made and checked inside `withoutModifyingEnv`.
#guard_msgs in
run_cmd do
  let bad ← withoutModifyingEnv do
    let impl := "PILean.Text.TeX.setImpl LeAnTeX.Fonts.builtinFigure .roman \"x\" { size := 10 }"
    for src in [
        s!"theorem _root_.PILeanTest.Planted.impl : {impl} = {impl} := rfl",
        s!"private theorem _root_.PILeanTest.Planted.priv : {impl} = {impl} := rfl",
        s!"def _root_.PILeanTest.Planted.propDef : {impl} = {impl} := rfl",
        s!"abbrev _root_.PILeanTest.Planted.propAbbrev : {impl} = {impl} := rfl",
        "class _root_.PILeanTest.Planted.Fact (p : Prop) : Prop where out : p",
        s!"instance _root_.PILeanTest.Planted.inst : \
          _root_.PILeanTest.Planted.Fact ({impl} = {impl}) := ⟨rfl⟩",
        "theorem _root_.PILeanTest.Planted.layout : LeAnTeX.layout \"x\" {} = \
          LeAnTeX.layout \"x\" {} := rfl",
        "theorem _root_.PILeanTest.Planted.pieces (l : LeAnTeX.Label) : LeAnTeX.Label.pieces l = \
          LeAnTeX.Label.pieces l := rfl",
        "theorem _root_.PILeanTest.Planted.fonts : LeAnTeX.Fonts.builtinFigure = \
          LeAnTeX.Fonts.builtinFigure := rfl",
        "theorem _root_.PILeanTest.Planted.clean : PILean.TextEngine.tex = \
          PILean.TextEngine.tex := rfl",
        "theorem _root_.PILeanTest.Planted.files : LeAnTeX.Fonts.figureFiles.length = \
          LeAnTeX.Fonts.figureFiles.length := rfl"] do
      match Parser.runParserCategory (← getEnv) `command src with
      | .ok stx => elabCommand stx
      | .error e => throwError e
    let sts ← liftTermElabM (statementsOf #[`PILeanTest.Planted])
    return typesetterProblems (← getEnv)
      (sts.filter fun n => ((toString n).splitOn "PILeanTest.Planted.").length > 1)
  let says := fun (part : String) => bad.any fun b => (b.splitOn part).length > 1
  for n in ["Planted.impl ", "Planted.priv ", "Planted.propDef ", "Planted.propAbbrev ",
      "Planted.inst ", "Planted.layout ", "Planted.pieces ", "Planted.fonts "] do
    unless says n do throwError "{n} was not reported: {bad}"
  if says "Planted.clean " || says "Planted.files " then
    throwError "a statement on the engine or on the identity data of the fonts was reported: {bad}"

#assert_figure_links 20

-- Every theorem linked to a figure of the test modules determines the whole figure, except the
-- fixtures of `PILeanTest.Standing`, `PILeanTest.StandingRules` and `PILeanTest.TrustBoundary`,
-- whose theorems are weak on purpose.
#assert_figures_pinned PILeanTest except PILeanTest.Standing PILeanTest.StandingRules
  PILeanTest.TrustBoundary

end PILeanTest
