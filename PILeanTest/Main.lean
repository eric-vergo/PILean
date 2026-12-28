/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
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
import PILeanTest.TeX
import PILeanTest.Graphs
import PILeanTest.GraphOrder
import PILeanTest.GraphQuality
import PILeanTest.GraphDot
import PILeanTest.Exact
import PILeanTest.Enclosures
import PILeanTest.RealCyc
import PILeanTest.FigureChecks
import PILeanTest.Plane
import PILeanTest.GraphRoutes
import PILeanTest.GraphBundles
import PILeanTest.Trust
import PILeanTest.TrustBuild
import PILeanTest.Inert
import PILeanTest.Bounds
import PILeanTest.Tools
import PILeanTest.Axioms
import PILeanTest.DivisionMutations
import PILeanTest.Diagrams
import PILeanTest.AlgebraDiagrams
import PILeanTest.NumberDiagrams
import PILeanTest.LinkRefusals
import PILeanTest.Standing
import PILeanTest.Picture
import PILeanTest.PictureKernel
import PILeanTest.VisibilityChecks
import PILeanTest.PictureRender
import PILeanTest.PictureFaults
import PILeanTest.PngFiles
import PILeanTest.Scenes
import PILeanTest.SceneChecks
import PILeanTest.SceneOutput
import PILeanTest.Morphs
import PILeanTest.SceneCamera
import PILeanTest.SceneCameraChecks
import PILeanTest.SceneFigure
import PILeanTest.SceneWeb
import PILeanTest.Panels
import PILeanTest.Geometry
import PILeanTest.SceneWebCamera
import PILeanTest.AxesChecks
import PILeanTest.PanelDiagrams
import PILeanTest.PanelCommDiagrams
import PILeanTest.PanelGraphs
import PILeanTest.PanelPlane
import PILeanTest.PanelDrawn
import PILeanTest.PanelSamples
import PILeanTest.StandingRules
import PILeanTest.TrustBoundary
import PILeanTest.TrustStructure
import PILeanTest.Pdf
import PILeanTest.Explorers
import PILeanTest.ComplexDiagrams
import PILeanTest.Timeline
import PILeanTest.Motion
import PILeanTest.MotionTrust
import PILeanTest.MotionPanels
import PILeanTest.Compositor
import PILeanTest.PictureTrust
import PILeanTest.AlgebraKinds
import PILeanTest.AlgebraPictures
import PILeanTest.LogicKinds
import PILeanTest.LogicPictures
import PILeanTest.Topology
import PILeanTest.TopologyPictures
import PILeanTest.HidingChecks
import PILeanTest.DecodeChecks
import PILeanTest.LeantexTrust
import PILeanTest.Readme
import PILeanTest.FolderNames
import PILeanTest.AuditChecks
import PILeanTest.AuditRelay

/-!
# The test driver

`lake test` runs the named checks (`PILeanTest.Color`, `PILeanTest.Units`, `PILeanTest.Png`,
`PILeanTest.Image`, `PILeanTest.Raster`, `PILeanTest.Blur`, `PILeanTest.Anim`,
`PILeanTest.Timeline`, `PILeanTest.Motion`, `PILeanTest.MotionPanels`,
`PILeanTest.MotionTrust`, `PILeanTest.Plots`,
`PILeanTest.Graphs`, `PILeanTest.GraphOrder`, `PILeanTest.GraphRoutes`, `PILeanTest.Trust`,
`PILeanTest.TrustBuild`, `PILeanTest.Inert`, `PILeanTest.Exact`, `PILeanTest.RealCyc`,
`PILeanTest.Plane`,
`PILeanTest.Diagrams`, `PILeanTest.AlgebraDiagrams`, `PILeanTest.NumberDiagrams`,
`PILeanTest.Standing`, `PILeanTest.StandingRules`, `PILeanTest.TrustBoundary`,
`PILeanTest.Pdf`, `PILeanTest.Explorers`, `PILeanTest.AuditChecks`, `PILeanTest.AuditRelay`,
`PILeanTest.Compositor`, `PILeanTest.Picture`, `PILeanTest.PictureKernel`,
`PILeanTest.PictureRender`, `PILeanTest.PictureFaults`, `PILeanTest.PngFiles`,
`PILeanTest.SceneChecks`, `PILeanTest.SceneCameraChecks`,
`PILeanTest.Morphs`, `PILeanTest.SceneFigure`, `PILeanTest.SceneWeb`,
`PILeanTest.SceneWebCamera`, `PILeanTest.SceneOutput`, `PILeanTest.Panels`, `PILeanTest.AxesChecks`, `PILeanTest.PanelDiagrams`,
`PILeanTest.PanelCommDiagrams`, `PILeanTest.PanelGraphs`, `PILeanTest.PanelPlane`,
`PILeanTest.PanelDrawn`, `PILeanTest.PanelSamples`, `PILeanTest.Geometry`, `PILeanTest.Topology`,
`PILeanTest.AlgebraKinds`, `PILeanTest.LogicKinds`, `PILeanTest.HidingChecks`, `PILeanTest.PictureTrust`,
`PILeanTest.LeantexTrust`), the
examples of the README and the recorded export of `docs/TRUST.md` as they are written
(`PILeanTest.Readme`), the names at the top of the repository (`PILeanTest.FolderNames`), the
changes to the writer's division that must stop the motions they reach
(`PILeanTest.DivisionMutations`), and
compares every gallery figure's SVG and PNG, every gallery plane figure's (the diagrams' among
them) and graph's SVG and
PNG, every gallery animation's SVG, APNG, GIF and poster, and the SVG of every golden motion of
plane figures and picture of panels (`PILeanTest.Motion`, `PILeanTest.MotionPanels`) and the
SVG and PNG of its contact sheet (`PILean.Trust.CheckedMotion.sheet`), with its files in
`examples/` (the goldens), byte for byte;
it also renders each figure twice to check that the output is
deterministic. `lake exe pilean-test --update` rewrites
the goldens (as `lake exe pilean-gallery` does); `--compare-out DIR` writes the files of
`tools/compare-render.py`; `--pdf-out DIR` writes every gallery PDF with a PNG of the same
picture for `tools/pdf-compare.py`;
`--scene-output-checks` runs only the checks of the files of a scene, `--scene-output DIR`
writes such files of sample scenes and `--scene-output-cost` times the draw of their frames;
`--bench` times a 2000 × 1200 plot; `--graph-bench` times the graph
layout and its output on module graphs of 100, 800 and 3000 nodes;
`--graph-compare-out DIR` writes the files of `tools/graph-compare.py`;
`--bundle-measures [NAME…]` prints the measures of the spline and bundled routes of the measured
graphs and graph files, `--bundle-checks` runs the checks of bundled routes alone, and
`--bundle-out DIR [NAME…]` writes their drawings;
`--graph-quality DIR width N` and `--graph-quality-files SRC DIR width N` measure the layouts with
the layers no wider than `N` pixels (`LayeredOptions.maxLayerWidth`); `--specimen-out DIR` writes
the lettering specimen sheet (`lettering-specimen.svg` and `.png`); `--anim-bench` times a
120-frame animation in each format.
`PILeanTest.Bounds` runs the readers on hostile inputs in child processes (`pilean-probe`)
under CPU and memory bounds, and `PILeanTest.Tools` runs the command-line tools on hostile
folders; `--bounds` runs only these two. `--tex-checks` runs only the checks of the text set by
LeAnTeX (`PILeanTest.TeX`), and `--readme-checks` only those of `PILeanTest.Readme`.
`--folder-checks` runs only the checks of `PILeanTest.FolderNames`, and `--png-file-checks` only
those of `PILeanTest.PngFiles`.
`--topology-checks` runs only the checks of knots, surfaces and complexes with their gallery files,
and `--topology-update` writes these files (`PILeanTest.Topology`). `--algebra-checks` and
`--algebra-update` do so for Dynkin diagrams, root systems, string diagrams, lattices and spectral
sequences (`PILeanTest.AlgebraKinds`), and `--logic-checks` and `--logic-update` for matrices,
derivations, automata, sorting networks and Venn diagrams (`PILeanTest.LogicKinds`).
`lake exe pilean-test --png-out DIR` writes the PNG writer's files to `DIR` for
`tools/png-check.py`.
`lake exe pilean-test --anim-out DIR` writes sample GIF and APNG files to `DIR` for other software
to check; `--motion-out DIR` writes the golden motions and pictures of panels (with their narrow
renditions), their key stills and what `tools/motion-browser-check.py` expects of them to `DIR`,
`--morph-out DIR` writes a strip of frames of each scene of `PILeanTest.Morphs` and
`--morph-checks` runs its checks alone, and `--motion-checks` runs the checks of
`PILeanTest.Motion` and `PILeanTest.MotionPanels`
alone.
-/

open PILeanTest

/-- The test modules this driver imports, directly or not, read from its imported environment
when it is compiled. -/
def driverModules : Array Lean.Name := test_modules%

/-- The modules whose figures `pilean-build` renders as the gallery (`PILeanTest.Build`). -/
def galleryModules : Array String :=
  #["PILeanTest.Examples", "PILeanTest.ExactExamples", "PILeanTest.PlaneExact",
    "PILeanTest.Diagrams", "PILeanTest.AlgebraDiagrams", "PILeanTest.NumberDiagrams",
    "PILeanTest.Explorers", "PILeanTest.ComplexDiagrams", "PILeanTest.MotionFigures",
    "PILeanTest.TopologyPictures", "PILeanTest.AlgebraPictures", "PILeanTest.LogicPictures"]

/-- The scenes whose animated files `--scene-web-out` writes, by name. -/
def webFiles : List (String × PILean.Scene Rat) :=
  Scenes.scenes ++ SceneWeb.webScenes ++ SceneWeb.morphScenes ++ SceneCamera.cameraScenes ++
    SceneWebCamera.films

-- `figures%` checks the link of each figure of the gallery again in this one declaration, so the
-- limit is on their sum
set_option maxHeartbeats 6000000 in
/-- Every figure of the gallery is marked an illustration, so `pilean-build --require-standing`
builds it. -/
def standingChecks : Array (String × Bool) :=
  let gallery := (figures% : Array PILean.Trust.FigureEntry).filter
    (galleryModules.contains ·.module)
  #[("standing: every figure of the gallery is a marked illustration",
      gallery.size > 40 && (PILean.Trust.unmarkedIllustrations gallery).isEmpty &&
        gallery.all (·.standing matches .illustration _))]

/-- Runs the checks; exit status 1 if any fails. -/
def main (args : List String) : IO UInt32 := do
  let mut failed := 0
  match args with
  | ["--png-out", dir] => Png.writeScratch dir; return 0
  | "--png-out" :: _ => IO.eprintln "usage: --png-out DIR"; return 1
  | ["--anim-out", dir] => AnimFiles.writeSamples dir; return 0
  | "--anim-out" :: _ => IO.eprintln "usage: --anim-out DIR"; return 1
  | ["--motion-out", dir] =>
    MotionChecks.writeBrowserFiles dir
    MotionPanelsChecks.writeBrowserFiles dir
    return 0
  | ["--motion-checks"] =>
    let r := MotionChecks.checks ++ MotionPanelsChecks.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | "--motion-out" :: _ => IO.eprintln "usage: --motion-out DIR"; return 1
  | ["--picture-render"] =>
    let r := PictureRender.checks ++ (← PictureRender.sourceChecks) ++
      (← PictureRender.goldenChecks false)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--png-file-checks"] =>
    let r := PngFiles.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--visibility-cost"] => VisibilityChecks.costReport; return 0
  | ["--visibility-forms"] =>
    let r ← VisibilityChecks.ioChecks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--trust-checks"] =>
    let r := HidingChecks.checks ++ PictureTrust.checks ++ PictureTrust.wordChecks ++
      (← PictureTrust.ioChecks) ++ LeantexTrust.checks ++ (← LeantexTrust.ioChecks) ++
      TeX.checks ++ VisibilityChecks.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--scene-checks"] =>
    let r := SceneChecks.checks ++ SceneCameraChecks.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--camera-checks"] =>
    let r := SceneCameraChecks.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--scene-web-checks"] =>
    let r := SceneWeb.checks () ++ SceneWebCamera.checks ()
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | "--scene-web-out" :: dir :: names =>
    SceneWeb.writeFiles dir names (list := webFiles)
    return 0
  | "--scene-web-verify" :: dir :: names =>
    SceneWeb.writeFiles dir names (verify := true) (list := webFiles)
    return 0
  | ["--scene-output-checks"] =>
    let r := SceneOutput.checks () ++
      (← IO.FS.withTempDir SceneOutput.ioChecks)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--scene-output", dir] => SceneOutput.writeOutputs dir; return 0
  | ["--scene-output-cost"] => SceneOutput.printCost; return 0
  | ["--panel-checks"] =>
    let r := Panels.checks ++ PanelDiagrams.checks ++ PanelCommDiagrams.checks ++
      PanelPlane.checks ++ PanelSamples.checks ++
      (← PanelCommDiagrams.goldenChecks false) ++ (← PanelSamples.goldenChecks false)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--panel-out", dir] =>
    Panels.writeFiles dir
    PanelDiagrams.writeFiles dir
    PanelCommDiagrams.writeFiles dir
    PanelSamples.writeFiles dir
    return 0
  | ["--panel-update"] =>
    let _ ← PanelCommDiagrams.goldenChecks true
    let _ ← PanelSamples.goldenChecks true
    return 0
  | ["--axes-checks"] =>
    let r := AxesChecks.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--axes-out", dir] => AxesChecks.writeFiles dir; return 0
  | ["--panel-graph-checks"] =>
    let r := PanelGraphs.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--panel-graph-out", dir] => PanelGraphs.writeFiles dir; return 0
  | ["--panel-drawn-checks"] =>
    let r := PanelDrawn.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--panel-drawn-out", dir] => PanelDrawn.writeFiles dir; return 0
  | ["--geometry-checks"] =>
    let r := GeometryChecks.checks () ++ (← GeometryChecks.goldenChecks false).toList
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).length} of {r.length} hold"
    return if r.all (·.2) then 0 else 1
  | ["--geometry-update"] => let _ ← GeometryChecks.goldenChecks true; return 0
  | ["--geometry-out", dir] => GeometryChecks.writeFiles dir; return 0
  | ["--morph-checks"] =>
    let r := Morphs.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--morph-out", dir] => Morphs.writeStrips dir; return 0
  | ["--scene-out", dir] =>
    Scenes.writeSheets dir
    Scenes.writeSheets dir (list := SceneCamera.cameraScenes)
    return 0
  | ["--scene-cost"] => SceneChecks.printCost; return 0
  | ["--picture-update"] => let _ ← PictureRender.goldenChecks true; return 0
  | ["--topology-checks"] =>
    let r := PILeanTest.Topology.checks ++ (← PILeanTest.Topology.goldenChecks false)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--algebra-checks"] =>
    let r := PILeanTest.AlgebraKinds.checks ++ (← PILeanTest.AlgebraKinds.goldenChecks false)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--algebra-update"] => let _ ← PILeanTest.AlgebraKinds.goldenChecks true; return 0
  | ["--logic-checks"] =>
    let r := PILeanTest.LogicKinds.checks ++ (← PILeanTest.LogicKinds.goldenChecks false)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--logic-update"] => let _ ← PILeanTest.LogicKinds.goldenChecks true; return 0
  | ["--topology-update"] => let _ ← PILeanTest.Topology.goldenChecks true; return 0
  | ["--picture-out", dir] => PictureRender.writeFiles dir; return 0
  | ["--compare-out", dir] => Raster.writeCompare dir; return 0
  | ["--pdf-out", dir] => PdfChecks.writeCompare dir; return 0
  | "--pdf-out" :: _ => IO.eprintln "usage: --pdf-out DIR"; return 1
  | ["--specimen-out", dir] => Lettering.writeSpecimen dir; return 0
  | "--specimen-out" :: _ => IO.eprintln "usage: --specimen-out DIR"; return 1
  | ["--bench"] => Raster.bench; return 0
  | ["--video-checks"] => return (← Video.run)
  | ["--video-out", dir] => VideoSamples.writeSamples dir; return 0
  | ["--video-out", dir, raw] => VideoSamples.writeSamples dir (some raw); return 0
  | "--video-out" :: _ => IO.eprintln "usage: --video-out DIR [RAWDIR]"; return 1
  | ["--video-bench"] => VideoSamples.bench; return 0
  | ["--h264-out", dir] => H264Data.writeOracleFiles dir; return 0
  | ["--h264-checks"] => return (← VideoH264.run true)
  | ["--h264-checks", "fast"] => return (← VideoH264.run false)
  | ["--h264-bench"] => H264Data.bench; return 0
  | ["--h264-out", dir, "player"] => H264Data.writeOracleFiles dir true; return 0
  | ["--video-memory", "raw", out] => VideoSamples.memoryRun true out; return 0
  | ["--video-memory", "animation", out] => VideoSamples.memoryRun false out; return 0
  | ["--video-memory", "mp4", out] => VideoSamples.memoryMp4 out; return 0
  | ["--video-raw", file, out] =>
    let bytes ← IO.FS.readBinFile file
    let info ← match PILean.Video.readMovInfo bytes with
      | .ok i => pure i
      | .error e => IO.eprintln s!"{file}: {e}"; return 1
    let lim := PILean.Video.defaultLimits
    let h ← IO.FS.Handle.mk out .write
    let mut canvas := PILean.Png.filledBytes (info.width * info.height * 4)
    if info.codec == .animation && info.depth == 24 then
      canvas := PILean.Video.QtRle.fill canvas 0 (info.width * info.height)
        (PILean.Png.filledBytes 3) 0 3
    for i in [0:info.sizes.size] do
      match PILean.Video.decodeSample bytes info lim canvas i with
      | .ok c => canvas := c; h.write c
      | .error e => IO.eprintln s!"{file}: frame {i}: {e}"; return 1
    IO.println s!"{info.width}x{info.height} frames {info.sizes.size}"
    return 0
  | ["--anim-bench"] => Plots.animBench; return 0
  | ["--graph-bench"] => Graphs.bench; return 0
  | ["--graph-quality"] => GraphQuality.report none; return 0
  | ["--graph-quality", dir] => GraphQuality.report (some dir); return 0
  | ["--graph-quality-files", src] =>
    GraphQuality.reportGraphs (← GraphQuality.fileGraphs src) none; return 0
  | ["--graph-quality-files", src, dir] =>
    GraphQuality.reportGraphs (← GraphQuality.fileGraphs src) (some dir); return 0
  | ["--graph-quality-files", src, dir, "packed"] =>
    GraphQuality.reportGraphs (← GraphQuality.fileGraphs src) (some dir) (packed := true)
    return 0
  | ["--graph-quality-files", src, dir, "width", w] =>
    GraphQuality.reportGraphs (← GraphQuality.fileGraphs src) (some dir)
      (o := { maxLayerWidth := w.toNat!.toFloat })
    return 0
  | ["--graph-quality", dir, "width", w] =>
    GraphQuality.reportGraphs GraphQuality.graphs (some dir)
      (o := { maxLayerWidth := w.toNat!.toFloat })
    return 0
  | ["--graph-problems", name] => GraphQuality.problems name; return 0
  | ["--layout-dot", file] =>
    match PILean.Graph.layoutDot (← IO.FS.readFile file) with
    | .ok out => IO.print out; return 0
    | .error e => IO.eprintln s!"{file}: {e}"; return 1
  | ["--dot-sample"] => IO.print GraphDot.sample; return 0
  | ["--tex-checks"] =>
    let r := TeX.checks ++ (← TeX.ioChecks false)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--readme-checks"] =>
    let r ← Readme.ioChecks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--folder-checks"] =>
    let r := FolderNames.checks ++ (← FolderNames.ioChecks)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--bounds"] =>
    let r := (← Bounds.ioChecks) ++ (← Tools.ioChecks)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    return if r.all (·.2) then 0 else 1
  | "--bundle-out" :: dir :: names => GraphBundles.writeSamples dir names; return 0
  | "--bundle-measures" :: names => GraphBundles.printMeasures {} names; return 0
  | ["--bundle-checks"] =>
    let r := GraphBundles.checks
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | "--audit-checks" :: groups =>
    let all : List (String × IO (Array (String × Bool))) := [
      ("sources", AuditChecks.sourcesChecks), ("output", AuditChecks.outputChecks),
      ("writers", AuditChecks.writerChecks), ("total", AuditChecks.totalMainChecks),
      ("walk", AuditChecks.walkChecks), ("probes", AuditChecks.probeChecks),
      ("folders", AuditChecks.folderRuleChecks), ("fixture", AuditChecks.fixtureChecks),
      ("boundary", AuditChecks.boundaryChecks), ("self-check", AuditChecks.selfCheckChecks),
      ("confinement", AuditChecks.confinementChecks), ("gallery", AuditChecks.galleryChecks),
      ("relay", AuditRelay.relayChecks), ("property", AuditRelay.relayPropertyChecks),
      ("grants", AuditRelay.grantChecks), ("copy", AuditRelay.copyChecks),
      ("identity", AuditRelay.identityChecks),
      ("bounds", AuditRelay.boundChecks), ("stop", AuditRelay.stopChecks),
      ("records", AuditRelay.recordChecks)]
    let mut r := #[]
    for (g, act) in all do
      if groups.isEmpty || groups.contains g then r := r ++ (← act)
    for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
    IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
    return if r.all (·.2) then 0 else 1
  | ["--graph-compare-out", dir] => Graphs.writeCompare dir; return 0
  | "--graph-compare-out" :: _ => IO.eprintln "usage: --graph-compare-out DIR"; return 1
  | _ => pure ()
  let checks := Color.checks ++ Units.checks ++ Png.checks ++ (← Png.ioChecks) ++
    Image.checks ++ (← Image.perfChecks) ++ Raster.checks ++ (← Raster.ioChecks) ++ Blur.checks ++
    PngFiles.checks ++
    Anim.checks ++ (← Anim.ioChecks) ++ Video.checks () ++ VideoH264.checks ++
    TimelineChecks.checks ++ MotionChecks.checks ++
    MotionPanelsChecks.checks ++ MotionTrust.checks ++ (← MotionTrust.ioChecks) ++
    Plots.checks ++ Lettering.checks ++
    Graphs.checks ++ GraphOrder.checks ++ GraphRoutes.checks ++ GraphBundles.checks ++
    GraphQuality.checks ++ (← GraphQuality.ioChecks) ++ (← GraphBundles.ioChecks) ++ GraphDot.checks ++
    Trust.checks ++ (← Trust.ioChecks) ++ TrustBuild.checks ++
    (← TrustBuild.ioChecks) ++ Inert.checks ++ (← Inert.ioChecks) ++ ExactChecks.checks ++
    Enclosures.checks ++ RealCyc.checks ++ FigureChecks.checks ++ (← FigureChecks.ioChecks) ++
    PlaneChecks.checks ++ (← Bounds.ioChecks) ++ (← Tools.ioChecks) ++ (← Axioms.ioChecks) ++
    (← DivisionMutations.ioChecks) ++
    Axioms.coverageChecks driverModules ++ Diagrams.checks ++ AlgebraDiagrams.checks ++
    NumberDiagrams.checks ++ PictureChecks.checks ++ (← PictureChecks.ioChecks) ++
    PictureRender.checks ++ (← PictureRender.sourceChecks) ++
    (← PictureRender.goldenChecks (args == ["--update"])) ++ PictureFaults.checks ++
    (← PictureFaults.ioChecks) ++
    SceneChecks.checks ++ SceneCameraChecks.checks ++ SceneWeb.checks () ++
    SceneWebCamera.checks () ++
    Morphs.checks ++ SceneFigure.checks () ++
    SceneOutput.checks () ++ (← IO.FS.withTempDir SceneOutput.ioChecks) ++
    (GeometryChecks.checks ()).toArray ++
    (← GeometryChecks.goldenChecks (args == ["--update"])) ++
    PILeanTest.Topology.checks ++ (← PILeanTest.Topology.goldenChecks (args == ["--update"])) ++
    Panels.checks ++ AxesChecks.checks ++ PanelDiagrams.checks ++
    PanelCommDiagrams.checks ++ PanelGraphs.checks ++ PanelPlane.checks ++ PanelDrawn.checks ++
    PanelSamples.checks ++ (← PanelCommDiagrams.goldenChecks (args == ["--update"])) ++
    (← PanelSamples.goldenChecks (args == ["--update"])) ++
    PILeanTest.AlgebraKinds.checks ++
    (← PILeanTest.AlgebraKinds.goldenChecks (args == ["--update"])) ++
    PILeanTest.LogicKinds.checks ++
    (← PILeanTest.LogicKinds.goldenChecks (args == ["--update"])) ++
    Standing.checks ++ Standing.manifestChecks ++ (← Standing.ioChecks) ++ StandingRules.checks ++
    (← Readme.ioChecks) ++ FolderNames.checks ++ (← FolderNames.ioChecks) ++
    HidingChecks.checks ++ VisibilityChecks.checks ++
    (← VisibilityChecks.ioChecks) ++ PictureTrust.checks ++
    PictureTrust.wordChecks ++
    (← PictureTrust.ioChecks) ++ LeantexTrust.checks ++ (← LeantexTrust.ioChecks) ++
    (← TrustBoundary.swapChecks) ++ (← TrustBoundary.squatChecks) ++
    (← TrustBoundary.checkerChecks) ++ (← AuditChecks.sourcesChecks) ++
    (← AuditChecks.outputChecks) ++ (← AuditChecks.writerChecks) ++
    (← AuditChecks.totalMainChecks) ++
    (← AuditChecks.walkChecks) ++ (← AuditChecks.probeChecks) ++
    (← AuditChecks.folderRuleChecks) ++ (← AuditChecks.boundaryChecks) ++
    (← AuditChecks.fixtureChecks) ++ (← AuditChecks.selfCheckChecks) ++
    (← AuditChecks.confinementChecks) ++ (← AuditChecks.galleryChecks) ++
    (← AuditRelay.relayChecks) ++ (← AuditRelay.relayPropertyChecks) ++
    (← AuditRelay.grantChecks) ++ (← AuditRelay.copyChecks) ++
    (← AuditRelay.identityChecks) ++
    (← AuditRelay.boundChecks) ++ (← AuditRelay.stopChecks) ++ (← AuditRelay.recordChecks) ++
    PdfChecks.checks ++
    Explorers.checks ++
    ComplexDiagrams.checks ++ standingChecks ++
    (← PdfChecks.goldenChecks (args == ["--update"])) ++ Compositor.checks ++
    (← Compositor.goldenChecks (args == ["--update"])) ++ TeX.checks ++
    (← TeX.ioChecks (args == ["--update"]))
  for (name, ok) in checks do
    if !ok then IO.eprintln s!"FAIL {name}"; failed := failed + 1
  IO.println s!"checks: {checks.size - failed} of {checks.size} hold"
  for (name, fig) in Examples.gallery do
    let svg := fig.toSvg
    let path : System.FilePath := "examples" / name
    if args == ["--update"] then
      IO.FS.writeFile path svg
      IO.println s!"wrote {path}"
    else
      if svg != fig.toSvg then IO.eprintln s!"FAIL {name}: not deterministic"; failed := failed + 1
      let golden ← if ← path.pathExists then IO.FS.readFile path else pure ""
      if golden != svg then
        IO.eprintln s!"FAIL {name}: differs from {path} (`lake exe pilean-test --update` after \
          checking the change)"
        failed := failed + 1
      else IO.println s!"golden {path}: same"
    -- the PNG drawn from the same nodes
    let pngPath := path.withExtension "png"
    let png := (fig.toPng).getD ByteArray.empty
    if args == ["--update"] then
      IO.FS.writeBinFile pngPath png
      IO.println s!"wrote {pngPath}"
    else
      let golden ← if ← pngPath.pathExists then IO.FS.readBinFile pngPath else pure .empty
      if golden.data != png.data then
        IO.eprintln s!"FAIL {pngPath}: differs (`lake exe pilean-test --update` after checking \
          the change)"
        failed := failed + 1
      else IO.println s!"golden {pngPath}: same"
  for (name, fig) in Examples.planes ++ Diagrams.gallery ++ AlgebraDiagrams.gallery ++
      NumberDiagrams.gallery ++ ComplexDiagrams.gallery do
    let svg := fig.toSvg
    let pngName := (System.FilePath.mk name).withExtension "png" |>.toString
    let outs : Array (String × ByteArray) := #[(name, svg.toUTF8), (pngName, fig.toPng.getD .empty)]
    if svg != fig.toSvg then
      IO.eprintln s!"FAIL {name}: not deterministic"; failed := failed + 1
    for (file, bytes) in outs do
      let path : System.FilePath := "examples" / file
      if args == ["--update"] then
        IO.FS.writeBinFile path bytes
        IO.println s!"wrote {path}"
      else
        let golden ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
        if golden.data != bytes.data then
          IO.eprintln s!"FAIL {path}: differs (`lake exe pilean-test --update` after checking \
            the change)"
          failed := failed + 1
        else IO.println s!"golden {path}: same"
  -- the domain colouring, a raster picture
  let dcPath : System.FilePath := "examples" / "domain-colouring.png"
  let dcPng := (ComplexDiagrams.domainColouring.toImage.bind fun im => im.writePng.toOption).getD
    .empty
  if args == ["--update"] then
    IO.FS.writeBinFile dcPath dcPng
    IO.println s!"wrote {dcPath}"
  else
    let golden ← if ← dcPath.pathExists then IO.FS.readBinFile dcPath else pure .empty
    if golden.data != dcPng.data then
      IO.eprintln s!"FAIL {dcPath}: differs (`lake exe pilean-test --update` after checking the \
        change)"
      failed := failed + 1
    else IO.println s!"golden {dcPath}: same"
  for (stem, entry, st) in Examples.graphs do
    let svg := entry.svg st
    let outs : Array (String × ByteArray) :=
      #[(s!"{stem}.svg", svg.toUTF8), (s!"{stem}.png", entry.png st)]
    if svg != entry.svg st then
      IO.eprintln s!"FAIL {stem}: not deterministic"; failed := failed + 1
    for (file, bytes) in outs do
      let path : System.FilePath := "examples" / file
      if args == ["--update"] then
        IO.FS.writeBinFile path bytes
        IO.println s!"wrote {path}"
      else
        let golden ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
        if golden.data != bytes.data then
          IO.eprintln s!"FAIL {path}: differs (`lake exe pilean-test --update` after checking \
            the change)"
          failed := failed + 1
        else IO.println s!"golden {path}: same"
  for (name, a) in Examples.animations do
    let outs : Array (String × ByteArray) := #[(s!"{name}.svg", a.toSvg.toUTF8),
      (s!"{name}.png", a.toApng.toOption.getD .empty),
      (s!"{name}.gif", a.toGif.toOption.getD .empty),
      (s!"{name}-poster.png", a.posterPng.toOption.getD .empty)]
    for (file, bytes) in outs do
      let path : System.FilePath := "examples" / file
      if args == ["--update"] then
        IO.FS.writeBinFile path bytes
        IO.println s!"wrote {path}"
      else
        let golden ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
        if golden.data != bytes.data then
          IO.eprintln s!"FAIL {path}: differs (`lake exe pilean-test --update` after checking \
            the change)"
          failed := failed + 1
        else IO.println s!"golden {path}: same"
  let motionGoldens := MotionChecks.golden.map (fun (name, m) => (name, m.svg?)) ++
    MotionPanelsChecks.golden.map fun (name, P) => (name, P.svg?)
  for (name, out) in motionGoldens do
    let svg := match out with
      | .ok svg => svg
      | .error es => s!"refused: {es}"
    let path : System.FilePath := "examples" / s!"{name}.svg"
    if args == ["--update"] then
      IO.FS.writeFile path svg
      IO.println s!"wrote {path}"
    else
      let golden ← if ← path.pathExists then IO.FS.readFile path else pure ""
      if golden != svg then
        IO.eprintln s!"FAIL {path}: differs (`lake exe pilean-test --update` after checking the \
          change)"
        failed := failed + 1
      else IO.println s!"golden {path}: same"
  -- the contact sheets of the golden motions
  let sheets := MotionChecks.golden.map (fun (n, m) => (n, PILean.Trust.ToCheckedMotion.checked m))
    ++ MotionPanelsChecks.golden.map fun (n, P) => (n, PILean.Trust.ToCheckedMotion.checked P)
  for (name, c) in sheets do
    let outs : Array (String × ByteArray) :=
      #[(s!"{name}-keys.svg", c.sheetSvg.toUTF8), (s!"{name}-keys.png", c.sheet.toPng.getD .empty)]
    for (file, bytes) in outs do
      let path : System.FilePath := "examples" / file
      if args == ["--update"] then
        IO.FS.writeBinFile path bytes
        IO.println s!"wrote {path}"
      else
        let golden ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
        if golden.data != bytes.data then
          IO.eprintln s!"FAIL {path}: differs (`lake exe pilean-test --update` after checking \
            the change)"
          failed := failed + 1
        else IO.println s!"golden {path}: same"
  for (name, im) in Examples.rasters do
    let bytes := im.writePng.toOption.getD .empty
    let path : System.FilePath := "examples" / name
    if args == ["--update"] then
      IO.FS.writeBinFile path bytes
      IO.println s!"wrote {path}"
    else
      let golden ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
      if golden.data != bytes.data || (im.writePng.toOption.getD .empty).data != bytes.data then
        IO.eprintln s!"FAIL {path}: differs or is not deterministic (`lake exe pilean-test \
          --update` after checking the change)"
        failed := failed + 1
      else IO.println s!"golden {path}: same"
  return if failed == 0 then 0 else 1
