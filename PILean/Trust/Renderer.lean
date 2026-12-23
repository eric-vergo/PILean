/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Figure
import PILean.Trust.LeantexBuild
import PILean.Trust.Motion
import PILean.Trust.Provenance
import PILean.Trust.SceneFigure
import PILean.Trust.Sha256

/-!
# The identity of the renderer

`rendererId` names the code that turns a figure into bytes. It is the SHA-256 of the source text of
every PILean module that this module imports, directly or not. It also covers the Lean version that
the library is compiled with. The modules are these:

* the plots, plane figures, graphs and animations
* the motions of plane figures and their outputs
* the scenes and their web files
* the SVG writer, the rasterizer, the lettering and the text set by LeAnTeX (`PILean.Text.TeX`;
  the identity of LeAnTeX and of its fonts is also the engine's, `rendererWith`)
* the PNG, APNG, GIF and PDF writers
* the source records.

The texts are read when this module is compiled (`include_str`). Thus the identity changes with any
change to that code, comments included, and nobody has to remember to change it. Lake recompiles
this module whenever one of those files changes, because they are its imports.

## Main definitions

* `rendererSources`: the modules and their source text.
* `rendererInputs`: those, and the build's record of LeAnTeX (`PILean.Trust.leantexBuildText`:
  its revision and the SHA-256 of its sources, fonts and `.olean` files).
* `rendererInput`, `rendererId`: the hashed bytes and the identity.

## Implementation notes

The list of modules is written out here, because to find the imported modules while compiling needs
the `Lean` package at run time. The tests check that the list is exactly the modules that this file
imports, directly or not (they parse the `import` lines of the sources). They also check that each
text is the file's current content. The bytes hashed are these:

1. the header `PILean renderer 1` and a line feed
2. `Lean.versionString` and a line feed
3. for each module, in the order of its name, and then for the record of LeAnTeX
   (`rendererInputs`, under the name `leantex/BUILD`):
   * the name and a line feed
   * the length of the text in bytes and a line feed
   * the text.
-/

namespace PILean.Trust

/-- The `PILean` modules this module imports, directly or not, sorted by name, each with its
source text as it was when the library was compiled. -/
def rendererSources : Array (String × String) :=
  #[("PILean.Anim.Animation", include_str "../Anim/Animation.lean"),
    ("PILean.Anim.Apng", include_str "../Anim/Apng.lean"),
    ("PILean.Anim.Frames", include_str "../Anim/Frames.lean"),
    ("PILean.Anim.Gif", include_str "../Anim/Gif.lean"),
    ("PILean.Anim.Lzw", include_str "../Anim/Lzw.lean"),
    ("PILean.Anim.Quantize", include_str "../Anim/Quantize.lean"),
    ("PILean.Anim.Smil", include_str "../Anim/Smil.lean"),
    ("PILean.Anim.Timeline", include_str "../Anim/Timeline.lean"),
    ("PILean.Anim.TimelineProofs", include_str "../Anim/TimelineProofs.lean"),
    ("PILean.Canvas", include_str "../Canvas.lean"),
    ("PILean.CheckLevel", include_str "../CheckLevel.lean"),
    ("PILean.Color", include_str "../Color.lean"),
    ("PILean.Diagram.Basic", include_str "../Diagram/Basic.lean"),
    ("PILean.Exact", include_str "../Exact.lean"),
    ("PILean.Exact.Algebraic", include_str "../Exact/Algebraic.lean"),
    ("PILean.Exact.Plane", include_str "../Exact/Plane.lean"),
    ("PILean.Explorer", include_str "../Explorer.lean"),
    ("PILean.Geometry", include_str "../Geometry.lean"),
    ("PILean.Graph.Bundle", include_str "../Graph/Bundle.lean"),
    ("PILean.Graph.Channel", include_str "../Graph/Channel.lean"),
    ("PILean.Graph.Compound", include_str "../Graph/Compound.lean"),
    ("PILean.Graph.Coordinates", include_str "../Graph/Coordinates.lean"),
    ("PILean.Graph.Draw", include_str "../Graph/Draw.lean"),
    ("PILean.Graph.Layered", include_str "../Graph/Layered.lean"),
    ("PILean.Graph.Layering", include_str "../Graph/Layering.lean"),
    ("PILean.Graph.Layout", include_str "../Graph/Layout.lean"),
    ("PILean.Graph.Model", include_str "../Graph/Model.lean"),
    ("PILean.Graph.Nested", include_str "../Graph/Nested.lean"),
    ("PILean.Graph.Ordering", include_str "../Graph/Ordering.lean"),
    ("PILean.Graph.Route", include_str "../Graph/Route.lean"),
    ("PILean.Graph.Simplex", include_str "../Graph/Simplex.lean"),
    ("PILean.Image.Basic", include_str "../Image/Basic.lean"),
    ("PILean.Outline", include_str "../Outline.lean"),
    ("PILean.Path.Morph", include_str "../Path/Morph.lean"),
    ("PILean.Path.Tween", include_str "../Path/Tween.lean"),
    ("PILean.Pdf.Figures", include_str "../Pdf/Figures.lean"),
    ("PILean.Pdf.Object", include_str "../Pdf/Object.lean"),
    ("PILean.Pdf.Read", include_str "../Pdf/Read.lean"),
    ("PILean.Pdf.Write", include_str "../Pdf/Write.lean"),
    ("PILean.Picture", include_str "../Picture.lean"),
    ("PILean.Picture.Basic", include_str "../Picture/Basic.lean"),
    ("PILean.Picture.Boolean", include_str "../Picture/Boolean.lean"),
    ("PILean.Picture.Build", include_str "../Picture/Build.lean"),
    ("PILean.Picture.Curve", include_str "../Picture/Curve.lean"),
    ("PILean.Picture.Decorate", include_str "../Picture/Decorate.lean"),
    ("PILean.Picture.Faithful", include_str "../Picture/Faithful.lean"),
    ("PILean.Picture.Floating", include_str "../Picture/Floating.lean"),
    ("PILean.Picture.Geometry", include_str "../Picture/Geometry.lean"),
    ("PILean.Picture.Hiding", include_str "../Picture/Hiding.lean"),
    ("PILean.Picture.Intersect", include_str "../Picture/Intersect.lean"),
    ("PILean.Picture.Lawful", include_str "../Picture/Lawful.lean"),
    ("PILean.Picture.Length", include_str "../Picture/Length.lean"),
    ("PILean.Picture.Marks", include_str "../Picture/Marks.lean"),
    ("PILean.Picture.Meet", include_str "../Picture/Meet.lean"),
    ("PILean.Picture.Name", include_str "../Picture/Name.lean"),
    ("PILean.Picture.Page", include_str "../Picture/Page.lean"),
    ("PILean.Picture.Pattern", include_str "../Picture/Pattern.lean"),
    ("PILean.Picture.Place", include_str "../Picture/Place.lean"),
    ("PILean.Picture.Region", include_str "../Picture/Region.lean"),
    ("PILean.Picture.Render", include_str "../Picture/Render.lean"),
    ("PILean.Picture.Resolve", include_str "../Picture/Resolve.lean"),
    ("PILean.Picture.Scalar", include_str "../Picture/Scalar.lean"),
    ("PILean.Picture.Style", include_str "../Picture/Style.lean"),
    ("PILean.Picture.TeXParts", include_str "../Picture/TeXParts.lean"),
    ("PILean.Picture.Theme", include_str "../Picture/Theme.lean"),
    ("PILean.Picture.Tips", include_str "../Picture/Tips.lean"),
    ("PILean.Picture.Visibility", include_str "../Picture/Visibility.lean"),
    ("PILean.Plane", include_str "../Plane.lean"),
    ("PILean.Plane.Basic", include_str "../Plane/Basic.lean"),
    ("PILean.Plane.Check", include_str "../Plane/Check.lean"),
    ("PILean.Plane.Draw", include_str "../Plane/Draw.lean"),
    ("PILean.Plane.Frame", include_str "../Plane/Frame.lean"),
    ("PILean.Plane.Graph", include_str "../Plane/Graph.lean"),
    ("PILean.Plane.Motion", include_str "../Plane/Motion.lean"),
    ("PILean.Plane.MotionOutput", include_str "../Plane/MotionOutput.lean"),
    ("PILean.Plane.MotionPanels", include_str "../Plane/MotionPanels.lean"),
    ("PILean.Plane.MotionPlan", include_str "../Plane/MotionPlan.lean"),
    ("PILean.Plane.Render", include_str "../Plane/Render.lean"),
    ("PILean.Plot.Check", include_str "../Plot/Check.lean"),
    ("PILean.Plot.Figure", include_str "../Plot/Figure.lean"),
    ("PILean.Plot.Sample", include_str "../Plot/Sample.lean"),
    ("PILean.Plot.Scale", include_str "../Plot/Scale.lean"),
    ("PILean.Plot.Ticks", include_str "../Plot/Ticks.lean"),
    ("PILean.Png", include_str "../Png.lean"),
    ("PILean.Png.Checksum", include_str "../Png/Checksum.lean"),
    ("PILean.Png.Deflate", include_str "../Png/Deflate.lean"),
    ("PILean.Png.Inflate", include_str "../Png/Inflate.lean"),
    ("PILean.Png.Proofs", include_str "../Png/Proofs.lean"),
    ("PILean.Png.Read", include_str "../Png/Read.lean"),
    ("PILean.Png.Tables", include_str "../Png/Tables.lean"),
    ("PILean.Png.Types", include_str "../Png/Types.lean"),
    ("PILean.Png.Write", include_str "../Png/Write.lean"),
    ("PILean.Raster.Canvas", include_str "../Raster/Canvas.lean"),
    ("PILean.Raster.Coverage", include_str "../Raster/Coverage.lean"),
    ("PILean.Raster.DomainColouring", include_str "../Raster/DomainColouring.lean"),
    ("PILean.Raster.Draw", include_str "../Raster/Draw.lean"),
    ("PILean.Raster.SrgbTables", include_str "../Raster/SrgbTables.lean"),
    ("PILean.Raster.Stroke", include_str "../Raster/Stroke.lean"),
    ("PILean.Raster.SvgRender", include_str "../Raster/SvgRender.lean"),
    ("PILean.Scene.Basic", include_str "../Scene/Basic.lean"),
    ("PILean.Scene.Clip", include_str "../Scene/Clip.lean"),
    ("PILean.Scene.Drawn", include_str "../Scene/Drawn.lean"),
    ("PILean.Scene.Effect", include_str "../Scene/Effect.lean"),
    ("PILean.Scene.Near", include_str "../Scene/Near.lean"),
    ("PILean.Scene.Rate", include_str "../Scene/Rate.lean"),
    ("PILean.Scene.Semantics", include_str "../Scene/Semantics.lean"),
    ("PILean.Scene.Track", include_str "../Scene/Track.lean"),
    ("PILean.Scene.Web", include_str "../Scene/Web.lean"),
    ("PILean.Sort", include_str "../Sort.lean"),
    ("PILean.Style", include_str "../Style.lean"),
    ("PILean.Svg", include_str "../Svg.lean"),
    ("PILean.Text.Engine", include_str "../Text/Engine.lean"),
    ("PILean.Text.Lettering", include_str "../Text/Lettering.lean"),
    ("PILean.Text.LetteringArrows", include_str "../Text/LetteringArrows.lean"),
    ("PILean.Text.LetteringCompose", include_str "../Text/LetteringCompose.lean"),
    ("PILean.Text.LetteringGlyphs", include_str "../Text/LetteringGlyphs.lean"),
    ("PILean.Text.LetteringGreek", include_str "../Text/LetteringGreek.lean"),
    ("PILean.Text.LetteringLatin", include_str "../Text/LetteringLatin.lean"),
    ("PILean.Text.LetteringLower", include_str "../Text/LetteringLower.lean"),
    ("PILean.Text.LetteringMath", include_str "../Text/LetteringMath.lean"),
    ("PILean.Text.LetteringScripts", include_str "../Text/LetteringScripts.lean"),
    ("PILean.Text.LetteringSymbols", include_str "../Text/LetteringSymbols.lean"),
    ("PILean.Text.LetteringTypo", include_str "../Text/LetteringTypo.lean"),
    ("PILean.Text.TeX", include_str "../Text/TeX.lean"),
    ("PILean.Text.TeXOutline", include_str "../Text/TeXOutline.lean"),
    ("PILean.Trust.Figure", include_str "../Trust/Figure.lean"),
    ("PILean.Trust.LeantexBuild", include_str "../Trust/LeantexBuild.lean"),
    ("PILean.Trust.Motion", include_str "../Trust/Motion.lean"),
    ("PILean.Trust.Provenance", include_str "../Trust/Provenance.lean"),
    ("PILean.Trust.SceneFigure", include_str "../Trust/SceneFigure.lean"),
    ("PILean.Trust.Sha256", include_str "../Trust/Sha256.lean"),
    ("PILean.Version", include_str "../Version.lean")]

/-- The bytes `rendererId` is the SHA-256 of, for the given modules and texts and the Lean
version `toolchain` (see the module documentation). -/
def rendererInput (sources : Array (String × String))
    (toolchain : String := Lean.versionString) : ByteArray :=
  sources.foldl (init := ("PILean renderer 1\n" ++ toolchain ++ "\n").toUTF8) fun acc (m, t) =>
    acc ++ s!"{m}\n{t.utf8ByteSize}\n".toUTF8 ++ t.toUTF8

/-- The texts that `rendererId` covers: `rendererSources`, then the build's record of LeAnTeX
(`leantexBuildText`) under the name `leantex/BUILD`. Thus the identity changes with LeAnTeX's
revision, sources, fonts and `.olean` files too. -/
def rendererInputs : Array (String × String) :=
  rendererSources.push ("leantex/BUILD", leantexBuildText)

/-- The identity of the renderer: 64 lowercase hexadecimal digits (see the module
documentation). -/
def rendererId : String := Sha256.hex (Sha256.hash (rendererInput rendererInputs))

/-- The renderer of an output drawn with the text engine whose identity is `engine`
(`TextEngine.id`). It is `rendererId` for the built-in lettering (an empty identity). Otherwise it
is the SHA-256 of `rendererId`, a line feed and the engine's identity. Thus the fingerprint covers
the engine's code and data as well as PILean's. -/
def rendererWith (engine : String) : String :=
  if engine.isEmpty then rendererId
  else Sha256.hex (Sha256.hash (rendererId ++ "\n" ++ engine).toUTF8)

end PILean.Trust
