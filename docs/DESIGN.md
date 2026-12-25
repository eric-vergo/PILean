# PILean design

PILean is a drawing and animation library for mathematics, written in Lean only. Its base is an image
library in the role that Pillow has in Python: colors, paths, a vector canvas, a rasterizer, and
writers for SVG, PNG, PDF, GIF and video. On it are plots, graphs, a picture core with exact
coordinates and named elements, kinds of pictures for the fields of mathematics, and scenes, which are
animations as values. A traceability layer connects an image to the Lean that produced it. This note
gives the module layout, the public API in
outline, what is exact and what is floating point, and the open choices.

## Principles

1. **Pure Lean, `Init`, `Std` and LeAnTeX only.** The drawing library (`import PILean`) imports
   `Init`, `Std` and LeAnTeX (pure Lean, `Init` and `Std` only, at a fixed revision); the module
   of the attribute `@[figure]` and the build-time checks, `PILean.Trust.Attr`, imports `Lean`, as
   do the modules of the checks that it imports and the audit's modules, and is imported only by
   code that uses them. No FFI, no Mathlib. Text in images goes through an
   interface (`TextEngine`): LeAnTeX sets every text by default, and a built-in lettering is
   selectable ("Text in images").
2. **Values first.** An image, a figure, a drawing or a graph is a Lean value; output is a
   function of it. The same value gives the same bytes on every run (deterministic number
   formatting, stable ordering, no clocks or randomness), and on every machine as far as the
   floating-point steps agree ("Exact and floating point" says where the platform's library can
   differ in a last bit).
3. **Untrusted input everywhere.** Labels, data, fonts and images read from files are treated as
   hostile: escaped, bounded, checked; no panics, every loop bounded by its input.
4. **Craft.** Defaults that look deliberate without tuning: whole-pixel plot areas, hairlines on
   pixel centres, a restrained colour-blind-safe palette, typographic minus signs, consistent
   margins; visual variants are compared side by side before a default is fixed.

## Module layout

| Module | Contents | State |
|---|---|---|
| `PILean.Color` | `Rgba` (8-bit sRGB, straight alpha), `LinearRgba`, OKLab / OKLCH, gamut mapping, WCAG contrast, hex, `over`, `mixOk` | done |
| `PILean.Geometry` | `Point`, `Affine`, `Box` | done |
| `PILean.Outline` | `OutlineCmd`, `Outline`, shapes, circular arcs (`arc`, `arcTo`, `arcError`), `transform`, `flatten`, `bounds` | done |
| `PILean.Svg` | the SVG document model and writer | done |
| `PILean.Plot.Ticks`, `Scale`, `Sample`, `Figure`, `Check`, `Proofs` | nice ticks (multipliers proved ascending and inside their interval), linear and logarithmic scales with minor ticks, adaptive sampling of functions, the `Figure` model (panels, axes, series, legends, annotations) drawn on the canvas | done |
| `PILean.Raster` | anti-aliased scanline fill by area coverage in integers (non-zero and even-odd), clipping to rectangles and paths, the stroker (joins, caps, miter limit, dashes), gradients, compositing in linear light, group opacity, `Draw` (in the spirit of `ImageDraw`), Gaussian blur and drop shadows, SVG nodes drawn | done |
| `PILean.Image` | `Image` (mode, size, pixels in a `ByteArray`), `getpixel`, `putpixel`, crop, paste with a mask, alpha compositing, convert, flips and quarter turns, resize (nearest, bilinear, box, Lanczos) | done |
| `PILean.Pdf` (`Object`, `Write`, `Read`, `Check`, `Figures`) | vector PDF 1.7 of any picture (one page) and of the slides of a scene (one page each), written from the SVG nodes its PNG is drawn from (paths, fills, strokes, opacities, transparency groups, clips, shadings for gradients, text as outlines, raster images with soft masks); a bounded reader of objects, cross-reference tables and the information dictionary; a structural check of PDF files | done; see "PDF" below |
| `PILean.Png` | PNG writer and reader: CRC-32, Adler-32, DEFLATE (stored, fixed and dynamic Huffman; inflate with every bound checked), filters, `tEXt`/`iTXt`/`zTXt`, `sRGB`, `gAMA`, `pHYs` (written); the reader takes every colour type and depth and Adam7 (the writer does not interlace) | done |
| `PILean.Anim` | a `FrameSeq` (equally sized RGBA frames, a rational delay each, a loop count) and its codecs. APNG: writer (frame differencing to the changed rectangle, equal frames merged, delays as reduced fractions) and reader (composes `dispose_op` and `blend_op`, any PNG colour type, caps on size, frames and bytes). GIF89a: writer (LZW, one global palette by median cut or the exact colours, optional Floyd–Steinberg dithering, differencing with a transparent index, delays in centiseconds with exact cumulative time, loop extension) and reader (global and local tables, interlacing, disposal 0–3, transparency, caps) | done |
| `PILean.Video` (`Mov`, `MovRead`, `QtRle`, `QtRleRead`, `Animation`, `Bytes`) | video with exact frames: a QuickTime `.mov` writer for one video track (`FrameSeq.toMov`, `Animation.toMov`, and `Video.Writer`, which takes one frame at a time), with samples of the Animation codec (`rle `, run-length codes, frames stored as differences, 24-bit RGB or 32-bit ARGB), one PNG for each frame (`png `) or pixels with no compression (`raw `, 32-bit ARGB, widths that are multiples of 8); exact frame times (a time scale that makes every delay a whole number of ticks); a reader written from the format (`Video.readMov`, `Video.readMovFrames` for one frame at a time, `Video.readMovInfo`: atoms in any order, 64-bit sizes and offsets, chunks of several samples, caps on pixels, frames and bytes) | done; not yet tested in players |
| `PILean.Video.H264` (`Encode`, `Read`, `Color`, `Tables`, `Bits`), `PILean.Video` (`Mp4`, `Mp4Read`) | the player copy: an MP4 writer (`FrameSeq.toMp4`, `Animation.toMp4`, `Video.Mp4Writer`) of H.264 (High 4:4:4 Predictive, CAVLC, `I_PCM`, `Intra_16x16`, `Intra_4x4`, `P_Skip`, `P_L0_16x16` with whole-sample motion search) of Y′CbCr 4:4:4 of ITU-R BT.709 converted in integers, lossless in Y′CbCr and within 1 level of 255 in RGB (2 with the limited range); an MP4 reader and an H.264 decoder written from the standard (`Video.readMp4`, `readMp4Ycc`, `readMp4Frames`, `readMp4Info`) | done; decoded by Apple's framework and by ffmpeg, as measured; not yet tested in players |
| `PILean.Canvas`, `PILean.Style` | the vector canvas (`Shape`: paths with fills and strokes, text, groups with transforms, opacity and clips, metadata through `Shape.tagged` and `ShapeInfo`; gradients), written as SVG or drawn as PNG from the same SVG nodes; the `Style` record of every visual constant, `Style.light` and `Style.dark`, with the plane colours and sizes `PlaneStyle` | done |
| `PILean.Plane` (`Basic`, `Frame`, `Draw`, `Check`, `Render`, `Graph`, `Motion`, `MotionPlan`, `MotionOutput`) | plane figures: elements in world coordinates (`Geom`: points, lines, arcs, regions of disks, ticks, labels, …), looks by role (`Look`, `Tone`, named roles), items with metadata (`Item`), builders and modifiers; the frame (`Frame`, one scale, `y` up) fitted to the items' reaches (`Frame.fit`), clipping (`clipLine`); the figure (`Figure`) drawn on the canvas; layout checks and automatic label placement; outputs (sRGB images, outlined text, narrow renditions); graphs inside plane figures, step animations; motions through exact key frames (turns, slides, fades, morphs) written as SMIL and baked as frames | done; motions are build outputs (`PILean.Trust.Motion`) |
| `PILean.CheckLevel` | how strictly a figure's checks apply (`ignore`, `warn`, `fail`), shared by plots and plane figures | done |
| `PILean.Explorer` | families of frames for web pages (a parameter axis, steps with captions, or the values of a second parameter), figures as functions of one or two parameters over a grid (`Explorer.family`, `family₂`), caps on frames and bytes, their poster files and animations | done |
| `PILean.Exact.Plane`, `PILean.Exact.Algebraic`, `PILean.Exact.Spec` | exact points: rational balls (`RatBall`, `sqrtBall`), the classes `RealValue` and `PlanePoint` with their laws, instances for `Rat`, `Int` and their pairs, builders from exact points, theorems on where they are drawn; exact incidence with a disk; ℚ(√d), ℤ[ζ₅], exact square roots, constructions with certified enclosures; what an item of a figure is in exact terms (`IsPoint`, `IsDisk`, `IsSegment`, `IsRegion`), for specifications | done |
| `PILean.Exact.RealCyc` | the field of the regular polygons as numbers of a picture: `RealCyc m` (the rational combinations of the numbers `cos (2πk/m)`, as coefficients in the powers of `2 cos (2π/m)`), `PolygonField n`, `Picture.vertex`; the polynomial of the field computed from `m`, signs by halving an interval with a proved number of halvings, square roots by Gauss sums; proved against the real numbers in `with-mathlib/PILeanMathlib/RealCyc.lean` | done |
| `PILean.Picture` (`Scalar`, `Geometry`, `Name`, `TeXParts`, `Style`, `Basic`, `Build`, `Page`, `Meet`, `Length`, `Resolve`, `Marks`, `Boolean`, `Faithful`; `Curve`, `Intersect`, `Region`, `Theme`, `Place`, `Tips`, `Decorate`, `Pattern`, `Render`, `Floating`) | the general picture type: the authored picture `Picture K` over a field of numbers, its resolution (`Picture.plan`, `Picture.resolve`), its exact marks and read-backs, exact geometry, and the statements proved of every picture; and its drawing in floating point from the placed picture (`Picture.placed`, `Picture.drawing`, `Picture.toSvg`, `toPdf`, `toPng`): tips, decorations, patterns, shadings, Boolean operations on any outlines, themes (`docs/design/picture-core.md`) | done; LeAnTeX sets the text by default (`DrawOptions.engine`) |
| `PILean.Path` (`Morph`, `Tween`) | the shapes between two drawings: the matching of two outlines (`Morph.match?`), the tweens of two lists of shapes and of two formulas (`Morph.tweens`), and a drawing of which a part is written (`Morph.written`); floating point, always an illustration (`docs/design/scenes.md`, section 5) | done |
| `PILean.Scene` (`Rate`, `Basic`, `Clip`, `Near`, `Effect`, `Semantics`, `Number`, `Build`, `Proofs`; `Track`, `Drawn`, `Web`) | the scene model: a stage of named elements of a picture and a play of clips with exact rational times (acts on objects, tracked values, camera moves, a camera that follows an object, waits, pause points, groups in sequence, together and with lagged starts, repeats, reverses, speeds), rates by polynomials (exact) and by CSS curves (illustrations), and the denotation `Scene.at : Rat → Picture K` that every output reads; problems, the table of clips (exact or an illustration) and the standing of the picture at a time; insets with cameras of their own, trails of moving points, displayed numbers and effects; statements proved of every scene; and the web file, one animated SVG in light and dark with the pause points and stills for a page (`Scene.web`; `docs/design/scenes.md`); a scene is a figure of a site by `PILean.Trust.SceneFigure` | done; the slot of a clip for a key-frame motion (`Clip.motion`) is there, and nothing makes such a clip from a `Plane.Motion` yet |
| `PILean.Scene` (`Bake`, `Video`, `Slides`), `PILean.Raster.Redraw` | the files of a scene: GIF, animated PNG, PNG sequence, QuickTime movie, MP4 and slides (a PDF page or a numbered PNG still for each pause point), with a draw that redoes only what changed | done; see "Files of a scene" |
| `PILean.Panel` (`Basic`, `Number`, `Crowded`) | panels: figures with a name and an exact box, placed in rows, in columns and as insets, and joined by elements over them; the result is a `Picture K`, with the elements of a panel under its name; the places in a row and a column and the box of a list of elements are proved; a rational panel in a picture over another field; a check of the drawn ink of the panels (`docs/design/shared-canvas.md`) | done |
| `PILean.Panel.Diagram` | diagrams of every kind as panels: one element with a name for each mark; the shapes read back from the elements, the places of the marks and the names are proved | done; the renderers of the diagrams are kept beside it |
| `PILean.Panel` (`CommRoute`, `CommText`, `CommDiagram`, `CommProofs`, `CommGrid`) | commutative diagrams and quivers as panels of nodes and edges: marks of an arrow chosen apart (`CDStyle`), labels in gaps, true gaps where one arrow goes over another, corner marks, 2-cells; rows and columns that size themselves (`CDGrid`); proved: the named nodes are the objects at their positions, the edges are the arrows with their ends, both in order, and where the columns and rows are | done; the closed renderer of `CommDiagram` is kept beside it |
| `PILean.Panel.Graph` | a `Graph` as a panel of nodes and edges of the picture core: at given exact points (`g.at layout`), or with the layered layout and its routes as curves (`g.layered`, declared an illustration); the nodes, their points and the edges read back from the elements are proved to be those of the graph | done |
| `PILean.Panel.Plane` | the words of plane geometry as elements of a picture over any field: lines and rays cut at a box, the regions of two disks given by centers and radii, a tick across a line, a text beside a segment; the cut of a line is proved exact over the rationals (`docs/design/shared-canvas.md`) | done; `PILean.Plane.Exact` keeps its functions of the same names |
| `PILean.Panel.Drawn` | plots, plane figures, laid-out graphs and any other finished drawing (`Canvas.Drawn`) as panels in floating point, declared illustrations: a figure with one is never `linked`; the coordinates of the paths are proved to be the exact values of the numbers of the drawing | done |
| `PILean.Axes` (`Map`, `Basic`, `Series`, `Sample`, `Faithful`, `Proofs`) | plots in the picture core: axes with ticks, grid lines, a second vertical axis and a legend, series, a number line, and any element in the coordinates of data; the result is a `Panel K`; it is proved that the marks are where a scope with the map of the axes would put them, and that a polyline cut at the axes is inside them; sines and decades in rational arithmetic (`docs/design/shared-canvas.md`) | done |
| `PILean.Euclid` (`Line`, `Circle`, `Triangle`, `Conic`, `Draw`, `Field`, `Proofs`, `TriangleProofs`) | constructions of plane geometry over the field of a picture (`Geo.Line`, `Geo.Circ`, `Geo.Tri`, `Geo.Conic`): perpendiculars, bisectors, tangents, poles and polars, radical axes, inversion, the centers and the circles of a triangle, conics and loci; elements that draw them; marks of equal lengths, angles and arcs and of parallel lines that are problems of the picture when the data do not satisfy them; the properties of the constructions proved over every field with lawful operations | done |
| `PILean.CompGeom` (`Convex`, `Delaunay`, `Voronoi`, `Newton`, `Draw`) | computational geometry over the rationals: convex hulls, Minkowski sums, Delaunay triangulations, Voronoi cells, Newton polytopes and polygons, each with a decidable certificate and theorems that say what the certificate means | done; the algorithms are not proved correct for every input, a certificate is decided for each |
| `PILean.Hyperbolic` (`UHP`, `Disk`, `Modular`, `Proofs`) | the hyperbolic plane in the upper half-plane and in the disk: geodesics, bisectors, polygons, circles and horocycles as exact arcs, the maps between the models, translates of the modular domain over ℚ(√3), Farey neighbors; distances kept, points of geodesics and circles proved | done |
| `PILean.Algebra` (`Basic`, `Cartan`, `Dynkin`, `Coxeter`, `RootSystem`, `Weights`, `StringDiagram`, `IndexLattice`, `Subgroup`, `SpectralSequence`, `SpectralScene`) | objects of algebra and of category theory as elements of a picture (`Elem K`): Cartan matrices with their Dynkin diagrams, the finite, affine and twisted affine types, the marks of the null root; Coxeter matrices with their diagrams; the root systems of rank 2 with chambers, walls and fundamental weights, weight diagrams with multiplicities; string diagrams as typed composites with the wiring of the strands that are drawn; lattices with multiplicative degrees, all subgroups of a finite group and their classes; spectral sequences of cyclic groups with checked differentials, their pages, products and extensions, and a scene that steps through the pages | done; the data is exact and decidable, the layouts are illustrations; the formulas of Freudenthal and Weyl are compared with each other and with known values, not proved; an equation of string diagrams is not claimed, and regions have no color |
| `PILean.Logic` (`Basic`, `Table`, `RowOp`, `Derivation`, `Natural`, `SyntaxTree`, `Automaton`, `Sorting`, `Order`, `Venn`) | matrices, proofs and machines as elements of a picture (`Elem K`): matrices and tables with delimiters, blocks, labels and arrows between entries; eliminations whose matrices are computed from the row operations; derivations with rule bars and a checker that the user supplies, natural deduction for propositional logic; syntax trees; finite automata with silent transitions; sorting networks; the Hasse diagram of a relation on a list; Venn diagrams that shade the set of an expression | done; the data is exact and decidable, the layouts are illustrations; proved: row operations keep the solutions, a valid derivation is sound, the computed answer of an automaton is right, the principle of zeros and ones, and two expressions with the same regions are the same set |
| `PILean.Topology` (`Basic`, `Laurent`, `Link`, `KnotTable`, `Braid`, `Reidemeister`, `Surface`, `Polygon`, `Cobordism`, `Covering`, `Complex`) | objects of low-dimensional topology as elements of a picture (`Elem K`): link diagrams as strands with exact stops, over and under, their crossings with signs, linking numbers, Gauss code, Kauffman bracket and Jones polynomial; a table of the prime knots and of links with at most seven crossings; braid words with their diagrams and closures, torus knots; the Reidemeister moves; polygons with identified edges and their surfaces; closed surfaces and cobordisms as line drawings; coverings of a wedge of circles and of the circle; simplicial complexes with stars, links, skeletons and the barycentric subdivision | done; the data is exact and decidable, the shape of the curves is an illustration; the type of a knot of the table is compared by invariants in tests, not proved |
| `PILean.Diagram` (`Basic`, `Graph`, `Hasse`, `Young`, `Perm`, `Tree`, `SetSystem`, `Path`, `CommDiagram`, `Group`, `Quiver`) | diagrams of finite combinatorial objects and orders drawn from their data: exact marks tagged with the part they depict, read back by `Faithful` predicates with theorems for every kind, drawn as plane figures | done; faithfulness proved for every kind, see [`PROOFS.md`](PROOFS.md) |
| `PILean.Graph.Fixed` | graphs at given positions (page, world or exact), edges straight or bent around nodes | done |
| `PILean.Graph` (`Straight`, `Stress`, `Planar`) | exact places for graphs drawn with straight edges, in integer and rational arithmetic: the stress layout (`Graph.stressPlaces`) and the layout of a planar graph by barycentres (`Graph.planarPlaces?`); `Graph.NoCrossing`, decided by a list of faults (`Graph.straightCrossings`) that is proved empty exactly when there is no crossing | done; that each planar graph gets a drawing is tested, not proved |
| `PILean.Text` | `TextEngine` (exact boxes and errors of a typesetter, or measure, ascent and descent of an estimator; shapes, pieces, identity, whether its strings are plain text); `TextEngine.tex` (LeAnTeX, the default; `Text.TeX`, `Text.TeXFull`) and the built-in single-stroke lettering | done |
| `PILean.Anim.Animation` | an animation as a drawing over time, written as animated SVG (SMIL), APNG and GIF, with a poster frame | done |
| `PILean.Anim.Timeline`, `PILean.Anim.Smil`, `PILean.Anim.SmilEval` | timelines of looping motions through key frames (exact rational durations, cubic Bézier easing, the seam that closes the loop; tiling of the cycle proved) and SMIL animation elements on such a timeline, with an evaluator of SMIL timing for tests | done; used by the motions of plane figures |
| `PILean.Graph` | `Graph` (nodes, edges, clusters), the layered (Sugiyama) layout with spline, orthogonal or bundled edges (one entry and one exit port per node, tracks in channels, concentric corners), arrowheads, edge labels and clusters, circular and tree layouts, components laid out apart and packed, mirrored layouts, drawing on the canvas as SVG and PNG, and as SVG for a web page | done; layering proved, see below |
| `PILean.Trust` | done: a figure's standing (`linked`, `linked-floating`, `partial`, `conditional` or `illustration`, recorded in its files and the manifest, `--require-standing`); SHA-256 (`Sha256`, padding and digest size proved, FIPS and NIST vectors tested); source information (module, declaration, file, line, repository, commit, version, fingerprint) written into SVG, PNG, APNG, GIF and PDF and read back by a bounded reader, `lake exe pilean-info`, see [`TRUST.md`](TRUST.md). `@[figure]` and `figures%` (declaration, file, line, source hash), fingerprints of figure specifications (SHA-256), `lake exe pilean-build` (deterministic build with `manifest.json`, `--check`) and `lake exe pilean-verify`; `figure_links` links a figure to a theorem about it ([`PROOFS.md`](PROOFS.md)); motions as build outputs (`PILean.Trust.Motion`: the animated SVG, key stills, contact sheet, the manifest's `motion` kind) | done |

## Public API in Pillow's spirit

Pillow's module split and verbs are familiar, so PILean keeps them where they fit, in Lean
idiom (values instead of mutation; `IO` only at the edges):

```lean
-- Image (Pillow: Image.new, Image.open, im.save, im.crop, im.resize, im.paste)
def Image.new (mode : Mode) (width height : Nat) (fill : Rgba := ⟨0, 0, 0, 255⟩) : Image
def Image.readPng (bytes : ByteArray) (lim : Png.Limits := {}) : Except Png.PngError Image
def Image.writePng (im : Image) (md : Png.Metadata := {}) : Except Png.PngError ByteArray
def Image.crop (im : Image) (x0 y0 x1 y1 : Int) : Image
def Image.resize (im : Image) (w h : Nat) (filter : Filter := .box) : Image
def Image.paste (dst src : Image) (x y : Int) (mask : Option Image := none) : Image

-- ImageDraw (Pillow: draw.line, draw.rectangle); in the namespace PILean.Raster
def Draw.new (w h : Nat) (bg : Rgba := ⟨255, 255, 255, 255⟩) (space : Space := .linear) : Draw
def Draw.line (d : Draw) (pts : Array Point) (paint : Paint) (width : Float := 1)
    (cap : Cap := .butt) (join : Join := .miter) : Draw
def Draw.rectangle (d : Draw) (x0 y0 x1 y1 : Float) (fill : Option Paint := none)
    (outline : Option Paint := none) (width : Float := 1) : Draw
def Draw.toImage (d : Draw) (mode : Mode := .rgba) : Image

-- ImageColor (Pillow: ImageColor.getrgb)
def Rgba.ofHex? (s : String) : Option Rgba
```

What PILean takes from Pillow is the shape of the API and its documented behaviour (modes such as
`L`, `RGB`, `RGBA`; box coordinates; filter names); no Pillow code (`THIRD-PARTY.md`).

## Exact and floating point

- **Exact (integers, rationals):** pixel dimensions, image buffers and their indexing, PNG and
  DEFLATE (bit-exact by construction and by round-trip tests), CRC and Adler checksums,
  fingerprints, tick values (integer multiples of a step), the manifest. Data values that come
  from Lean (`Nat`, `Int`, `Rat`) stay exact until they are mapped to the page.
- **Integers in the rasteriser:** coordinates are rounded to 1/256 pixel and everything after
  that is integer arithmetic: the cells and their areas, the coverage, compositing (16 bits a
  channel, premultiplied, in linear light) and the sRGB conversions (two tables of integers,
  `PILean/Raster/SrgbTables.lean`, written by `tools/gen-srgb.py`). The coverage is exact area
  coverage for edges on that grid, except where two edges cross inside one pixel (the usual
  approximation of both fill rules).
- **Floating point (`Float`, IEEE double):** geometry, transforms, path flattening, the
  conversion of coordinates to the 1/256 grid, a gradient's parameter at a pixel, stroke
  offsets, the weights of the bilinear and Lanczos filters, scales. The basic operations
  (`+ − × ÷ √`) are correctly rounded by IEEE 754 and so the same everywhere; the trigonometric
  functions (round caps and joins, arcs, Lanczos) come from the platform's library and may differ
  in the last bit between platforms, which moves a point by far less than the 1/256 pixel it is
  rounded to. These parts are tested against published values and goldens, not proved; the
  stated limit of the trust layer is that a figure's *content* (which function, which data
  points, which edges) is proved, its *rendering* tested.
- **Output formatting:** every number written to SVG goes through one formatter with a fixed
  number of decimals and no exponent, so output is byte-stable.

## The rasteriser

`PILean.Raster` draws paths by area coverage (`Raster/Coverage.lean` has the method): every edge
is cut at the pixel grid into pieces that add their winding (*cover*) and the area left of them
to their cell; a sweep along each row gives each pixel's winding area, which the non-zero rule
clamps to one pixel and the even-odd rule folds. Work is bounded by the image and the edges
(rows outside the image are not visited, edges left of it become vertical, right of it are
dropped), and inputs with more than four million points are refused. Strokes are the union of
one rectangle per segment, joins (miter within the limit, else bevel; round as a sector) and caps
(round as half discs), all wound the same way so that their non-zero fill has no seams; dashes
cut the flattened path first. The canvas keeps premultiplied linear light at 16 bits a channel,
composites source over destination there, and converts to 8-bit sRGB with straight alpha at
the end (the pixel model: straight alpha in `Image`, premultiplied inside). A group is drawn on
a layer of its own and composited at its opacity.

`Svg.rasterize` draws PILean's SVG nodes with it, so one description of a picture gives both
files: a figure's PNG is drawn from the nodes its SVG is written from. Measured against macOS's
SVG renderer (`tools/compare-render.py`, `sips`), the gallery's PNGs differ by 0.01 to 0.05
levels on average when PILean mixes colours as that renderer does (in sRGB); in linear light,
PILean's default, anti-aliased edges and overlaps come out lighter or darker by design.

**The size of a PNG file.** The PNG of a plot, a plane figure, a diagram, a graph or a picture, and
the stills of an explorer, a motion or an animation, have `Canvas.pngScale` = 2 pixels to a pixel of
the SVG, so that they are sharp on a dense display; each writer takes another scale. The frames of a
film (an animated PNG, a GIF, a movie, a PNG sequence) and the stills of its slides have the size of
the film instead: `Animation.width`, or `BakeOptions.scale` pixels to a pixel of the canvas. The
texts of a figure are those of its SVG, magnified (`TextEngine.magnified`).

The size of an image is a whole number of pixels that holds the whole page (`Canvas.imageSize`), so
the last row and column can lie partly outside a page. The background covers them whole: a plot, a
plane figure and a graph are drawn on it, and a picture is drawn with the color of its page going on
past the right and the bottom side (`Drawing.imageShape`), which SVG and PDF do not have. A page
without a color stays clear. An image of more than `Canvas.maxImagePixels` pixels (64 million, half
a gigabyte while it is drawn) is not drawn.

Gradients interpolate in linear light. SVG interpolates in sRGB (its `color-interpolation`
attribute is not implemented for gradients by browsers), so PILean writes a gradient to SVG with
sixteen stops per segment sampled from its own interpolation (`gradientNode`), and both outputs
show the same colours (0.3 levels on average in the comparison).

**Blur and shadows** (`Raster/Blur.lean`). `Mask.blur` blurs a coverage mask by a Gaussian in two
separable passes over one kernel of integer weights that add up to exactly `2 ^ 16`; the weights
come from `exp (-i² / 2σ²)` evaluated with the basic operations only (`expNeg`, a series and
repeated squaring), so they are the same on every machine, and the passes are integer sums with
one rounding each. The kernel reaches `⌈3σ⌉` pixels each way; outside the mask counts as
transparent. Caps: `σ ≤ 256` and at most `4096 × 4096` pixels, and only the rows and columns the
kernel reaches from a covered pixel are visited. `Draw.dropShadow` moves a shape's coverage, blurs
it and paints it in a colour; the shape is drawn over it next. The tests compare the blur of a
straight edge with the Gaussian's cumulative distribution (within one level), keep a constant
layer exactly constant, and record the SHA-256 of a blurred disc. Pillow's `GaussianBlur`
approximates a Gaussian by three box blurs; PILean's is the sampled Gaussian itself.

The figure of a 2000 × 1200 function plot: drawing 244 ms, conversion to an 8-bit image 87 ms,
PNG encoding 689 ms (one core of an Apple M2 Ultra, under load; `lake exe pilean-test --bench`).
PNG encoding dominates (LZ77 matching and Huffman coding at level 6); drawing is dominated by the
full-image background and the canvas's 16-bit stores.

## Trust

Four parts:

1. **Source.** Every image records the Lean file and declaration that built it: SVG `<title>`,
   `<desc>` and `<metadata>` elements, a PNG `iTXt` chunk, a GIF comment (there is no `data-source`
   attribute); a site can show a "Source" link beside each image from the record or the manifest.
2. **Built by the build.** Images in a published site are produced only by the site build
   (`pilean-build`), never committed by hand; `manifest.json` and `pilean-verify` make a hand edit
   detectable, and `pilean-build --check` shows that committed files are what the build produces.
3. **Fingerprint.** A SHA-256 (pure Lean) of the figure specification's canonical encoding, of the
   source declaration's text and of where it is, written into the file and into the manifest; a
   checker re-renders and compares (`pilean-build --check`).
4. **Theorems** (see `docs/PROOFS.md` for the kinds of pictures and what is proved of each). For
   example, a series built with
   `Series.ofExact` or `Series.ofIntPoints`, a graph built with `Graph.ofRelation` and an
   `Animation` have theorems about the exact objects they are built from, and so have plane figures of
   exact points, the diagrams of finite objects, and pictures and scenes of the picture core. The
   plotted points are
   the exact samples of the function on a stated grid, or the data list, converted one by one;
   the layout has one route for each related pair; frame `i` is the drawing at `i / fps`. The
   statements are about exact numbers and lists and about the functions the code calls. The
   steps from there to pixels (the conversion to floating point, the scales, the rasteriser) are
   tested, not proved, and nothing is proved about a curve between two samples.

## Graph layout

`PILean.Graph` draws a `Graph` (labelled nodes, edges with optional labels, clusters) in layers
(`Graph.layout`, files `Graph/Layering`, `Nested`, `Simplex`, `Ordering`, `Compound`, `Coordinates`,
`Route`, `Layered`; with the components laid out apart and packed, `Graph.layoutPacked`,
`Graph/Pack`), or on a circle (`circularLayout`) or as a tree (`treeLayout`), and draws the
`Layout` on the vector canvas (`Graph/Draw`), so that the SVG and the PNG show the same picture.
Nothing in it depends on Mathlib or on any other library; it follows the published algorithms,
listed in the module docstrings.

**Phases and their bounds** (`V` nodes, `E` edges, `L` layers, `D` dummy nodes, the sum of the
spans of the edges, at most `E (L - 1)`; `C` clusters):

1. *Cycle removal*: the greedy feedback arc set heuristic of Eades, Lin and Smyth; edges against
   the resulting order are reversed for the layout and drawn in their own direction. At most
   `3V + 2` steps, `O(V + E)` plus a scan of the nodes each time no source or sink is left.
   Self-loops are set aside and drawn as small loops.
2. *Layers*: network simplex (Gansner, Koutsofios, North and Vo, 1993; `Graph/Simplex`) from the
   longest-path layering, towards the layers of least total edge span (the objective; it is
   reached when the search finishes within `layerWork`); two balancing passes; then
   `fixLayers`, which relaxes the edges sorted by the order of their source and so makes every
   edge point down whatever came before (proved). `O(E log V)` for the start, `O(V + E)` per
   exchange at worst. When an edge has a label the layers are doubled so that the label has a
   layer half-way along its edge. With `maxLayerWidth`, the nodes of a layer wider than that are
   split over rows put in between (`wrapLayers`: a row is filled until the next node would pass
   the limit, the nodes with more edges from above first); edges keep pointing down, the drawing
   gets narrower and taller, and the edges to the lower rows pass between the nodes of the upper
   ones.
   *With clusters* (`Graph/Nested`, the default; Gansner et al. rank clusters recursively, and
   Sander's compound graphs are layered the same way): the graph is layered from the inside out.
   At one level (the whole graph, or the inside of one cluster) the items are the nodes standing
   there directly and the clusters directly inside, each already layered and so many layers high;
   an edge between two items makes its target item begin below the whole of its source item
   (network simplex with the heights as the least lengths of the edges, cycles between items
   removed first). So every cluster keeps a block of layers to itself, two clusters that an edge
   joins lie one wholly above the other, and an edge between them leaves the one through its
   lower side and enters the other through its upper side.
3. *Crossing reduction*: long edges become chains of `D` dummy nodes; from a depth-first start
   order (and, up to 6000 nodes, a breadth-first and a bottom-up one, and more depth-first
   orders from a fixed pseudo-random sequence, `initialLayersSeeded`, keeping the best) at most
   `sweeps` (24) rounds of weighted-median sweeps down and up (Gansner et al.) each followed by
   transposition (adjacent swaps, at most eight passes; the first pass of an up round also swaps
   pairs of equal crossings, which moves the search off a plateau; pairs whose degrees multiply to
   more than 2500 are skipped), the order with the fewest crossings kept and the rounds stopped
   after four without improvement. Every such search ends with *sifting* (`siftFrom`, after
   Matuszewski, Schönfeld and Molitor, *Using sifting for k-layer straightline crossing
   minimization*, Graph Drawing 1999, LNCS 1731): in rounds over all layers, alternately down and
   up, each node of a layer, the nodes of most edges first, is taken out and put at the place
   among the others where its edges cross the fewest of theirs (one merge of two sorted position
   lists, `crossBothWays`, per pair of nodes, so `O(k² d)` for a layer of `k` nodes of mean degree
   `d`; on a tie the node stays as near as it can to where it stood), each round followed by
   transposition; at most 12 rounds, stopped after two without improvement, and skipped when the
   layers hold more than `siftPairLimit` (6 million) pairs of nodes in all. The extra starts have
   a bound on the work too: `extraStarts` makes as many (at most 24) as `extraStartWork` (600,000
   pairs of nodes of one layer, summed over the layers, per start) allows for the size of the
   layered graph, so a large graph gets none. Crossings are counted per round in `O(E log V)`
   with a Fenwick tree (the accumulator tree of Barth, Jünger and Mutzel). The seeded starts
   and the sifting are tested for what they promise (a permutation of every layer, never more
   crossings, the same result on every run), not proved. The starts are searched at the same
   time (tasks), and the first of the best results is kept, as if they had been searched one
   after the other: the result does not depend on the number of processors.
4. *Clusters* (`Graph/Compound`, after Sander's layout of compound graphs): a dummy node belongs
   to the innermost cluster around one of its edge's ends whose layers reach the dummy node's
   layer, else to the innermost cluster holding both ends; every cluster gets a left and a right
   border node in each layer of its span, joined from layer to layer by edges that count in the
   crossing count eight times (an edge crossing a cluster's side passes through the cluster); in
   every layer a cluster's nodes stand together between its borders, nested clusters inside
   their parent's block, sibling blocks in one order in every layer. In a sweep a free node keeps
   the side of every nested cluster that its middle neighbour in the layer before has there
   (`arrangeBlock`), and a cluster that begins in a layer is seated between the siblings that its
   edges from the layer before come between (`seatClusters`); the sweeps and transposition run
   under these rules from the same starts as phase 3 (without sifting). Where an edge would still
   pass through a cluster that holds neither of its ends (`strays`), the first three phases are
   run again with that cluster and the item the edge leads to kept one above the other, up to
   `clusterRounds` (12) times, and the attempt with the fewest such edges is kept: the edge then
   passes the cluster's lower or upper side instead. `O(C L)` border nodes.
5. *Coordinates*: Brandes and Köpf's four alignments with type 1 conflict marking, balanced; then
   `refine` (8) passes towards the median of the neighbours; then network simplex on the weighted
   horizontal length of the edges (Gansner et al., section 4.2: weight 1 for two real nodes, 2 for
   one dummy, 8 for two, and an edge of the least separation between neighbours in a layer),
   started from that result. All left borders of a cluster share one variable and all its right
   borders another, with an edge between them as long as the title and of weight 1: the sides of
   a cluster are straight, and so its box holds exactly its nodes. The leaving edge is found by
   partial pricing (the most negative of the next 32 candidates); the search has a bound on the
   work (`coordinateWork`, 90 million) and returns the best assignment so far when it is used up
   (a 3000-node graph finishes about 1800 exchanges). With `compact`, the width of every layer
   counts in the total too (an edge of that weight from the first to the last node of each
   layer): the drawing gets narrower and its edges more slanted.
6. *Edges* (`Graph/Route`, after section 5 of Gansner et al.): the room of an edge is a sequence
   of *gates*: at the lower edge of the layer it leaves, at the upper and lower edge of every
   layer it crosses and at the upper edge of the layer it enters, the stretch across the layer
   between its neighbours there (half of the free space towards a neighbouring dummy node, so
   that the edges of a bundle stay apart; up to a few pixels from a neighbouring box or cluster
   side); between two layers the room is free. The route is the shortest polyline through the
   gates (`tautRoute`, the funnel of Lee and Preparata; an edge with nothing in its way is one
   straight line), and the curve is the quadratic B-spline of that polyline (`roundedPieces`):
   a parabola around every bend from the middle of the part before it to the middle of the part
   after, so that the curve turns no more than the polyline and never the other way. Where a
   parabola would leave the room of its edge (the boxes and cluster sides beside it in a layer,
   the sides of the clusters that reach on between two layers) it is drawn closer to its bend,
   by halves, down to the corner itself (`fitPieces`). An edge never turns back across the
   layers. A gap grows, up to `sidewaysGap` (2.5) times, until its widest step is no flatter
   than `flattest` (12) to one; orthogonal routes (`Routing.orthogonal`) are horizontal and
   vertical segments with rounded corners on tracks of their own: in each gap between two
   layers, the horizontal runs going one way are taken in order and each gets the track after the
   highest one among the runs placed before it in that gap that it overlaps (within 6 pixels), so
   `k` runs in one gap and direction cost
   `k (k − 1) / 2` comparisons, a term that neither `layerWork` nor `coordinateWork` bounds
   (`lake test` lays out 5000 runs in one gap under its CPU bound). Ends are spread along the
   node's side in the order of the other ends; an arrowhead lies along the end of its curve, with
   Graphviz's proportion to the node; labels on plates of the page colour at the middle of the
   edge. Bundled routes (`Routing.bundled`) are the next section.

**Bundled routes** (`Routing.bundled`, `Graph/Channel`, `Graph/Bundle`; the look is
`LayeredOptions.bundle`, a `BundleStyle`; the spline routes stay the default). Edges drawn as
horizontal and vertical segments in bundles of parallel lanes, as cables are laid in a tray:

* *Ports.* Every node has one exit port, the middle of its lower side, and one entry port, the
  middle of its upper side (in the layers' frame; left to right and the mirrored directions
  follow). The edges that leave a node share one vertical stem from the exit port and leave it,
  each on its own track; the edges that enter a node join one stem, which ends in one arrowhead.
  An edge against the layers (cycle removal) and a self-loop keep to the ports: they leave
  downwards, turn up a *corridor* beside the source (room the layout keeps on the node's right,
  `laneGap` for each), run up the lanes of their dummy nodes, pass up a corridor beside the
  target and come down into its entry port.
* *Channels and tracks* (`placeRuns`, the channel routing of circuit layout with two-terminal
  nets). The band between two layers is a channel (one more above the first layer and below the
  last, used by the corridors). An edge that changes its position across the layers there does so
  on a horizontal run with a track of its own height. The *vertical constraints* of Hashimoto and
  Stevens: where an end whose vertical piece comes from above and one whose piece goes on below
  stand at one column (closer than `laneGap`), the first run lies above the second; they are kept
  through one hub per pair of such columns, linear in the runs. The *nesting* of the runs that turn
  the same way: of two overlapping runs going right (from `a` above to `b > a` below) the one with
  the larger `a`, then the larger `b`, lies above, and mirrored for runs going left; then they do
  not cross, where the other order crosses them twice, and two runs whose order changes across
  the channel cross once either way. *Doglegs* (Deutsch): when the constraints form a cycle (two
  runs that swap two columns), the first run in the nesting order that nothing above it waits for
  is split at a free column (at least `max laneGap trackGap` from every vertical piece of the
  channel, the nearest such to the middle of its run) into two parts on two tracks joined by a
  vertical jog; an edge that repeats a straight one is split so at once. The order: Kahn's
  algorithm, the next run being a ready one of the lowest rank in its direction's nesting order,
  the two directions in step. The tracks (`tracksInOrder`, the left-edge rule): each run in that
  order gets the track below the lowest earlier run it is in conflict with: the runs overlap (or
  come within `trackGap`) and do not *fork* from one stem (a run leaving a stem to the left and one
  leaving it to the right share a track, so the stem forks there), or one must lie above the
  other at a column.
* *Room.* The layout reserves the room the routes need: the dummy nodes of a bundled layout stand
  `laneGap` apart (in place of `edgeGap`), so the lanes of long edges beside each other are evenly
  spaced; a channel is `stemLength + radius` (at least `laneGap`) above its first track,
  `laneGap` per track, and as much and an arrowhead below its last; nothing is squeezed. A route
  keeps `clusterGap` (by default twice `laneGap`) from every cluster that holds neither of its
  ends: a lane and the corridors a node keeps on its right stand that far from
  the side of a cluster they stay outside, clusters side by side stand that far apart (so a route
  inside one keeps it from the other), and the first and last tracks of a channel keep as much
  from the clusters that end above it and begin below it. The tests check this on the hostile
  graphs at lane gaps from 3 to 40 (`PILeanTest/GraphBundles.lean`).
* *Lanes placed.* The coordinate phase keeps a long edge's dummy nodes in one column (the weights 1,
  2 and 8 of Gansner et al.), but in the place the crossing reduction gave them in each layer, and
  that place is often the end of the layer: the lane then runs round the outside of the drawing or
  of a cluster, a long way from both of its ends. Before the routes, `placeLanes` moves every
  chain's dummy nodes, long chains first, to places found by a shortest path over the chain's
  layers: in each layer the candidates are the free places (at least the separation of the
  coordinate phase from every node, dummy node and cluster side there, inside the cluster that holds
  the chain's block and no deeper) nearest the stretch between the ports of the edge's two ends,
  where a rectilinear route is no longer than the distance between its ends; a step between two
  layers costs its length across, `4 × laneGap` when it moves across at all (a run and two corners)
  and as much for every leg of another edge it crosses, and does not cross the side of a cluster
  that reaches over both layers unless the old step did. The new places are kept when they save more
  than `4 × laneGap`, cross no more legs of other edges and cross no more other edges twice than the
  old ones. Only the part of a layer within `64 × laneGap` of the ends' stretch and of the old place
  is looked at. Two such passes; a bound on the work (60 million steps: items of the layers, legs
  compared, candidates) stops them on a graph too large for it. Then jogs narrower than a lane are
  closed: a run of a chain's dummy nodes moves onto the line of its neighbour in the chain
  (`straightenLanes`), and a real node moves by less than a lane onto the line of one of its edges'
  next nodes (`alignPorts`), each when that closes a jog without opening another and its layer has
  room (at most three passes each, linear in the dummy nodes or the ends of the edges times the
  breadth of a layer). One column for the whole chain, the free one nearest its ends, was measured
  first: on the blueprint of 67 nodes with the site's style it took off 0.5 thousand of the 18
  thousand pixels by which the routes exceed the distances between their ends, where the shortest
  paths take off 3.5 thousand, because a column free in every layer of a long chain is rare.
* *Corners.* Corners of one turn whose centres can coincide (lanes `laneGap` apart turning onto
  tracks `laneGap` apart lie on one diagonal) form a bundle and are concentric quarter circles: the
  innermost of radius `radius`, the lane `k` places further out `radius + k × laneGap`. The rule
  that fits them: of a segment between two corners each takes at most its share in proportion to
  the radii they want, of a segment at a port at most its length less the stem (and the
  arrowhead); a bundle that does not fit keeps its corners concentric with a smaller innermost
  radius when one of at least zero is enough, and is scaled as a whole otherwise.

Work: the legs of the routes are the sum of the spans of the edges; placing the lanes costs, per
chain and pass, the breadth of each of its layers and, per step, the legs of other edges in that
channel times the logarithm of the candidates and the candidates squared (at most 13 a layer),
within its bound; a channel of `k` runs costs
`O(k²)` (the nesting order and the tracks compare runs pairwise; at most `k` doglegs, each `O(k)`
to find its column), up to `BundleStyle.maxRuns` (4000) runs; a channel with more gives each run
a track of its own in `O(k log k)`, without the constraints between them: the promises tested
below (no shared segment, lanes apart) do not hold for such a channel. `lake test` lays out
5000 bundled routes leaving one node, 20000 parallel edges and 10000 nodes with ten self-loops each
under CPU and memory bounds.

*Proved* (`Graph/Channel`, `Graph/Bundle`): two runs in conflict never share a track
(`tracksInOrder_ne`, for any symmetric conflict, and the conflict of `placeRuns` is symmetric:
`RunPart.conflicts_comm`; that this conflict covers every pair that must not share a track is
tested); every route, before its corners are rounded and its ends cut for stems and arrowheads, is a
walk of horizontal and vertical moves that starts at its source's exit port and ends at its target's
entry port (`routeWalk_head`, `routeWalk_last`, `routeWalk_axis`). *Tested*
(`PILeanTest/GraphBundles.lean`, on every measured graph and graph file but the two largest, on
hostile graphs: multi-edges, self-loops, cycles, a node with 200 edges in or out, a chain with
shortcuts, complete bipartite graphs, nested clusters, labels, an undirected graph; from the top
down, left to right, both mirrored and packed; each checker with a planted fault): every route
leaves at the exit port and enters at the entry port of the finished picture, its segments and the
straight pieces of its path are horizontal or vertical, no two edges share a piece of a segment
except the trunk of a port both use, no route passes within two pixels of a node it does not end at,
parallel segments of two edges are at least `laneGap` apart, no route comes nearer than `clusterGap`
to a cluster that holds neither of its ends, one arrowhead per entry port and none on an edge;
crossings at most a fiftieth above the spline routes'; no more edges through a foreign cluster than
the spline routes; in random channels two runs cross at most once, and not when their ends agree.
The style space is tested at its defaults on the corpus and, by an independent check, from lanes 3
to 12 apart, radii 0 to 20, stems 0 to 30 and track gaps 4 to 24 on hostile and 500 random graphs,
and the hostile graphs also with lanes 8 apart, radius 10, stems 14 and track gap 16. Two edges can
still cross more than once in all when the layers' order swaps them in one channel and back in
another (the measures count such pairs: up to 6 of 793 edges on the neighbourhood of 290 nodes; with
the site's style, 13 of 171 on blueprint 67 by chapter). Placing the lanes keeps a move only when
the chain then crosses no more other edges twice; a step of the ordering that removed them would
have to see the channels as the routes cross them, which the crossing reduction (two layers at a
time, edges as straight segments) does not.

*Measured* (`lake exe pilean-test --bundle-measures`, the default `BundleStyle`: lanes 6 pixels
apart, innermost radius 6, stems 10, runs on one track 12 apart; the routes measured as polylines
from port to port, the spline routes as flattened curves; `dot`'s numbers are the recorded ones of
`PILeanTest/graphs/dot-recorded.tsv`, its area without cluster boxes, PILean's with them; the
longest route, the length by which the routes exceed the rectilinear distances between their ends,
and the routes with a point outside the box around the nodes are the bundled routes'). The bundled
routes follow the spline routes' orders, and placing the lanes only removes crossings, so their
crossings are at most the spline routes' and up to 8 per cent fewer (and fewer than `dot`'s on the
graphs with clusters); they are about 1.3 to 1.7 times as long (a rectilinear route against a
straight or curved one), and the drawings take up to about a tenth more area, as the channels grow
with their tracks, except where one node has hundreds of edges: every edge has its own lane, so a
node with 400 neighbours in the layer below needs 200 tracks on each side of its stem (seven times
the spline drawing's area). Drawing the runs that leave one stem in one direction on one shared
track, which the edges leave one by one, would remove that cost, but the edges would then share
horizontal segments outside the stems, and keeping the channel's constraints for such a track needs
runs with several ends on it (the multi-terminal nets of channel routing), which `placeRuns` does
not place; there is no such mode.

| Graph | Crossings (spline / bundled / `dot`) | Edge length (spline / bundled / `dot`) | Longest route | Length beyond the ends' distance | Area, Mpx² (spline / bundled; `dot` without clusters) | Bends per edge | Jogs narrower than a lane | Pairs crossing twice | Routes outside the nodes' box |
|---|---|---|---|---|---|---|---|---|---|
| blueprint-a | 254 / 238 / 252 | 59712 / 85728 / 71977 | 2908 | 7500 | 2.93 / 3.29; 3.29 | 2.95 | 1 | 0 | 1 |
| blueprint-a-chapters | 264 / 250 / 310 | 76561 / 107325 / 84947 | 3634 | 9066 | 4.31 / 4.58; 3.77 | 3.41 | 2 | 0 | 2 |
| blueprint-67 | 296 / 280 / 279 | 99094 / 126757 / 108473 | 3580 | 13960 | 5.08 / 5.14; 5.39 | 3.2 | 2 | 0 | 6 |
| blueprint-67-chapters | 437 / 404 / 529 | 135787 / 175437 / 127946 | 3866 | 9318 | 7.97 / 7.97; 4.96 | 3.72 | 0 | 0 | 1 |
| blueprint-b | 85 / 85 / 80 | 35348 / 47111 / 31074 | 1671 | 676 | 2.9 / 2.72; 2.76 | 2.14 | 2 | 0 | 0 |
| own-imports | 221 / 220 / 213 | 96236 / 124412 / 108109 | 3098 | 10804 | 4.38 / 4.46; 5.48 | 3.01 | 8 | 0 | 2 |
| project-imports | 105 / 105 / 140 | 39959 / 57290 / 46426 | 1356 | 1504 | 2.77 / 2.94; 3.49 | 2.43 | 1 | 0 | 0 |
| code-site-c-modules | 185 / 184 / 163 | 66847 / 91566 / 66155 | 3474 | 9648 | 6.74 / 6.96; 6.96 | 2.81 | 0 | 0 | 0 |
| module-800 | 7594 / 7563 / 6190 | 966400 / 1315173 / 988805 | 9904 | 36654 | 40.73 / 46.75; 41.92 | 2.65 | 22 | 0 | 1 |
| dense-dag | 751 / 741 / 713 | 74916 / 125765 / 109216 | 1019 | 5288 | 2.4 / 2.51; 7.18 | 3.14 | 6 | 2 | 0 |
| sparse-dag | 249 / 249 / 270 | 54793 / 81071 / 50956 | 1672 | 300 | 5.26 / 5.84; 8.93 | 1.66 | 1 | 0 | 0 |
| neighbourhood-34 | 146 / 144 / 159 | 40869 / 56403 / 44034 | 2359 | 4706 | 1.78 / 1.98; 2.26 | 2.97 | 1 | 0 | 5 |
| neighbourhood-150 | 2892 / 2743 / 3776 | 748520 / 1000350 / 1064583 | 12931 | 67214 | 26.89 / 27.94; 27.08 | 3.91 | 10 | 1 | 5 |
| neighbourhood-290 | 6198 / 6192 / 7229 | 1197885 / 1702168 / 1534595 | 14194 | 90688 | 32.68 / 67.03; 26.80 | 3.38 | 2 | 6 | 0 |
| tree | 0 / 0 / 0 | 11418 / 15333 / 9468 | 1547 | 0 | 2.55 / 2.12; 2.12 | 1 | 0 | 0 | 0 |
| neighbourhood-star-401 | 0 / 0 / 0 | 10670338 / 11194781 / 10594068 | 54788 | 0 | 19.9 / 140.17; 12.84 | 2 | 0 | 0 | 0 |
| code-site-c-largest-module | 16 / 16 / 1003 | 10766097 / 11317539 / 10901646 | 54788 | 0 | 33.21 / 191.93; 13.22 | 1.97 | 0 | 0 | 0 |


Node boxes are whole even pixels from the label measured with the style's text engine (or, for a node with a `size`, that size made whole and even, for a caller that measures its labels itself), and each
layer is as tall as its tallest box; outlines are one pixel on pixel centres. The result of every
layout is a `Layout` of boxes and paths; the drawing is deterministic (every tie is decided by
node and edge numbers). `direction := .leftToRight` lays the layers out from left to right.

**Validity.** Edges to nodes that do not exist are dropped (`Graph.validEdges`); self-loops and
parallel edges are kept. A node belongs to the deepest cluster that lists it; a cluster's
`parent` must be listed before it. Two conditions on the finished geometry are stated as checks
that list every violation (`Graph/Check`): `clusterProblems` (every cluster box contains exactly
the nodes the cluster holds and no part of any other node's box; boxes of clusters nest when one
holds the other and are apart otherwise) and `clearanceProblems` (no edge comes within two pixels
of the box of a node it does not end at; an edge between nodes that a cluster does not hold does
not enter that cluster's box). The tests hold every measured graph to no violation of the first
and of the node part of the second, and the blueprint graphs with clusters to no edge entering a
cluster that holds neither of its ends; on the largest graph such edges are counted.

**Components packed** (`Graph/Pack`). `Graph.layoutPacked` lays every connected component out on
its own (`Graph.layout`'s phases) and packs the drawings into rows instead of one wide row of
layers. Two nodes are in one component when a valid edge joins them or when one top cluster holds
both (a cluster's box must stay whole, so its members and the clusters inside it form one
component; a graph whose one cluster holds every node is therefore one component). The drawings
are sorted by height, the tallest first (the first node first among equals), and put on shelves
from left to right, a new shelf starting when the next drawing would pass the width
`sqrt (aspect × area)` (the shelf algorithm *next fit decreasing height* of Coffman, Garey,
Johnson and Tarjan, *Performance bounds for level-oriented two-dimensional packing algorithms*,
SIAM Journal on Computing 9, 1980), `gap` apart; the work besides the layouts is `O(k log k)` for
`k` components. A graph of one component gets `Graph.layout`'s layout. Packing cannot make a
drawing narrower than its widest component: a node with 400 neighbours stands with them in one
layer. `Layout.mirror` turns a layout upside down or left to right (boxes, routes, arrowheads and
label plates keep their sizes), which is how layers that run from the bottom up or from right to
left are drawn: the layout of the opposite direction, mirrored.

**Output for a web page** (`Graph/Web`). `Layout.toWebSvg` writes a layout as one SVG element to be
put into a page and styled there: a `g` with class `node` for every node (with its `id`, classes,
a `title`, an optional `desc`, the outline as a `path` or an `ellipse`, and one `text` per line
of the label), a `g` with class `edge` for every edge (the curve and, for a directed edge, a
`path` with class `head`), a `g` with class `cluster` for every cluster, and the colours as plain
presentation attributes that a stylesheet overrides by class. The text is SVG text in the page's
font, so the caller sizes the nodes for it: `Graph.Node.size`, with `sansWidth` (the width of a
line in a sans-serif face of Helvetica's metrics) as the measure. The output carries no script,
link, style attribute or event handler and `Svg.isInert` accepts it; what the caller passes
(ids, classes, names, tooltips, lines, colours, attributes) is escaped as text or as an attribute
value. `isInert` refuses `javascript:` and `data:` inside an attribute value, so an `id` that
contains one makes the check fail, although the escaped text would do no harm; in text positions
(name, tooltip, lines) they are accepted. These functions are tested (`PILeanTest/GraphOrder.lean`),
not proved.

**Proved** (`PILean.Graph.Proofs`, axioms `propext`, `Classical.choice`, `Quot.sound` only):
`fixLayers_lt` (relaxing edges in an order in which no later edge ends where an earlier one
starts puts every target below its source, from any starting layers), `assignLayers_lt` and
`assignLayers_lt_input` (for the function the layout calls, which runs the network simplex,
balances, compacts the clusters and relaxes the result, every acyclic edge, and so every input
edge turned to point from the node that comes first, has `layer src < layer dst`, whatever the
earlier steps returned), `assignNested_lt` and `assignWide_lt` (the same for the layers of a graph
with clusters, layered from the inside out, and for the layers with their wide ones split into
rows), `compactGroups_size`, and `layout_edge_indices`, `layout_edges_nodup`,
`layout_edges_complete` (the routed edges are exactly the valid input edges, in order, each once,
by index). The cluster and clearance conditions and the properties of the routes (inside their
gates, shortest, the curve inside its zones, never back across the layers) are checked on every
measured graph and on random cases, each check with a planted fault that it must report
(`PILeanTest/GraphRoutes.lean`), not proved.

**Exact places** (`Graph/Straight`, `Graph/Stress`, `Graph/Planar`). These layouts give an
`Array (Rat × Rat)`, for `Graph.at` (`PILean.Panel.Graph`) or for `Graph.fixedLayoutExact`.

* `stressPlaces` lowers the stress `∑ (|pᵢ - pⱼ| - dᵢⱼ)² / dᵢⱼ²` by majorization (Gansner, Koren and
  North, *Graph drawing by stress majorization*, 2004), with `dᵢⱼ` the length of a shortest path. It
  starts on a circle, works in fixed-point integers, and gives multiples of `2 ^ -8`. The parts of a
  graph are laid out apart. A node that is nearer than `clearance` to another node, or to an edge
  that is not its own, is then moved in small steps to more room, without more crossings;
  `nearEdges` lists the nodes that stay near. It can have crossings.
* `planarPlaces?` embeds the graph by adding one path at a time to a face (Demoucron, Malgrange and
  Pertuiset, 1964), puts the longest face, or a given polygon, outside, and puts every other node at
  the barycentre of the nodes of its faces, by exact elimination over the rationals (after Tutte,
  *How to draw a graph*, 1963). Nodes that are nearer than `clearance` to another node or edge are
  then moved in small steps to more room, without a crossing. It gives the places only after the
  test for crossings.
* `barycentres?` is the plain drawing of Tutte for a given outer polygon.

*Proved*: `straightCrossings_eq_nil_iff` (the list of faults is empty exactly when the nodes are at
distinct points, no node is on an edge without it as an end, and two edges meet only at common
ends), so `NoCrossing` is decidable; `noCrossing_planarPlaces?`; `barycentres?_mean` (each node that
is not on the polygon is at the mean of its neighbors); the number of the places. *Tested, not
proved*: that a planar graph gets a drawing (all graphs with at most five nodes, and random ones),
and the stress of known graphs. `none` is not a proof that a graph is not planar.

**DOT in and out** (`Graph/Dot`): `layoutDot` reads the DOT a program would hand to
`dot -Tdot` (graphs and digraphs, node, edge and graph defaults, chains of edges, nested `cluster`
subgraphs, quoted IDs, comments; labels, shapes, colours, `rankdir`), lays the graph out and
writes laid out DOT in Graphviz's conventions (points, origin at the bottom left; the graph's
`bb`; each node's `pos`, `width`, `height`; each edge's `pos` as Bézier control points after the
arrowhead's `e,x,y`, and `lp`; each cluster's `bb` and `lp`), keeping the attributes it read. The
input is untrusted and bounded (`Dot.Limits`: bytes, nodes and edges, nesting, attributes per
item, string length); ports, HTML strings and subgraphs as edge ends are refused with a message.
`lake exe pilean-test --layout-dot FILE` runs it on a file.

**Measured** (`lake exe pilean-test --graph-quality [DIR]` for the built-in graphs and
`--graph-quality-files PILeanTest/graphs [DIR [packed]]` for the graph files; the measures are
computed from the finished layout: pairs of edges that cross, edges sharing a node not counted,
on the flattened curves; total edge length; the area of the box around nodes, clusters and edges;
violations of the two checks; time; and what the eye objects to: the mean turning of an edge (the
sum of the angles by which it changes direction, in degrees), its mean number of inflections
(changes from bending one way to bending the other, a bend counting from five degrees), the
length of the edges outside the box around the nodes, the least distance between an edge and a
node it does not end at, and the edges that turn back across the layers). With `DIR`, the same
graphs are written as DOT with PILean's node sizes and gaps and their clusters, and
`python3 -I tools/graph-compare.py DIR` compares with Graphviz's `dot` when it is installed. The
built-in graphs: this library's import graph and that of a project of 89 modules (names replaced
by ids), the dependency graphs of two blueprints (names removed, label lengths kept) without
clusters, by chapter and, for the first, by chapter and section, random module graphs of 800 and
3000 nodes, random dense and sparse acyclic graphs, a binary tree and a chain with shortcuts
(`PILeanTest/GraphQuality.lean`). The graph files (`PILeanTest/graphs/`, described in its
`README.md`; names removed, label lengths kept) are a code site of about 2,900 declarations in 85
modules (code site C), its modules and its largest module, and views of the neighbourhood of one
declaration of 34 to 401 nodes. Graphviz's numbers are the recorded ones in
`PILeanTest/graphs/dot-recorded.tsv` (Graphviz 16.1.0), so that `lake test` needs no `dot`: it
holds every graph but the two largest (the 3000-node module graph and code site C) to no cluster
violation, no edge passing a node or nearer than three pixels to one, no edge turning back across
the layers, crossings, edge length, turning and inflections within a ratio of the recorded ones (a
constant per graph, about 0.1 above the measured ratio), and, for the older graphs, to bounds
about a tenth above the values measured.

Measured with the machine's load average about 3 to 12 (PILean's runs under the higher load).
Ratios are PILean over `dot`; where two numbers stand in a cell they are PILean's and `dot`'s.
The area in the table is computed by `tools/graph-compare.py` for both programs in the same way,
as the box around the nodes and the edges' points: neither includes cluster boxes (`dot`'s plain
output has none, and the comparator reads only the nodes and edges of PILean's file). The area
that `lake test` holds PILean's drawings to (`PILeanTest/GraphQuality.lean`) includes them.
Times are one run each: PILean's layout alone (the starts of the crossing reduction on several
processors), and `dot` on the file (including its start).

| Graph | Nodes, edges | Time (ms) | Crossings | Edge length | Area | Turning of an edge (degrees) | Inflections of an edge | Nearest node to an edge (px) | Edges entering a foreign cluster |
|---|---|---|---|---|---|---|---|---|---|
| own imports | 92, 205 | 68 / 37 | 1.04 | 0.89 | 0.80 | 46 / 44.8 | 0.26 / 0.29 | 5 / 0.6 | – |
| project imports | 88, 173 | 40 / 30 | 0.75 | 0.86 | 0.79 | 23.5 / 25 | 0.12 / 0.2 | 4.1 / 0.9 | – |
| blueprint A | 58, 146 | 45 / 27 | 1.01 | 0.83 | 0.89 | 48.4 / 43.6 | 0.25 / 0.29 | 4.9 / 0.3 | – |
| blueprint A by chapter | 58, 146 | 196 / 63 | 0.85 | 0.90 | 1.11 | 75 / 52 | 0.59 / 0.53 | 5 / 0.2 | 0 |
| blueprint A by chapter and section | 58, 146 | 258 / 61 | 0.98 | 0.90 | 1.13 | 99.5 / 66.1 | 0.77 / 0.69 | 5 / 0.1 | 0 |
| blueprint B | 69, 111 | 18 / 20 | 1.06 | 1.14 | 1.05 | 15 / 18 | 0.07 / 0.03 | 5.7 / 1.2 | – |
| blueprint B by chapter | 69, 111 | 81 / 60 | 0.60 | 0.88 | 0.96 | 42.1 / 39.4 | 0.35 / 0.38 | 4.5 / 0.1 | 0 |
| module graph | 800, 1077 | 794 / 434 | 1.23 | 0.98 | 0.97 | 34.2 / 39.4 | 0.5 / 0.6 | 4.2 / 0.1 | – |
| module graph | 3000, 4019 | 6466 / 3193 | 0.85 | 0.80 | 1.48 | 67.3 / 59.2 | 0.99 / 1.05 | 3.5 / 0 | – |
| dense random | 120, 387 | 93 / 52 | 1.05 | 0.69 | 0.33 | 32.1 / 29.4 | 0.21 / 0.12 | 5 / 1.7 | – |
| sparse random | 300, 325 | 55 / 32 | 0.92 | 1.08 | 0.59 | 6 / 9.1 | 0.05 / 0.1 | 5.8 / 0.8 | – |
| tree | 127, 126 | 8 / 19 | – (0 / 0) | 1.21 | 1.20 | 0 / 0.1 | 0 / 0 | 27.2 / 24.6 | – |
| chain | 80, 99 | 8 / 19 | – (0 / 0) | 1.09 | 1.14 | 0 / 1.4 | 0 / 0 | 22 / 14 | – |
| code site C | 2866, 5516 | 25181 / 1590 | 0.48 | 1.04 | 5.53 | 111.5 / 108.7 | 1.06 / 1.37 | 3.5 / 0 | 13 |
| code site C, its modules | 85, 159 | 114 / 33 | 1.13 | 1.01 | 0.97 | 44.8 / 40.1 | 0.36 / 0.31 | 5.7 / 0.9 | – |
| code site C, its largest module | 561, 422 | 160 / 75 | 0.02 | 0.99 | 1.99 | 6 / 34.8 | 0 / 0.1 | 5.9 / 0 | 0 |
| neighbourhood, a node with 400 neighbours | 401, 400 | 26 / 32 | – (0 / 0) | 1.01 | 1.55 | 2.1 / 32.4 | 0 / 0.07 | 5.9 / 0.1 | – |
| neighbourhood of 290 nodes | 290, 793 | 1115 / 155 | 0.86 | 0.78 | 1.22 | 69 / 61.7 | 0.63 / 0.66 | 4.6 / 0 | – |
| neighbourhood of 150 nodes | 150, 468 | 651 / 145 | 0.77 | 0.70 | 0.99 | 87.4 / 83.5 | 0.75 / 0.98 | 4.5 / 0 | – |
| neighbourhood of 50 nodes | 50, 152 | 106 / 27 | 0.95 | 0.85 | 0.88 | 61.7 / 57 | 0.36 / 0.49 | 5.4 / 1.1 | – |
| neighbourhood of 46 nodes (1) | 46, 119 | 84 / 24 | 1.09 | 0.88 | 1.02 | 50.1 / 49.7 | 0.26 / 0.42 | 5.3 / 0.8 | – |
| neighbourhood of 46 nodes (2) | 46, 72 | 22 / 18 | 0.95 | 1.10 | 1.03 | 14.6 / 14 | 0.08 / 0.1 | 6 / 1.8 | – |
| neighbourhood of 34 nodes | 34, 93 | 52 / 23 | 0.92 | 0.93 | 0.79 | 52.5 / 43.4 | 0.29 / 0.26 | 4.6 / 1.3 | – |

No drawing has a cluster violation, an edge passing a node, or an edge that turns back across the
layers. Packed (`layoutPacked` against `dot` with `pack=true`): code site C has 0.38 times `dot`'s
crossings, 0.81 times its edge length and 1.56 times its area; its largest module is one
component (its one cluster holds every node), so packing changes nothing there.

What the table says. Without clusters the drawings have about as many crossings as `dot`'s (0.75
to 1.23 times), shorter edges on most graphs (0.69 to 1.14 times; the tree 1.21, because the ends
are spread along the node's side) and a smaller or similar area. An edge turns about as much as in
`dot`'s drawing (within a sixth on most graphs: 48 degrees against 44 on blueprint A, 15 against
18 on blueprint B) and changes the side it bends to less often on most. No edge comes nearer than
3.5 pixels to a node it does not end at, where `dot`'s edges touch or cross such nodes on most
graphs. With clusters, layered from the inside out, the blueprint graphs have fewer crossings and
shorter edges than `dot`'s (0.60 to 0.98 and 0.88 to 0.90 times) and no edge through a cluster it
does not end in, at the cost of more turning (75 and 100 degrees an edge against 52 and 66: an
edge goes round a cluster where `dot`'s goes through it) and of drawings that are about as tall
as wide where `dot`'s are wide strips. Code site C has half of `dot`'s crossings and edges 1.04
times as long; 13 times an edge still passes through a cluster that holds neither of its ends
after the twelve rounds (in `dot`'s drawing 896 of the 5,516 edges do, through 3,104 clusters in
all), and its drawing is five and a half times the area of `dot`'s, about 251,000 by 28,000
pixels against 325,000 by 4,000: most of its width is the room of the edges between the clusters.

PILean takes one to two times as long as `dot` on most graphs without clusters (45 ms against 27
on blueprint A, 0.8 s against 0.4 s on the 800-node module graph) and up to seven times on the
dense neighbourhoods (1.1 s against 0.16 s for 290 nodes), with the starts of the crossing
reduction on several processors; `LayeredOptions.starts` sets the number of extra starts. A
graph with clusters takes longer: the cluster rules make a sweep slower, and code site C takes
about 25 s for its twelve rounds (`clusterRounds`; one round is about 2 s, and `dot` takes 1.6 s
for a drawing with the edges through the clusters).

What would close the remaining gaps: an order of the sibling clusters found for the whole level at
once, so that fewer rounds are needed; sifting under the cluster rules; bundling the edges between
the same two clusters, which is what would make the drawing of a graph like code site C narrow;
and a cheaper network simplex exchange (the low/lim numbering of Gansner et al. for the cut
search) so that the coordinate phase can finish within the bound on larger graphs.

## Plots

A `Figure` is a value: a size, a title, a `Style`, and panels in a grid of `columns`; a panel has
two `Axis` values, `Series` and `Annotation`s. `Figure.draw` lays it out onto the canvas and both
outputs are written from that drawing.

* **Layout.** The title, then the legend (one row of swatches and labels, wrapped, when more than
  one series is labelled), then the grid. Gutters come from measured text: the widest tick label
  of any panel, the axis labels' line heights. Plot areas have whole-pixel edges; hairlines (grid,
  axes, ticks) sit on pixel centres. Shared axes give every panel one domain and keep tick labels
  on the outer panels; a row whose horizontal tick labels are hidden keeps no room for them, so
  the rows of plot areas are evenly spaced. The data keeps `Style.plotPadding` (8 px) from the
  frame at each end (not below a zero baseline of bars or areas), so curves and markers never
  touch it.
* **Scales.** Linear axes take 1-2-5 steps (`niceTicks`) with the target number of ticks scaled
  by the axis length, and minor ticks (five or four per step); logarithmic axes take decades,
  thinned when there are many, with 2–9 times each as minor ticks. A domain from data is widened
  to whole ticks; a given domain (or the interval of function series alone) is kept. With fewer than two powers
  of ten in a logarithmic domain, the steps apply to the values and the map stays logarithmic.
  Near the resolution limit, the endpoints replace unrepresentable intermediate ticks.
  The step sets the label precision. Close values can use full decimal labels above a million.
  A scientific label includes its power. When horizontal labels overlap or vertical labels
  exceed a quarter of the panel width, an axis with steps in data values can use differences
  from its first tick.
  Each such axis has a separate line below the plot with the axis name and signed offset.
  This requires shorter labels and room for the offset. The differences use integer units of
  the last decimal place to avoid rounding a small difference twice.
  The frame uses the text engine's widths to reserve space at the ends and omit labels that
  would overlap, while keeping the ticks and grid lines. The offsets belong to the drawing
  shared by the image exporters and animation frames.
* **Functions** are sampled for the picture (`sampleFunction`): 64 pieces halved while the
  midpoint is more than a quarter pixel off the chord or the piece is wider than 8 pixels, down to
  14 halvings, within 6000 evaluations; values far outside the visible range are clamped first,
  so poles do not draw refinement out of sight; a piece at full depth whose ends are more than two
  pixels apart is a jump and breaks the curve.
* **Awkward data.** Non-finite values break lines and are left out of extents; non-positive values
  have no position on a logarithmic axis; a panel without data shows its axes on `[0, 1]` and a
  note; constants get an interval around them; huge values are clamped in the output (and
  labelled with powers of ten); a function's automatic range leaves out extreme tails (2 % each side)
  when they are more than twelve times the central spread away.
* **Labelling checks** (`PILean.Plot.Check`). A panel whose axes have no label, or with several
  series that neither the legend nor direct labels name, is reported in the scheme of the plane
  checks (`Figure.checks`: `ignore`, `warn`, `fail`); a panel bare on purpose says so
  (`Panel.bare`). Every plot of the gallery and of the manual is labelled.
* **Style.** `Style` holds every visual constant; `Style.light` and `Style.dark`. The palette is
  Okabe and Ito's, ordered so that adjacent colours stay apart under colour-vision deficiencies;
  both palettes pass a palette validator's checks of lightness band, chroma, CVD and
  normal-vision separation of neighbours, on their surfaces. Text never takes a series colour.

The 2000 × 1200 function plot (`lake exe pilean-test --bench`, one core of an Apple M2 Ultra,
load average about 14): layout 3 ms, drawing 320 ms, conversion to an 8-bit image 98 ms, PNG
encoding 732 ms (159,548 bytes). PNG encoding dominates (LZ77 and Huffman at level 6), then the
rasteriser's full-image background and curve strokes.

## Plane figures

A `Plane.Figure` is a list of items, a page width (and optionally a height), a padding, a `Style`
and metadata. Items are in world coordinates (`y` up, angles counterclockwise in radians); the
frame maps them to the page with one scale for both axes, so circles stay round and angles true.

* **Fitting.** Every item has *reaches*: world points with the pixel extent of what is drawn at
  them (a marker's radius, half a stroke, an arrowhead, an angle mark's radius, a label's box).
  `Frame.fit` takes the largest scale at which every reach fits inside the padding across the
  page (bisection over the scale: when no label is wider than the page, the scales that fit form
  an interval from 0; extents wider than the page are first shrunk until they fit, so a label
  too wide for the page does not collapse the scale), centres the drawing, and makes the page as
  tall as the reaches need, in whole pixels. With `view`, a given world box is fitted instead. Lines
  and rays reach the two
  points that define them and are drawn to the edge of the page (Liang and Barsky's clipping).
* **Pixel sizes.** Stroke widths, marker radii, arrowheads, label sizes and offsets and angle
  marks are in pixels at every scale; only world lengths (radii of circles, disks, arcs) scale.
* **Labels** are attached to a point with a placement (centred, one of eight sides, or a
  direction) and an offset: the label's box stands `offset` pixels from the point, measured with
  the style's text engine, so a label follows its point and LaTeX labels (LeAnTeX, the default)
  are placed by their own measure.
* **Colours** are roles of `Style.plane`: the ink, three accents (Okabe and Ito's blue,
  vermilion and bluish green, adjusted per background), a faint construction colour and the
  opacity of tinted fills. The light and the dark values meet WCAG contrast on their backgrounds
  (ink 7:1, accents and faint 4.5:1; on a tinted fill, ink 7:1, accents 4.5:1, faint 3:1, mixed
  both in linear light and in sRGB), checked by the tests. A figure in `Style.dark` is the dark
  twin; Verso sites show the twin that matches the page (`pilean-verso-manual`'s `SiteOutputs`).
* **Metadata.** Every item (and the figure) can carry a title, a description, classes, an id and
  a Lean declaration (`Item.named`, `describedBy`, `withClass`, `withId`, `declRef`), written as
  SVG `title` and `desc` children and `class`, `id` and `data-lean-decl` attributes of a `g`
  (`Canvas.Shape.tagged`); images leave them out. Ids and classes are reduced to ASCII letters,
  digits, `_`, `-` and `.`.
* **Exact points** (`PILean.Exact.Plane`). A type with an instance of `Exact.PlanePoint` gives
  rational balls around the two coordinates of its values at any precision (`Exact.RealValue`
  for real numbers, such as radii); the figure converts the centres at 64 bits to `Float` at the
  last step. The core has no real numbers, so that a ball holds the value is declared by the
  instance; the laws that can be stated without them (radii between 0 and `2⁻ᵏ`) are the classes
  `LawfulRealValue` and `LawfulPlanePoint`. A representation that needs a context (a cyclotomic
  ring with its tables) gives the instance on a type that carries it. The tests have worked
  instances for Gaussian rationals, ℚ(√5) and ℤ[ζ₅] (integer coefficient arrays, compared by
  their normal form), whose balls are checked exactly by squaring rationals.
* **No made-up enclosures.** Ball arithmetic is exact rational arithmetic, so sums and products
  of enclosures are enclosures; an operation that is not defined on every number of its input's
  ball says so in its result: `RatBall.inv` and `RatBall.div` are `none` on a ball that holds 0
  (a fallback ball there is the alternative rejected: it is not an enclosure, and a construction
  built on it can report a point outside a disk it lies in). The constructions (`foot`,
  `circleCircle`, `lineCircle`) decide,
  from balls at 64 to 512 bits, that a divisor is at least some `m > 0` (`positiveBound?`) and at
  every working precision divide by the part of the divisor's ball above `m`
  (`RatBall.invAbove`), so a low precision gives a wide ball, never a wrong one; they decide the
  sign under a square root the same way, and answer what the balls do not decide with `none` or
  `Meeting.undecided` (tangency is decided only for data whose balls have radius 0, rationals and
  integers, where the deciding number is exactly 0). The square root is `√(max x 0)`, total.
  The flag from `refine` says whether the search reached its internal stopping threshold.
  `Enclosed.meetsPrecision k` tests the actual radii after rounding, including when the search
  exhausted its budget. It does not certify containment. Construct a point as
  `{ re := f, im := g : Enclosed }` and call `p.meetsPrecision k`. Omit a named
  `meetsPrecision := ...` argument. A third positional argument remains an advisory hint.
  A radius is taken as given, not through its square: a radius not decided to be positive is
  `Meeting.degenerate` (and `diskIncidence?` is `none`), so `-r` is never read as `r`; reading
  it as `|r|` was the alternative rejected, since a negative radius is a mistake in the data, not
  a circle. The order and equality of `QSqrt d` require `[QSqrt.NonSquare d]`: for a square `d`
  the pair `(a, b)` does not determine `a + b √d`, so comparing pairs would be wrong; computing
  the rational value for a square `d` was the alternative rejected, since a square `d` is
  ℚ written twice and only hides a mistake in the radicand.
* **Specifications that write out the items.** A figure's theorem states its item list
  literally (each item as the builders and modifiers that make it: data, colour, title, marker,
  recorded incidences, labels with their text, point and placement), so that the exact facts
  about the data (that `E` is on the left circle) are facts about the items that draw them, and
  a change to the item list (an item, a label, a role or a recorded incidence) breaks the build;
  the style's colour values, the width, the frame, the layout and the pixels are not pinned.
  `lake test` makes such changes to copies of the modules and requires each to fail in the
  specification (`PILeanTest/SpecMutations.lean`).
  Naming the items in the theorem with predicates such as `Plane.Exact.IsPoint` was the
  alternative rejected: the list itself was left to a definition `rfl` restated, so an item could
  be removed or a label moved without breaking any proof. The strict figure link (`figure_links`:
  the figure's constant occurs in the theorem) holds for each.
* **Regions, fills, markers, ticks.** The intersection, union and difference of two disks are
  regions bounded by exact circular arcs of their circles (`regionArcs`, `Outline.arcTo`); a shape's
  tint (colour, opacity) and outline are styled apart; markers are dots, rings, squares, diamonds
  or crosses on a halo; a tick crosses a line with a length in pixels, resolved at fitting.
* **One colour space for tints.** The image of a plane figure is composited in sRGB, as browsers
  composite an SVG's `fill-opacity`, so a tint (and a tint over a tint) has the same colour in
  the PNG and in the SVG shown by a browser. Plots and graphs keep the rasteriser's linear light.
  Animations and explorers made from plane figures (`Plane.animation`, `Plane.slider`,
  `Plane.stepper`) keep the figure's sRGB and its text as shapes (`Animation.srgb`,
  `Animation.textAsShapes`). The rule is tested by sampling the PNG inside a tint against
  the expected sRGB composite in both themes. Pre-blended opaque fills were the alternative; they
  would need the overlap regions of every pair of translucent shapes computed, and give the same
  colours.
* **Checks** (`PILean.Plane.Check`): overlapping labels, labels over lines or markers they do not
  name (a label is attached only to the marker at its point, so a label centred on a line is
  reported), things beyond the page, markers that read as one, points too near an element to be
  seen on it or off it unless they record their incidence relative to that element, colours of
  too little contrast against what they are drawn on (at their alpha; at a label's centre, a
  marker's, and along every stroke, over the page and the fills beneath), in both themes, numbers
  that are not finite, degenerate polygons, polylines and segments, circles, disks, arcs,
  sectors, regions and angle marks with a radius that is zero, negative or not finite (drawn as
  nothing), roles the style does not name, and colours the inline dark theme would restyle
  wrongly (also for plots). Direction controls and invisible characters in a label's text are
  dropped when it is drawn and measured (`labelText`); showing a visible mark for them was the
  alternative rejected, since the built-in lettering has no glyph for one and an SVG text label
  would still be reordered by the control. A recorded incidence names its element by title
  (`Item.named`) and is held to
  it: a point recorded on an element but drawn away from it, or on the wrong side of a region, is
  itself a problem, and a record against one element does not excuse a point from another. A
  figure's `checks` level makes builds warn or fail. Automatic placement (`auto`, and `across` a
  segment for a piece's label) takes the least offset and the first side that clears, 3 pixels
  from strokes and markers where it can, chosen twice (the second time in the frame the first
  placement gives).
* **Dark colours of inline pictures.** A page that shows a picture inline restyles it in its dark
  theme by its light colour values (`Style.darkColourPairs`). Classes on every drawn shape, keyed
  on its role, are the alternative rejected: they would change the drawing that the proofs
  describe and every file. The check `darkThemeClash` reports instead each element whose colour
  would come out other than its dark twin's: a fixed colour equal to a style colour, or roles
  that share a light colour with different dark ones; for plots, a fixed colour of a series, a
  bar group or a band equal to a style colour. Graphs are not put inline. The site check ties the
  page's theme rules to the pairs the manifest records for the file.
* **Text and small screens.** SVG text is drawn as shapes by default (`textAsShapes`), so every
  viewer shows the lettering the layout measured; `narrowWidth` renders the figure a second time
  at a narrower page with labels and markers at their full pixel size, for small screens. For
  mathematical labels the LeAnTeX engine is the one to use (`loadSans` sets formulas in New
  Computer Modern's sans-serif math font, Greek included); the built-in lettering is meant for
  plain words and numbers.
* **Explorers and inline pictures on web pages** (`pilean-verso`, `pilean-verso-manual`). An
  `Explorer`'s frames are put inline in the page (`:::figure_explorer`), as a single figure can be
  (`:::figure … (inline := true)`): elements with a title show it on hover, elements that name a
  declaration link to it in the site's link mode (`--figure-lean-links ideil|site|none`: `lean:`
  links for an editor, links into the built site, or none), and one picture serves both themes
  through attribute selectors keyed on its light colours (`Style.darkColourPairs`), in a `style`
  element a content policy must allow. Each inline picture names its file in the figures folder,
  and the example's site check compares the two against the manifest. A small script of the
  site, with no network, no `eval` and no `innerHTML`, shows one frame at a time and pans and
  zooms with cooperative gestures, as embedded maps do (the page keeps the wheel and one-finger
  swipes; Ctrl or ⌘ with the wheel, and two fingers, zoom the picture); without it every frame is
  shown in a grid. Alternatives rejected: the wheel always zooming (it traps the page's scrolling
  under every explorer), one finger panning (the same on touch screens), and a view box shared
  in pixels between frames of different sizes (it crops the smaller ones). The inline SVG of one
  figure is limited (`--figure-inline-limit`, 2,000,000 bytes by default), counted once over all
  the pages put inline for it. The example manual's explorers page (two explorers of 5 and 4
  frames and one inline figure with its narrow rendition, 11 pictures) is about 200 KB of HTML, of
  which 121 KB are the pictures: a plane frame of a few dozen elements is 10 to 14 KB of inline
  SVG, about 4 KB of it its theme rules. Frames share no definitions (plane figures have none to
  share).
* **Explorers as files.** Every frame of an `Explorer` is an output of its own (an SVG named
  `-frame-k`), so every picture a page shows inline is a file in the manifest with its
  fingerprint, the inline picture byte for byte the file before its source record; the poster's
  SVG, PNG and PDF come first.
* **Families over a grid.** `Explorer.family` and `Explorer.family₂` make an explorer of a figure
  as a function of one or two parameters (`ExplorerParam`: a name, values, a label): the frames
  are the function at the points of the grid, axis-major, computed when the explorer is built
  (`family₂_frames`, `mem_family₂_frames`), and the page only shows the frames it was given. The
  second parameter is the explorer's steps with a name (`Explorer.stepName`), which the page shows
  with a slider beside previous, play and next, so one structure serves step sequences, one
  parameter and two. An explorer over a family gets its standing from a theorem quantified over
  the grid (`∀ p ∈ grid, …`, a conjunct after the equation of the explorer) that names the
  explorer, as `figure_links` requires; the gallery's
  `cayleyExplorer` and `latticeExplorer` (`PILeanTest/Explorers.lean`) have such linked theorems, with
  bindings to `ZMod n` and `Submodule.span ℤ` in `pilean-mathlib`. Separate controls for each
  parameter, each with its own play button, were the alternative; one played parameter keeps the
  controls few and the motion legible. Caps: at most `Explorer.maxFrames` (400) frames and
  `Explorer.maxBytes` (8 MiB) of frames' SVG together, checked before the outputs are written;
  the Verso adapters' inline limit (`--figure-inline-limit`) applies on top. Every frame keeps the problems of its figure's checks, which a build
  reports frame by frame, or which stop the explorer when a frame's level is `fail`;
  `Explorer.toAnimation` gives every step the same number of frames (`Explorer.stepTiming`).
* **Arcs** (`Outline.arc`): at most a quarter turn per cubic, control points on the tangents at
  `(4/3) tan(δ/4) r`, radial error at most `r (2/27) sin⁶(δ/4) / cos²(δ/4)` (Goldapp 1991), at most
  `2.73 × 10⁻⁴ r`; the tests sample the curves against this bound.

## Combinatorial diagrams

`PILean.Diagram` draws a finite object from its data so that what is drawn can be read back and
compared with the object. The choices:

* **Exact marks with parts.** A `Diagram` is a list of `Mark`s: an exact shape (rational points)
  and the `Part` of the object it depicts. The kinds' predicates read the diagram back by parts
  (`Diagram.edges`, `cells`, …), never by position in floating point, so the theorems are about
  the same values the drawing is made from and decidable for any diagram, which is what the
  planted-fault tests use. The alternative, a theorem about the plane figure's items, would be
  about floating-point numbers that no theorem can pin.
* **Full lists, then mark by mark.** Each `Faithful` states the drawn parts as a list equal to a
  canonical list of the data's parts (all of them, in order, each once) and checks every mark
  against the layout. The canonical list has its own characterisation (`mem_edgePairs`,
  `mem_coverPairs`, `mem_cellList`, `mem_inversions`), so the reader of a theorem need not read
  the list's code.
* **Rendered as plane figures.** `Diagram.toPlane` makes one plane item per mark with the exact
  builders, so styles, themes, labels, layout checks and outputs are those of plane figures, and
  the renderer's identity covers `Diagram.Basic`. A dot that lies exactly on a circle of the
  diagram records it (an exact rational test), as the plane checks require.
* **Caps before work.** Each builder checks its cap on the data before any work that grows with it
  (`Diagram.capped` takes the diagram as a function of `Unit` so that it is not computed past the
  cap); beyond the cap the figure is a note. The theorems for `figure` take the cap as a
  hypothesis; `draw` has none.
* **Layouts.** The circle uses rational points exactly on the circle (the rational
  parametrisation at a rounded tangent, turned by exact quarter turns), near the equal angles; the
  Hasse layout layers by height, the lowest at the bottom, ordering each layer by one sweep of mean
  positions; trees use the tidy algorithm of Reingold and Tilford (contours, separation 1, parents
  centred), chosen over Buchheim's linear-time variant because the work is bounded by the cap and
  the simpler algorithm is easier to state; a Venn diagram uses fixed circles and fixed places per
  region whose membership is decided once by the kernel (`slots_correct`), so that the statement
  about every element follows without arithmetic at drawing time.
* **The Mathlib side.** The core holds the kinds over plain data and no Mathlib; `pilean-mathlib`
  gives each kind a function from Mathlib's object and a theorem in Mathlib's terms. The program that
  draws its figures contains no code of Mathlib: a figure is in a module without Mathlib, or the
  program reads the compiled module at run time.
* **Every mark by class.** The kinds of algebra (commutative diagrams, Cayley tables, quivers)
  state `Faithful` as one list per class of part (`Diagram.marksWhere`) equal to the builder's,
  and no mark of another part; so a tip, a hook, a colour or a label the data does not call for
  is refused without a predicate per shape. A colour role is compared where it means something
  (an element's colour in a table, a generator's in a Cayley graph, a marked vertex), never its
  RGB value.
* **Arrows.** An arrow's body is a `Shape.path` of exact points cut where it meets the boxes of
  its objects' labels (estimated from their lengths, in units of the grid); straight arrows are
  cut exactly, bent ones and loops are Bézier curves sampled at exact rational parameters.
  Parallel straight arrows stand `1/8` apart, the first leftmost. The tips are the plane figures'
  arrowheads on the last piece of the body, so they follow its direction.
* **Commutation is about the object.** A picture of a diagram makes no claim by itself; the claims
  are data (`paths`), decided for maps between finite sets in the core and stated for morphisms of
  a category in `pilean-mathlib`, where the realisation carries the morphisms with their types so
  that no cast is needed beyond the identity of an object to itself.
* **Plots of sequences.** A plot is a diagram, not a `Plot.Figure`: its points are exact marks
  tagged `datum k n`, so that the theorem says which values are drawn and where. The axes stand a
  tenth of a unit outside the lowest value and the first tick, so that no point lies on an axis
  (the alternative, axes through the origin, puts points of value `0` on the line, where the
  plane checks rightly cannot tell incidence from nearness); the index axis starts at the multiple
  of its tick step at or below `lo`, so the ticks fall on round indices. The points' radius is
  `135 / count` pixels between `1` and `3`, so that, up to 140 indices, consecutive indices keep a
  gap of more than half a point's width between them at the page width (with `180 / count` the points of a run of
  equal values touched). The plane checks require markers of a geometric figure to keep a ring and a gap
  apart; a plot of a hundred points cannot, and its abscissae already tell the indices apart, so
  `plotProblems` accepts two points of a plot whose discs do not overlap, and a point near a
  comparison curve (a point is read against the axes, not the curve). Everything else of the
  checks applies.
* **Grids and lattices.** A grid's marked cells are tinted when they carry text and filled opaque
  when they do not (an Ulam spiral), the filled ones a twelfth of a unit inside their square and
  the tinted ones a sixteenth, so that marked neighbours stand apart and no stroke lies on a
  fill. A grid can ring one cell, inside it (the Ulam spiral rings `1`, its start) and write a legend below
  its cells: a sample of the marked fill and what it means (the sieve: a prime; the table of
  residues: a nonzero square mod `p`); both are decorations its `Faithful` accounts for. A lattice's coefficients are bounded
  from the window by Cramer's rule, rounded up; the core proves that the dots are the candidates
  in the window, and `pilean-mathlib` that the bound covers every lattice point of the window
  (inequalities over ℚ are Mathlib's). Points on the axes record that they are on them
  (`axesThrough`, an exact rational test), as points on circles do.
* **Zeros and poles** (`RationalPlot`, `Diagram/ZeroPole.lean`). The numerator and the
  denominator are lists of rational coefficients and the zeros and poles are supplied as Gaussian
  rationals with their multiplicities; the core decides, in exact Gaussian rational arithmetic,
  that each supplied point is a root of exactly its multiplicity (the derivatives of lower orders
  vanish there, that of its order does not) and that the multiplicities add up to the degrees,
  and `pilean-mathlib` turns these into `Polynomial.rootMultiplicity` and "every complex root is
  marked" by the count of roots (`card_roots'`). Finding the roots was the alternative rejected:
  roots of degree five and more are not expressible, and an approximate root is not a mark a
  theorem can name; a supplied root is checked instead. Zeros are open circles in accent 0, poles
  crosses in accent 1, a multiplicity above 1 written beside its point, the function's name
  drawn as the title above the window.
* **Domain colouring** (`DomainColouring`, `Raster/DomainColouring.lean`) is a raster picture of a
  `Float` function, hue from the argument (OKLCH, so equal angles are equal steps of hue) and
  bands of lightness from `log₂ |f|`. It has no theorem and is marked `@[figure illustration]`,
  which its files, the manifest and the pages say; its outputs are a PNG and a PDF that embeds it
  (an SVG would have to embed a raster image, which the inert check refuses, or draw a rectangle
  per pixel).
* **Values computed or proved.** The figures of number theory compute with plain functions, and
  `pilean-mathlib` proves each equal to Mathlib's function for every argument, so the theorems
  stay quick to check; what the kernel evaluates is finite and small (the caps, the layouts, the
  Ulam spiral's positions in linear time by a bit mask, and the factor witnesses of the Gaussian
  integers of the window that are not prime). Kernel-evaluated loops are written by structural
  recursion (`spiralFrom`), since the kernel cannot unfold `while`.
* **Standing.** A figure's standing is computed where the table of figures is elaborated, from
  the links that `figure_links` and `figure_links_weak` recorded (two extensions, so that
  `#assert_figures_pinned` walks the first only). Each link is classified there (`linkClass`):
  `linked`, `partial` or `conditional`, by what the check finds, never by the command the author
  chose; `figure_links` only refuses what is not `linked`. One weaker command, not one per weaker
  class, keeps the author from choosing a label: a theorem the author takes for partial but that
  has a hypothesis behind a definition is `conditional`. A figure keeps the strongest class and
  its theorems only, so a page shows one label. Three labels replace two so that no label says
  less or more than the check found: a statement with nothing in front of it is not "under
  hypotheses", and one with a hypothesis is not a "partial statement". A figure whose picture can
  differ from its value gets no link at all, since no label would be true of the picture. The
  standing is carried on every `Output` so that the positional constructors of `FigureEntry` and
  `SourceData` that the Verso adapters use stay as they are.
* **Pictures.** A picture's theorem can state its whole value, but not where the renderer puts a
  part that it places in floating point; and its style can hide a mark or add one. Both are data
  of the value, so the kernel decides them where the standing is computed (`Picture.inexact`,
  `Picture.hidden`), never compiled code, and with no instance of the author's: a picture whose
  floating parts the kernel does not rule out is `linked-floating`, and one whose hiding features
  it does not rule out has no `linked` theorem. Where the typesetter decides the place of ink, the
  build checks the drawing of a figure of a trusted standing (`Drawing.inkProblems`), and every
  picture of a trusted standing is drawn to check that each mark is seen (`Picture.visibility`,
  compiled code that the audit runs again with its own renderer). The fifth word puts its qualifier in the word itself, because the readers of records
  ignore keys that they do not know: `linked-floating` beside a key `floating=yes` would read as
  `linked` to an older reader, and the new formats make older readers refuse such a record.
* **Formats.** The standing `linked-floating` needs the present record and manifest format
  (`pilean-record-6`, `pilean-manifest-9`); the format before them (`pilean-record-5`,
  `pilean-manifest-8`) brought the standing `partial`, the trusted libraries with their Lake
  packages and the checker's identity: the earlier formats' `conditional` covered both weaker classes, their
  `linked` allowed a value that is only the name of another definition, and they did not name the
  libraries that PILean trusted or the checker. A reader takes their theorem standings as
  `unchecked`, a fourth word that only readers give, so that an old file is never shown with a
  label whose check did not run.
* **The trust boundary.** A label stands beside a picture, so the code that draws the picture is
  part of what it claims. The first rule trusted every module outside the figure's root, so a
  helper in a second root of the author's own package, or an instance of the site, counted as
  library code. Now only Lean's own libraries, PILean's library and LeAnTeX (PILean's typesetter,
  at the revision of the build's record of it) are trusted, decided by the Lake package recorded
  in each `.olean` file and the folder that holds it, plus roots that a link names. The page names those
  roots, so the reader sees what PILean did not check. Names alone cannot decide trust, since any
  package can name a module `PILean.X`.

## PDF

`PILean.Pdf` writes a picture as a one-page PDF 1.7 file for papers, and the slides of a scene as
a file of one page each (`Pdf.ofSheets`; see "Files of a scene") (`Plot.Figure.toPdf`,
`Plane.Figure.toPdf`, `Graph.toPdf`, `ExplorerFrame.toPdf`, `Animation.posterPdf`,
`Image.toPdf`). The choices:

* **From the PNG's nodes.** The page is written from the SVG nodes the PNG is rasterised from
  (text as shapes from the style's text engine), read by the rasteriser's own readers of SVG
  (`Raster.shapeOf`, `Style.apply`, `clipPaths`, `gradients`), so the PDF and the PNG cannot
  disagree about what is drawn, and the specification and fingerprint of the PNG cover the PDF.
  A writer from the canvas's `Shape` directly was the alternative; it would be a third reading of
  the drawing beside the SVG writer and the rasteriser.
* **Page size.** One CSS pixel (`1/96` inch) is `0.75` points (`1/72` inch): a picture of
  `w × h` pixels is a page of `0.75 w × 0.75 h` points, and the content keeps the pixel
  coordinates under `0.75 0 0 -0.75 0 H cm`.
* **Text as outlines, no fonts.** Text reaches the PDF as the text engine's outlines, as it
  reaches the PNG, so the file embeds no font and every viewer shows the letters the layout
  measured. Text cannot be selected or searched; embedding the lettering or LeAnTeX's fonts as
  Type 3 or TrueType fonts was the alternative and is not built.
* **Opacity.** `fill-opacity` and `stroke-opacity` are `ExtGState` alpha constants. A group's
  `opacity` is a transparency group (a form XObject drawn at that alpha), as SVG composites it; a
  group that holds one shape painted once (a fill or a stroke) takes the opacity into the shape's
  alpha instead, which composites the same and needs no form.
* **Gradients** are axial and radial shadings painted inside the shape as a clip (`sh`), with a
  stitching function through the stops PILean writes into the SVG (sampled from its linear-light
  interpolation), extended at both ends as SVG pads; a gradient whose stops have different
  opacities is drawn at their mean opacity (a soft mask is not built).
* **Colour.** `DeviceRGB` with the file's 8-bit sRGB values; no ICC profile, so a viewer treats
  them as its device's RGB (on most screens and printers, sRGB). PDF viewers composite in that
  space, as browsers composite SVG; a plot's PNG composites in linear light, so its anti-aliased
  edges differ by a level or two.
* **Deterministic bytes.** The objects in a fixed order, numbers through `fmtNum`, content streams
  compressed by PILean's DEFLATE, no date, and a document ID from the SHA-256 of the body.
* **The source record** is the document information dictionary, added by an incremental update
  (`Trust.withSourcePdf`), so the writer stays unchanged and the reader of `pilean-info` follows
  one trailer to one dictionary. XMP metadata was the alternative: a stream of XML that the reader
  would have to parse, for no field the information dictionary cannot hold.
* **Checked.** `Pdf.check` reads a file through (cross-reference offsets, every object, stream
  lengths, the page tree, every operator of every content stream and the resources it names) and
  `pilean-build` refuses a PDF that fails it; `lake test` runs it on every gallery PDF with planted
  faults, and runs it and the source reader on 1100 mutated files and on hostile files under
  memory and time bounds (`PILeanTest/Bounds.lean`). `tools/pdf-compare.py` renders the gallery's
  PDFs with Ghostscript and Quick Look and compares them with the PNGs.

Across the gallery a PDF is 0.17 to 0.95 times the size of the picture's SVG (the median about a
third; the content streams are compressed, while the outlines of text make them longer than an
SVG with `<text>`), at most about 49 KB; the function plot of 640 × 400 pixels is 6 KB. The reader and the check are bounded (`Pdf.Limits`: 64 MiB of
input, nesting 32, strings of 64 KiB, dictionaries of 4096 keys, a million cross-reference
entries, 32 sections; content streams decode to at most 256 MiB, measured before they are
allocated).

## Files of a scene

A `Scene` is written to files by `Scene.toGif`, `toApng`, `toPngs` and `writePngs`
(`PILean/Scene/Bake.lean`), `toMov` and `toMp4` (`Video.lean`), `toSlides`, `toSlideImages` and
`writeSlides` (`Slides.lean`). A scene with a problem (`Scene.check`), or of which a frame has a
drawing error, gives no file: `writePngs` and `writeSlides` write into a new folder inside the
target and move the files to their names after the last one is drawn, which replaces a symbolic
link of such a name and does not follow it. They refuse a folder that holds later files of a longer
sequence, or remove those files with `replace := true`.

**Frames.** Frame `i` is the picture at `i / fps` (`Scene.frameTimes`), drawn by the picture
core at `BakeOptions.scale` pixels to a pixel of the canvas (a scene 960 points wide is 1280
pixels wide at scale 1). Every frame has the size of the first. In the seam of a loop with a
crossfade, the last picture fades out over the first half and the first picture fades in over the
second, as in the web file: a frame is the picture blended with the empty page (the color of the
page, or clear) on the 8-bit sRGB samples.

A scene with a loop has the frames before the end of its cycle. A scene without a loop has one more
(`Scene.frameCount`), at the end of the play or less than a frame after it, which is the last
picture: every file ends on the last state, and lasts less than two frames longer than the play. A
GIF or an animated PNG of a scene without a loop plays once, and one of a scene with a loop
repeats. MOV and MP4 files store no loop count: a player loops them or not, as its user chooses.

**Two draws, one result.** `Scene.Plan.frame` draws one frame whole and defines the output. The
writers use `Plan.foldFrames`: a picture equal to the one before gives the same image; else the
nodes of the two drawings are compared and only the rectangle that a changed node can reach is
drawn (`Raster.Redraw`); and runs of at most `BakeOptions.chunk` frames are drawn by
`BakeOptions.workers` tasks. That this gives the images of the plain draw byte for byte is
tested on the sample scenes (`PILeanTest.SceneOutput`), with a planted stale pixel that the
comparison must see; it is not proved. A camera move changes every node, so those frames are
drawn whole.

**Slides.** A slide is the picture at a pause point. The PDF has one page for each, the same
drawing as `Picture.toPdf`, with the caption (or the name) as the `/Alt` of a `Figure` in the
structure tree, and the title of the scene as the document's title. A still holds the same text
in an `iTXt` chunk. A scene with no pause point has no slides.

**Bounds** (`BakeOptions`): 18000 frames by default and never more than 65535; 240 frames a
second, and 50 for a GIF, whose delays are centiseconds; 2^24 pixels a frame; 2^31 bytes of
frames held at once by the GIF, animated PNG and PNG-list writers, a run of equal frames held
once (the GIF writer holds in addition one byte per pixel of each distinct frame); the video
writers and `writePngs` hold at most 2^29 bytes of finished frames drawn ahead, whatever `chunk`
and `workers` are; 1000 slides. These count finished images, of 4 bytes a pixel. Each drawing task
holds its canvases in addition, of 8 bytes a pixel each: one for the frame and one for each
translucent group that is open. `Scene.toSlides` gives only a file that `Pdf.check` accepts, so the
limits of the reader are limits of a deck.

**Players.** The video files are those of `FrameSeq.toMov` and `FrameSeq.toMp4`, so what is
said of players there holds. Measured on scene files, outside the tests (macOS 26.6.2,
AVFoundation asked for the decoded frames by a script that is not in the repository): MP4 files of 256 by
144, 640 by 360, 1280 by 720 (30 and 60 frames a second) and 1920 by 1080 give every frame, at
720p within 2 levels of the frames of the exact movie; files of 64 by 36 and 80 by 45 give no
frame (a side of 48 pixels or less); the `.mov` files cannot be decoded. ffprobe reads every
file with its frame count, and ffmpeg decodes each without an error. `qpdf --check` accepts the
slide files and Ghostscript draws them. Not measured: QuickTime Player, Safari and other players
opened by a person, and screen readers on the slides.

## Text in images

Text reaches images through an interface, `TextEngine`: the box of a text and its shape
(outlines to fill and centre lines to stroke), an identity, and whether its strings are plain
text. `docs/design/text.md` is the design note.

**LeAnTeX, the default.** `TextEngine.tex` (`PILean.Text.TeX`) sets every title, axis label,
tick label, legend entry, node label and text of a picture as LaTeX with
[LeAnTeX](https://github.com/eric-vergo/LeAnTeX) (`typesetLabel`, at the revision that
`lakefile.lean` requires), and draws the glyph outlines of New Computer Modern. The fonts are
part of the program (`LeAnTeX.Fonts.figureFiles`, checked against LeAnTeX's manifest when
first read), so no font file is read at run time and none is needed by the outputs. Its boxes
are exact (LeAnTeX's scaled points divided by 65536): in a picture, the width, the height and the
depth; in the other kinds (plots, plane figures, graphs, motions), the width, while their layouts
take the height and the depth as fractions of the size (`TextEngine.ascent`, `descent`), so a
tall formula can reach outside the room that they give it. A text that LeAnTeX refuses is an error of
the drawing and of every output (`Trust.textChecked`), never a missing text; LeAnTeX's warnings
reach the build for plots, plane figures, diagrams, graphs, explorers, animations and motions,
and stay in `Drawing.warnings` for a picture until pictures have outputs of a build (package T1). Such an engine is not `native`, so SVG writes its text as paths (no font needed,
and the document stays inert). The engine's identity names the LeAnTeX revision that PILean requires
and the SHA-256 of every font file of its fonts; the fingerprint of a figure covers it
(`Trust.rendererWith`). The revision is PILean's constant, not read from the LeAnTeX that was
built (`docs/TRUST.md`, "The fingerprint"). The measure is
opaque to the kernel (`Text.TeX.set`), so no theorem depends on how a text is set
(`#assert_typesetter_opaque`). The fonts cost about a quarter to a half of a second once per
process, and about 15 MB in each program built with PILean; `THIRD-PARTY.md` has their notice
(`pilean-info --fonts`).

**The lettering.** `TextEngine.lettering` is a single-stroke lettering drawn for PILean (430
characters: ASCII, Latin-1, Greek, scripts, math signs, arrows; tabular digits; stroke 78/1000 of
the size, drawn at least a pixel wide), selected with `text := .lettering` in a style or
`engine := .lettering` in a picture's options. With the lettering, SVG output keeps real
`<text>` elements in the style's font family (selectable, small); the layout measures text with
the engine, so an SVG font may run a little wider or narrower than the measurement.
`Figure.toSvg (outlines := true)` writes the lettering's shapes into SVG instead. The lettering
reads simple LaTeX as plain text (`Picture.plainText`).

*Why LeAnTeX is a dependency of the core:* every figure has LaTeX labels with measured boxes by
default. LeAnTeX is pure Lean and imports `Init` and `Std` only, so
PILean's first principle holds with one pinned library added; its fonts are values of the
program, so nothing is read at run time.

## Animations

An `Animation` is a drawing as a function of time, with a size, frame rate, duration and loop
count; frame `i` is the drawing at `i / fps`. Animated PNG and GIF draw every frame (the codecs
store the changed rectangle of each). The animated SVG is declarative only (SMIL `animate`, no
script): when every frame has the same elements and attribute names, it is one picture whose
changing attributes are animated between at most 30 keyframes, linearly where the values have the
same text between their numbers (path data with the same commands, coordinates, opacities) and in
steps otherwise (then every frame is a keyframe); when the frames' structure differs, each frame is
its own group shown in turn. Every animation has a poster frame (the last frame by default),
written as still SVG and PNG, and contained in the animated SVG, where a style rule shows it
instead of the motion under `prefers-reduced-motion: reduce`. The rule's classes carry the
library's prefix (`pilean-motion-poster`, `pilean-motion-live`), so that it reaches nothing else
when such a picture is put inline in a page; generic names (`.poster`, `.motion`) were the
alternative rejected, since a page's own elements of those classes would be hidden by them. The
moving picture is hidden and made transparent (`visibility:hidden; opacity:0`), not taken out of
the rendering (`display:none`): in Chromium, a picture whose `transform` is animated and that is
hidden with `display:none` and shown again stays frozen until its animation repeats, although its
clock runs (seen on the motions of plane figures, below; an animation of `opacity` mostly was not
frozen). The rule is kept here as a precaution for the same reason. Hiding by `visibility` showed
no freeze in Chromium or WebKit. Hidden with `display:none` and shown again, the fixture
`tools/site/fixtures/freeze.html` (one rotation) freezes in Chromium (3 runs of 3) and follows its
clock in Firefox (3 of 3); WebKit was not tested for it. The transparency hides the frames of a
frame-switching animation, which animate their own `visibility`. `tools/anim-browser-check.py` loads
the wave and the graph-build animations in headless Chromium (through Playwright): the pictures at
0 s and 1.3 s differ, and with `prefers-reduced-motion: reduce` the motion is hidden, the picture
does not change with time and it matches the poster PNG.

A 120-frame animation of 640 × 360 pixels (the travelling wave, `lake exe pilean-test
--anim-bench`, load average about 14.5): drawing the frames 5.6 s; animated SVG 0.1 s (134,789
bytes); APNG encoding 5.9 s (1,876,963 bytes); GIF encoding 5.3 s (785,813 bytes). Drawing and
encoding share the time; the wave changes most pixels of every frame, so frame differencing
saves little here (the growing-bars animation is 63 KB as APNG).

### Video with exact frames

`FrameSeq.toMov` and `Animation.toMov` write a QuickTime movie file (`.mov`) in Lean, with no
outside encoder. The aim is exactness before reach: every stored pixel is the rasteriser's pixel,
every frame is shown for its exact rational time, and the same input gives the same bytes. The
samples are RGB (or RGB with alpha), never Y′CbCr, so there is no colour conversion, no chroma
subsampling and no quantisation between the picture and the file. The compressed copy for
players is the MP4 file of the next section; it cannot be exact in RGB.

**Container** (`PILean/Video/Mov.lean`; `Animation.toMov` is in `PILean/Video/Animation.lean`,
so that the modules of the renderer do not depend on the video writer). One video track. The atoms are `ftyp` (brand `qt  `),
`moov` and `mdat`, in that order: a pure writer knows every size before it writes, so the tables
can come first and a player can start before it has the whole file. `moov` holds `mvhd` and one
`trak` (`tkhd`, `mdia` with `mdhd`, `hdlr`, and `minf` with `vmhd`, the data handler `hdlr`,
`dinf`/`dref` and the sample table `stbl`). The sample table holds `stsd` (one description),
`stts` (durations as runs), `stss` (key frames; left out when every frame is one), `stsc`,
`stsz` and `stco`. Decisions:

* *Time.* The time scale is the least common multiple of the denominators of the delays (in
  lowest terms), multiplied up to at least 600: 600 for 24, 25, 30 and 60 frames a second, 602
  for a delay of 1/7 s. Every delay is a whole number of ticks, the movie and the media share the
  scale, and the duration in `mvhd` is the exact sum. A delay of 0 and delays that need 2^31
  ticks or more are refused.
* *Determinism.* Creation and modification dates are 0; nothing depends on the clock, the
  machine or the run.
* *Offsets.* Each chunk is one sample, so `stco` has one offset for each frame (this is the
  layout players see most often from other writers). The offsets have 32 bits; a file of 4 GiB
  or more (`Video.needsWideOffsets`, tested at 2^32 − 1 and 2^32) gets `co64` and a 64-bit size
  of `mdat`. `Options.wideOffsets` asks for both, so that the tests reach that path.
* *No edit list.* The track shows its whole media from time 0, which is what the format says a
  missing edit list means.
* *What the samples are.* The sample description states the depth (24, or 32 with alpha), and
  three extensions: `colr` of type `nclc` with primaries 1 (ITU-R BT.709, the primaries of sRGB),
  transfer function 13 (sRGB) and matrix 0 (identity: the samples are RGB); `fiel` with one field
  (progressive); `pasp` 1:1 (square pixels). No `gama` atom is written: `colr` says more, and a
  reader that knows both uses `colr`; a `gama` beside it is what made older players shift
  brightness. With alpha, `vmhd` has the graphics mode "straight alpha" (256), since `Image` has
  straight alpha; without alpha the mode is "copy" and a frame with a pixel that is not opaque
  is refused: the writer never changes a pixel.
* *Not stored.* The loop count of a `FrameSeq` (the format has none for a track), sound, and
  source information (`Trust.withSource` does not cover video).

**Codecs** (one switch, `Video.Codec`).

* `animation`, the default: Apple's Animation codec (`rle `), written by
  `PILean/Video/QtRle.lean`. A sample is a size, a header (0: all lines; 8: a range of lines) and
  for each line a skip byte and codes: a literal run of 1 to 127 pixels, a run of 2 to 127 equal
  pixels, a skip of up to 254 pixels, the end of the line. Pixels are red, green, blue at 24 bits
  and alpha, red, green, blue at 32 bits. A key frame stores every pixel with no skip. Any other
  frame stores the lines from the first to the last changed line and skips the pixels that the
  frame before has already; a frame with no change is one empty line (17 bytes). Key frames are
  the first frame, each frame whose changed rectangle (`Anim.diffRect`) is the whole frame, and
  each frame `Options.keyInterval` (60) frames after the last key frame, so that a player never
  decodes more than 60 frames to show one.
* `png`: each sample is a whole PNG file of the frame from `Png.encode` (RGB, or RGBA with
  alpha); every sample is a key frame. It brought the container up, and it compresses pictures
  with gradients better than run lengths do, at about twenty times the encoding time.
* `raw`: the pixels with no compression (`raw `), always alpha, red, green, blue: 4 bytes for
  each pixel, also without `alpha` (then every alpha value is 255). Files are large (498 MB for
  each second of 1920 × 1080 at 60 frames a second), so it is for short clips. It is there
  because it is the one of the three that Apple's present decoder reads, and at 32 bits that
  decoder returns every pixel exactly (below). Two rules come from that decoder. The writer does
  not offer `raw ` at 24 bits: the decoder returns such frames with half the colour resolution
  along each line, and where 24-bit `raw ` is exact (tools built on ffmpeg) the Animation codec
  is exact too and far smaller. The writer refuses a width that is not a multiple of 8
  (`invalidInput`): at any other width the decoder gives no frame and no error. Padding the
  lines to a multiple of 8 was tried and is not offered: ffmpeg then shows a sheared picture and
  PILean's own reader refuses the sample size.

**Readers** (`PILean/Video/MovRead.lean`, `QtRleRead.lean`). They are written from the format,
not from the writer: they find atoms by type in any order, read 64-bit atom sizes, version 1 of
`mdhd`, `stco` or `co64`, chunks of several samples, and a sample-size table with one size for
all; the Animation decoder reads samples that the encoder never writes (all lines with skips,
runs of 128, a frame ended early by a skip byte of 0). Input is untrusted: every atom must lie
inside its container, every table inside its atom, every sample inside an `mdat` atom, the
tables must agree on the number of samples, and the caps of `Anim.Limits` on pixels, frames and
decoded bytes apply before anything is allocated. The default caps (`Video.defaultLimits`: 2^24
pixels a frame, 65535 frames, which is also the most that the writer takes, and 2 GiB of decoded
frames) read PILean's own sample files. `Video.readMov` returns all frames;
`Video.readMovFrames` hands the frames to a function one at a time, holds one decoded frame,
and applies the byte cap to one frame. Composition offsets, more than one sample description,
other codecs and an edit list that does not play the whole media once are refused with
`unsupported`, not guessed at: an edit list (version 0 or 1) must be one edit from media time 0
at the usual speed whose duration, in the time scale of the movie, is the duration of the media
to less than one tick.

**What is claimed.** Tested, not proved: for both codecs at 24 and 32 bits and for `raw`, the
reader gives back every frame byte for byte and every delay as the same rational number
(fixtures of 1 × 1 pixel, odd sizes, lines of 2000 pixels, runs, literal runs and skips at and
around the limits of the codes, frames with no change, a change of only the first or only the
last line, alpha, and the four animations of the gallery); the encoder's bytes for small frames
are stated in the tests; files built by hand in another atom order are read; truncated, damaged
and mutated files end in a value or an error; the SHA-256 of three files is pinned. On one
machine, outside the tests, ffmpeg 9.0.2 decoded every sample file below to exactly the frames
that were encoded, and read the frame rates, durations and colour parameters as written.

**What is not claimed.** *Not yet tested in players.* No person has opened these files in
QuickTime Player, Quick Look, Safari, Keynote, VLC, PowerPoint, Chrome or Firefox; `lake exe
pilean-test --video-out DIR` writes the sample files and the table for that test. Browsers are
not expected to play any QuickTime file of these sample types.

What the system's own framework does was measured (AVFoundation of macOS 26.6.2, asked through
throwaway scripts that are not in the repository; ffmpeg 9.0.2 wrote the files of the formats
that PILean does not write). It reads the container of every sample file (track, size, frame
rate, exact frame times, the colour parameters). It has **no decoder** for the Animation codec
or for PNG samples, also in files of those codecs that ffmpeg wrote, so players built on it
cannot show them. It decodes `raw `, with two limits: at 32 bits every pixel and alpha value
comes back exact, but only when the width is a multiple of 8 (at another width it reports the
track as playable and gives no frame); at 24 bits it halves the colour resolution along each
line, whatever colour parameters the file states (errors of one level on flat colours and up to
223 levels of 255 on fine detail). The table gives, for a clip of four frames of noise of
128 × 64 pixels, the largest difference of a channel from the source after decoding by
AVFoundation (frames asked for as 8-bit BGRA; in brackets as 16-bit ARGB when that differs) and
after decoding by ffmpeg. Noise is the hardest case for formats that store colour at a lower
resolution. Every row was run; "summary" marks rows of which only the result was kept, not the
log.

| Format, as ffmpeg wrote it | Sample type | AVFoundation | Largest error, AVFoundation | Largest error, ffmpeg | Evidence |
|---|---|---|---|---|---|
| Uncompressed ARGB, 32 bits (what `raw` writes) | `raw ` | decodes; width a multiple of 8 only | 0 | 0 | run |
| Uncompressed BGRA, 32 bits | `BGRA` | decodes; width a multiple of 8 only | 0 | 0 | run |
| The same two at a width of 101 pixels | `raw `, `BGRA` | reports playable, gives no frame | no frame | 0 | run, summary |
| Uncompressed RGB, 24 bits | `raw ` | decodes | 223 | 0 | run |
| Animation codec, 24 and 32 bits | `rle ` | no decoder | no frame | 0 | run |
| PNG | `png ` | no decoder | no frame | 0 | run |
| TIFF, JPEG 2000 lossless, FFV1, Ut Video | `tiff`, `mjp2`, `FFV1`, `ULRA` | no decoder | no frame | 0 | run |
| CineForm, 12 bits | `CFHD` | no decoder | no frame | 3 | run |
| Motion JPEG 4:4:4, best quality | `jpeg` | reports playable, gives no frame | no frame | 25 | run |
| H.264 lossless, 4:4:4, 8 bits | `avc1` | decodes | 2 (3) | 2 | run |
| H.264 lossless, 4:4:4, 10 bits | `avc1` | decodes | 1 | 1 | run |
| H.264 lossless, stored as RGB | `avc1` | decodes it as Y′CbCr: wrong colours | 135 | 0 | run |
| H.264 4:4:4, quality `crf 1` | `avc1` | decodes | 11 (12) | 12 | run |
| H.264 4:2:0 (Baseline, Main, High; also at `qp 0`) | `avc1` | decodes | 249 (252) | 252 | run |
| HEVC lossless, 4:4:4, 8 bits | `hvc1` | decodes | 2 (3) | 2 | run |
| HEVC lossless, 4:4:4, 10 bits | `hvc1` | decodes | 1 | 1 | run |
| HEVC lossless, 4:4:4, 12 bits | `hvc1` | decodes | (0) | not kept | run, summary |
| HEVC lossless, stored as RGB | `hvc1` | decodes it as Y′CbCr: wrong colours | 135 | 0 | run |
| HEVC 4:2:0 (Main; also lossless) | `hvc1` | decodes | 249 (255) | 255 | run |
| ProRes 4444 and 4444 XQ (ffmpeg's encoder) | `ap4h`, `ap4x` | decodes | 2 | 2 | run |
| ProRes 4444 XQ (the system's encoder, through ffmpeg) | `ap4x` | decodes | 37 | 37 | run |
| ProRes 422 HQ | `apch` | decodes | 212 | 201 | run |
| Uncompressed Y′CbCr 4:2:2, 8 and 10 bits | `2vuy`, `v210` | decodes | 194 | 193 | run |
| Uncompressed RGB, 10 bits | `r210` | decodes | 16 | 0 | run |
| Uncompressed RGB, 10 bits | `R10k` | decodes | 1 | 0 | run |
| Uncompressed ARGB, 16 bits | `b64a` | decodes | 1 | 0 | run |

So, of what this framework decodes, only uncompressed 32-bit samples return 8-bit RGB exactly
(and HEVC lossless at 12 bits, when the frames are asked for at 16 bits). Lossless H.264 and
HEVC at 4:4:4 come within two levels, and the two levels are the conversion to Y′CbCr before the
encoder (ffmpeg's own decoding shows the same two), not the framework. No format with 4:2:0 or
4:2:2 colour keeps fine coloured detail. The errors of ProRes 422, of 4:2:0 and of 4:2:2 are
large because the clip is noise; on flat colours they are small.

Measured on an M2 Ultra under a load average of about 12 (`lake exe pilean-test --video-bench`;
drawing the frames is not counted), for one frame:

|  | Animation | PNG | no compression |
|---|---|---|---|
| 1280 × 720, flat colours, key frame | 7 ms, 40 KB | 167 ms, 4.5 KB | 10 ms, 3.69 MB |
| 1280 × 720, flat colours, difference | 8 ms, 2.3 KB | as a key frame | as a key frame |
| 1280 × 720, noise (every pixel changes) | 18 ms, 2.77 MB | 1.5 s, 2.69 MB | 10 ms, 3.69 MB |
| 1920 × 1080, flat colours, key frame | 15 ms, 87 KB | 380 ms, 8.8 KB | 22 ms, 8.29 MB |
| 1920 × 1080, flat colours, difference | 18 ms, 3.5 KB | as a key frame | as a key frame |
| 1920 × 1080, noise | 40 ms, 6.24 MB | 3.4 s, 6.17 MB | 22 ms, 8.29 MB |

The sample clips: the travelling wave at 1280 × 720 (60 frames) is 1.49 MB with the Animation
codec (0.5 s to encode) and 3.12 MB as PNG samples (14 s); a 1920 × 1080 clip of 180 frames with
lines of one pixel and small text is 8.2 MB (3.6 s) and 78.5 MB (161 s). The writer holds the
samples made so far and the last frame, never all frames: `Animation.toMov` draws, encodes and
drops one frame at a time. `Writer.finish` puts the file together in one array of its exact
size and copies each sample into it once, so the peak memory of the writer is the samples and
the file: 2.0 times the size of the file, measured on 200 frames of noise at 1920 × 1080 (a file
of 1.66 GB with no compression and of 1.25 GB with the Animation codec; `lake exe pilean-test
--video-memory`).

### The player copy: H.264 in MP4, lossless in Y′CbCr

The exact archive (above) keeps every pixel, but the players built on Apple's framework decode
none of its compressed codecs. So each animation can also be written as a *player copy*:
`FrameSeq.toMp4`, `Animation.toMp4` and `Video.Mp4Writer` write an MP4 file of H.264 in Lean,
with no outside encoder. The survey above chose the format: H.264 coded without loss at 4:4:4 in
8 bits comes back through Apple's framework within a few levels; H.264 coded as RGB is decoded
as Y′CbCr, so the stream must be Y′CbCr with the right color description.

**What is and is not claimed.** The H.264 stream is lossless in Y′CbCr: the decoded Y′CbCr
samples are the encoder's input exactly (tested, below). The conversion from RGB is the only
loss; after the documented inverse every component is within 1 level of 255 of the source
(full range; 2 levels with `range := .limited`), computed over all 2^24 colors by the tests.
The player copy is therefore not exact in RGB. What Apple's framework returns is measured outside
the tests (below): within 2 levels (full range) or 3 (limited range), and nothing when a side is
48 pixels or less. No person has played these files in QuickTime Player, Safari or another
player, and the gate does not run any player or decoder but PILean's own.

**Color** (`PILean/Video/H264/Color.lean`). The matrix of ITU-R BT.709 (`K_R = 0.2126`,
`K_B = 0.0722`) with coefficients scaled by 2^16 and rounded to the nearest whole number; the
green coefficient of each row is the remainder, so that grays have `Cb = Cr = 128` exactly. A
component is the sum of products plus 2^15, divided by 2^16 rounded down, clamped to 0..255. The
inverse is written the same way. Full range is the default: of the two ranges, it came back
from Apple's framework closer to the source (table below), and its own round trip is the closer
too (1 level against 2, both exhaustive). The stream says what the samples are, twice: the VUI
has `video_full_range_flag`, primaries 1 (BT.709, the primaries of sRGB), transfer 13 (sRGB) and
matrix 1 (BT.709), and the sample entry has a `colr` box of type `nclx` with the same values.

**Stream** (`PILean/Video/H264/Encode.lean`). High 4:4:4 Predictive (`profile_idc` 244),
`chroma_format_idc` 3, 8 bits, `qpprime_y_zero_transform_bypass_flag` 1 and QP 0, so that the
residual of each sample is stored as it is (the transform bypass). CAVLC; one slice for each
picture; `pic_order_cnt_type` 2 (output order is decoding order); one reference frame;
deblocking off. The parameter sets are in the `avcC` box only. Sizes that are not multiples of
16 are padded by repeating the last column and line and cropped in the sequence parameter set; a
side is at most 16880 samples and a frame at most 139264 macroblocks (the largest level).

* *Macroblock types.* `I_PCM`; `Intra_16x16` (vertical, horizontal, DC, plane); `Intra_4x4` (all
  nine modes); in P pictures `P_Skip` and `P_L0_16x16`. In 4:4:4 the Cb and Cr planes use the
  luma mode and are coded like luma.
* *Lossless prediction.* With the transform bypass, vertical and horizontal prediction work
  sample by sample (8.5.15 of the standard): the decoder sums the residual down each column or
  along each line, so each sample is predicted from the sample above it or to its left, inside
  the block as well as at its edge. The encoder's residual is that difference.
* *Choices.* Each 4 × 4 block takes the mode with the least estimated cost; the `Intra_16x16`
  mode likewise. Motion vectors (whole samples) come from candidates (zero, the predictor, the
  neighbors, the vector of the same macroblock in the frame before) and a pattern search
  (steps of 16 down to 1). A macroblock that the skip vector predicts exactly is skipped; among
  the others, the macroblock takes the type with the fewest bits, counted exactly by the CAVLC
  writer in a counting mode. `I_PCM` is the last resort (it wins on noise).
* *Motion vector range.* The level is known only when the file is finished, so vectors stay in
  the range that every level permits (Table A-1): −2048 to 2047 samples horizontally and −64 to
  63 vertically. The vectors of skipped macroblocks are medians of these and stay in range too.
* *Levels.* The level is the least level of Table A-1 whose limits on frame size, sides
  (`8 · MaxFS ≥ side²`), macroblock rate (at the shortest delay, frames a second rounded up) and
  mean bit rate (with the factor 4 of `cpbBrVclFactor` for this profile) hold. `finish` refuses a
  file that no level permits (`invalidInput`); the sizes that `Mp4Writer.new` accepts fit level
  6.2, so what is refused is a frame rate or a mean bit rate beyond it.
* *Not checked: the buffer model.* The stream has no HRD parameters, and the encoder does not
  check the coded picture buffer of its level (`MaxCPB`, the size of each access unit over time)
  or the minimum compression ratio of A.3.1. A key frame of noise is about as large as the raw
  picture and can exceed those limits; a file is read whole by its player rather than streamed at
  the level's bit rate, and the decoders measured below decode such files. A strict checker of
  conformance can still flag them.
* *Key frames.* An IDR picture every `Mp4Options.keyInterval` (60) frames.
* *Not used.* CABAC, B pictures, partitions below 16 × 16, quarter-sample motion, more than one
  reference frame, the 8 × 8 transform. CABAC would make the files smaller (by about a tenth to a
  fifth on such content, judging by x264's sizes with and without it below), at the cost of an
  arithmetic coder with its context tables in both the encoder and the decoder.

**Code tables** (`PILean/Video/H264/Tables.lean`). The values are those of the standard's Tables
8-13, 9-4, 9-5, 9-7, 9-8 and 9-10, written from memory of the standard and checked: each code
table is a prefix code that the decoder's search reads back (tests), and ffmpeg decoded every test
stream to the encoder's input (below). The arrangement of `coeff_token` as two arrays per range of
`nC`, of lengths and of codes indexed by `4 · TotalCoeff + TrailingOnes`, is the arrangement that
other decoders use as well (ffmpeg's tables have this shape); no code of another codebase was
copied, but the shape of these arrays matches one.

**Container** (`PILean/Video/Mp4.lean`). `ftyp` (`isom`; `isom`, `iso2`, `avc1`, `mp41`), then
`moov`, then `mdat` (fast start). The parts that the QuickTime writer has too are shared, not
copied: the sample table (`Video.sampleTable`), `mvhd`, `tkhd`, `mdhd`, the time scale with
exact rational frame times, and the assembly of the file with `co64` when needed
(`Video.assemble`). Each sample is one NAL unit with a 4-byte length.

**Reader** (`PILean/Video/Mp4Read.lean`, `PILean/Video/H264/Read.lean`). The decoder is written
from the standard, not from the encoder: it shares only the constant tables. It parses the
parameter sets and slice headers in general, and decodes I and P slices with the macroblock
types above; it reconstructs as the standard is written (prediction, then the residual summed for
vertical and horizontal modes, then `Clip1`). Anything else (CABAC, other profiles, a QP other
than 0, chroma QP offsets other than 0, quarter-sample vectors, other partitions, more slices, a
gap in `frame_num`) is `unsupported`. With every QP 0 in all three planes, the deblocking filter
changes no sample whatever its offsets (alpha′ is 0 below `indexA` 16, and the offsets reach 12),
so a stream with the filter on decodes the same; offsets beyond the standard's ±6 are
`malformed`. Input is untrusted: the limits of `Anim.Limits` apply before anything is allocated,
among them `maxWork`, the coded samples of all pictures together; a crop of 16 samples or more in
a dimension is `unsupported`, so the coded picture is less than a macroblock larger than the
frame and a small file cannot ask for far more decoding than its frames. Each loop is bounded by
the size of the picture or of the payload, and every failure is an `AnimError`.

**Tests** (`PILeanTest/VideoH264.lean`; `lake exe pilean-test --h264-checks` runs them alone,
with the conversion over all colors). For 12 clips (1 × 1, 7 × 5, 1 × 33, 35 × 1, flat,
gradient, noise, still, black (long runs of zero bytes in `I_PCM`), and two of a texture that
moves beside still macroblocks, where the skip vector and the predictor differ) and 20 settings
(default; `I_PCM` alone; each `Intra_16x16` and `Intra_4x4` mode alone; intra only; inter without
skipping; inter only; key frames every 3; limited range): the decoded Y′CbCr is the input
exactly, the RGB is within the bound, the delays are the same rationals, and the decoder's counts
show only the forced mode (each mode occurs). Then 24 random clips of random sizes (1 to 70) and
settings; still frames cost at most 12 bytes; motion search pays; the box tree, key frames, time
scale, `co64` and cropping; the levels at their limits; vertical vectors within ±64 samples with
a search that reaches farther; the writer's refusals (a frame rate no level permits among them);
streams built by hand (deblocking on, its offsets, chroma QP offsets, crops, the work limit);
each truncation of a small file is an error; 400 files with random bytes changed each give a value
or an error; three pinned SHA-256 digests. In-process checks cannot see a panic of Lean's runtime
(it prints and returns a default value), so the bounds of the readers (`PILeanTest/Bounds.lean`)
run the probe with `LEAN_ABORT_ON_PANIC=1`: there, every truncation of a file and 2000 damaged
copies are read with no panic, a coded picture of 8192 × 8192 cropped to 16 × 16 is refused at
once, 65535 frames of 4096 × 4096 from skipped macroblocks are refused by the work limit, and 21
frames of 1024 × 1024 are decoded within a memory bound.

**Planted defects.** Each change below, made to the source one at a time, makes the checks of
`--h264-checks` fail (the check named is one that fails); the run that shows it is not part of
the gate.

| Change | File | A check that fails |
|---|---|---|
| The escape of `level_prefix` 14 one code late | `Encode` | round trip, column 1 × 33 |
| `suffixLength` grows at the wrong threshold | `Encode` | round trip, one pixel |
| The first level after the trailing ones not lowered by 2 | `Encode` | round trip, odd noise 7 × 5 |
| `Intra_4x4` vertical predicts from the line above the block (no sample-wise DPCM) | `Encode` | round trip, column 1 × 33, intra4 mode 0 |
| `Intra_16x16` horizontal predicts from the column left of the block (no DPCM) | `Encode` | round trip, row 35 × 1, intra16 mode 1 |
| Block 5 uses the samples above to the right without macroblock C | `Encode` | round trip, column 1 × 33, intra4 mode 3 |
| `nC` rounds down | `Encode` | round trip, odd noise 7 × 5 |
| The predicted `Intra_4x4` mode is the greater | `Encode` | forced modes, one pixel, intra4 mode 0 |
| The motion vector predictor ignores the single-match rule | `Encode` | round trip, flat 64 × 48 |
| The `P_Skip` vector ignores a still left neighbor | `Encode` | round trip, scroll 128 × 48 |
| `frame_num` does not advance | `Encode` | round trip, one pixel |
| The frame size is left out of the level's limits | `Encode` | levels: 1080p at 1 frame a second |
| The frame rate is rounded down for the level | `Mp4` | levels: a frame rate of 30.5 |
| No emulation prevention before a byte of 3 | `Bits` | round trip, column 1 × 33 |
| The count of zero bytes is not reset after an emulation prevention byte | `Bits` | round trip, black 48 × 32, `I_PCM` |
| The Cb coefficient of red off by one | `Color` | conversion: the full-range coefficients |
| `avcC` states lengths of 3 bytes | `Mp4` | round trip, one pixel |
| The first level after the trailing ones not raised by 2 | `Read` | round trip, odd noise 7 × 5 |
| `nC` rounds down | `Read` | round trip, odd noise 7 × 5 |
| The horizontal bypass sum runs down the columns | `Read` | round trip, odd noise 7 × 5 |
| Samples to the right of the macroblock count as available | `Read` | round trip, flat 37 × 23, intra4 mode 3 |
| Diagonal down left: the corner sample weighs 2 | `Read` | round trip, column 1 × 33, intra4 mode 3 |
| The `P_Skip` vector ignores a still neighbor above | `Read` | round trip, scroll noise 128 × 48, inter only |
| The DC levels of `Intra_16x16` transposed | `Read` | round trip, odd noise 7 × 5, intra16 mode 2 |
| Deblocking offsets accepted up to 12 | `Read` | reader: a deblocking offset of 7 |
| Key-frame numbers off by one | `Mp4Read` | key frames every 3 frames |
| Cb and Cr swapped in the RGB | `Mp4Read` | round trip, one pixel |

Two more changes are equivalent, so no check can catch them. In the decoder, not copying the
neighbor A into B and C on the first line of macroblocks (8.4.1.3.1): for a 16 × 16 partition, A
is then the only neighbor with reference index 0 when it is inter, so the predictor is its vector
either way, and the median of three zero vectors when it is intra. In the encoder, taking the
corner sample as available at the left edge of the picture: every mode that reads the corner also
needs the column to the left, which is missing there.

**Measured with other decoders** (outside the tests, on one machine; ffmpeg 9.0.2, AVFoundation
of macOS 26.6.2 through a throwaway Swift program that opens no window). ffmpeg decoded every
one of the 240 test files of 12 clips and 20 settings to exactly the encoder's Y′CbCr input
(`-pix_fmt yuvj444p` for full range), with no warning about the streams. Apple's framework
reported every file as playable and decodable; it decodes a frame only when each side is 49
pixels or more (also for x264's files: 49 × 49, 300 × 49, 49 × 64 and 64 × 49 decode, a side of
48 or less gives no frame). The largest difference of a component from the source RGB, frames
asked for as 8-bit BGRA (in brackets as 16-bit ARGB, scaled to 255):

| Clip | Full range (default) | Limited range | `I_PCM` alone (full range) |
|---|---|---|---|
| noise 128 × 64 | 2 (1.42) | 3 (2.71) | 2 |
| noise 101 × 77 (width not a multiple of 8) | 2 | 3 | 2 |
| flat 50 × 50 | 2 | 2 | 2 |
| flat 330 × 186 | 2 | 2 | 2 |
| gradient 642 × 362 | 2 | 2 | 2 |
| flat 1280 × 720 | 2 | 2 | 2 |

Apple's framework attached the matrix, primaries and transfer function that the file states
(BT.709, BT.709, sRGB) to the decoded frames.

**Size and speed** (the sample clips of `--video-out`; the same Y′CbCr frames given to x264
through ffmpeg 9.0.2, `-qp 0 -pix_fmt yuv444p`, one thread; encoding times of PILean per frame,
drawing not counted, on an M2 Ultra):

| Clip | PILean player copy | x264 default | x264 CAVLC, no B frames, key every 60 | Exact archive |
|---|---|---|---|---|
| flat 640 × 360, 60 frames | 5,412 B (35 ms a frame) | 5,644 B | — | 91,991 B |
| wave 1280 × 720, 60 frames | 1,138,962 B (211 ms) | 685,779 B | 816,712 B | 1,489,241 B |
| detail 1920 × 1080, 180 frames | 3,067,726 B (344 ms) | 1,076,433 B | 2,536,645 B | 8,245,848 B |

x264's default is CABAC, B frames and a key frame every 250 frames (1,958,189 B for the detail
clip with a key frame every 60); the exact archive is the Animation codec. So PILean's files are
1.0 to 1.4 times x264's with the same tools (CAVLC, no B frames, the same key-frame interval), and
up to 2.9 times x264's defaults; most of the difference on the detail clip is the key-frame
interval and CABAC. The encoder is far slower than x264 (about 2 to 17 ms a frame there, one thread). Its
worst case is noise, where every macroblock ends as `I_PCM` after every type was tried: 3.0 s for a key frame and 4.4 s for a P frame of noise at
1280 × 720 (`lake exe pilean-test --h264-bench`, under a load average of about 7).
Memory: the writer holds the samples made so far, the reference picture and the picture being
coded (three planes of 6.2 MB at 1920 × 1088), and `finish` builds the file in one array of its
size. Writing the detail clip (`lake exe pilean-test --video-memory mp4 OUT`, under
`/usr/bin/time -l`) peaked at 1.254 GB, against 1.253 GB for the same program when it codes only
three frames of 1280 × 720: the test program holds about 1.25 GB of its own, and the writer's
share is a few times the size of the file plus a few pictures, below what this measurement can
separate.

### Timelines and SMIL motions

A motion through key frames has its timing in a `Timeline` (`PILean/Anim/Timeline.lean`), built
from its steps (`Step`: a move, or an idle step in which nothing moves, each with its duration and
its easing) and a `Pacing` (durations of turns, slides, fades, holds and idle steps, the first and
last holds, the easing that the steps made from it get, and the seam). The cycle is a rest on
key 0, then each step's move and the rest on the key it reaches, closed by the seam: under
`Seam.cut` the picture jumps back to key 0 when the cycle repeats; under `Seam.crossfade d` the
cycle starts with a fade in and ends with a fade out, `d / 2` each, so that jump happens while
nothing is visible. One function, `Timeline.spec`, gives every segment's duration and easing
(rests and fades are not eased). A key may rest as long as it says (`Pacing.holds`, filled from a
motion's `MotionKey.rest`): its own rest wins over `firstHold` and `lastHold` too, and a key
without one rests `firstHold` on key 0, `lastHold` on the last key and `hold` on any other
(`Pacing.restOf`). Durations are rationals (`Rat`): the start of every segment, the
cycle and the key times are exact, and the order of the segments, their durations and easings,
the tiling of the cycle, the key times from 0 to 1 and the segment found at a time are theorems
(`PILean/Anim/TimelineProofs.lean`, [`PROOFS.md`](PROOFS.md)). Floating point begins with the
eased progress through a segment: `Easing.eval` solves the cubic Bézier of SMIL's `keySplines`
(and CSS's `cubic-bezier`) for its parameter by 64 halvings and has its control values clamped
into `[0, 1]`, so it never overshoots.

A segment can be divided into parts (`Timeline.divide`, `Segment.divide`), each given by the
fraction of the segment's time where it ends and its easing: a step sampled for a morph, and a
step or a rest cut at the ends of the windows of its fades (below). `Timeline.divide` makes the
ends sound first (`Segment.normalize`: each raised to the one before it, kept in `[0, 1]`, the last
`1`), so for any parts the divided segments tile the cycle as the segments did and none lasts less
than zero (`Timeline.divide_tiles`, `Timeline.divide_dur_nonneg`). That repair would hide a writer
that gives wrong ends, so the writer does not rely on it: every segment whose parts are not
already sound (`Segment.sound`: ends that never decrease, lie in `[0, 1]` and end at `1`) is an
error of the motion (`unsoundSegments`, `unsoundProblems`) that stops it at every check level, as
a fault of the writer, not of the author. The check runs before anything else is done with the
parts: a motion so divided is laid out on its base timeline undivided
(`MotionDivision.soundOn`), and its plan is not checked further, since unsound parts have no
bound on their number (a part of a step that ends before it starts would be halved by
`easedParts` into `2 ^ 16` refused parts; it is not halved). The timeline of a motion whose
division is sound is `base.divide parts` (`MotionPlan.divideSegments_fst`,
`Motion.timeline_eq_of_sound`), and so is that of every motion whose SVG is written
(`Motion.timeline_eq_of_svg`). On a motion's sound division the repair changes nothing
(`Timeline.normalize_of_sound`, `Timeline.divide_of_sound`): the timeline a motion's SVG is
written on is divided into exactly the writer's parts. Of a picture of panels, what is proved is
that its shared timeline is its base timeline divided by some parts
(`MotionPanelsReport.timeline_divide`), not that they are the writer's. Both tile their cycle
(`Motion.timeline_tiles`, `MotionPanelsReport.timeline_tiles`); the tests check that every golden
and test motion is divided soundly. Proved: the tiling, the durations, and that sound parts are
kept as they are. Checked at run time, not proved: that the parts `divisionOf` gives are sound
(a change to it that reversed its ends is reported as an error at once and fails the tests), and
that the phases it gives at the parts' boundaries are those of its parts (by construction; the
writer-against-baker check and the tests of opacities and angles at the boundaries hold it).

A part of a step keeps the step's eased motion exactly: its easing is the part of the step's
curve between the parameters where its first coordinate is the part's ends (`Easing.part`, de
Casteljau's construction on the curve's blossom), scaled into the unit square, so the values
written at the part's ends and SMIL's interpolation between them give the eased value of the whole
step at every moment. Steep curves have parts whose scaled control values leave `[0, 1]`, which
SMIL would clamp into another curve: on a grid of twentieths of a step, `0.83 0 0.17 1` refuses 6
of the 210 parts, `0.87 0 0.13 1` 30 and `0.85 0 0.15 1` 16 (`[0, 0.6]` of the first, for one).
A refused part is halved, and each half divided so in turn (`easedParts`), at most
`maxEasedDepth` (16) halvings deep: a smaller part of a curve is nearer a straight line, whose
scaled control values lie inside `[0, 1]`. On that grid, the curves the tests try (those three,
`0.76 0 0.24 1`, the standard curve and `0.25 0.1 0.25 1`) need one halving at most. On the
grid of hundredths (every part between two hundredths of a step, 5050 parts), the thirteen
curves measured below need one halving at most, except the steepest, `0.9 0 0.1 1`, which
refuses 1164 of those parts and needs two. A part still refused at the last depth is drawn
without easing and is an error of the motion. The value at every boundary the halving adds is
the step's eased value there, as at every other boundary.

The control values are written to six decimals (`Smil.splineText`, each within `5e-7` of its
value; a value with fewer decimals, such as the standard curve's `0.42 0 0.58 1`, is written with
those). The error this leaves is measured, not proved, on two grids of parts (each part halved
where refused, 21 points in each part), over thirteen curves: the six above, CSS's `ease-in` and
`ease-out`, the in-and-out curves `0.37 0 0.63 1`, `0.45 0 0.55 1`, `0.65 0 0.35 1`,
`0.68 0 0.32 1` and the steepest tried, `0.9 0 0.1 1`. On the grid of hundredths of a step (every
part between two hundredths, 5050 parts), the written pieces are within `2.85e-6` of the step's
change (the steepest curve; `1.33e-6` at most for the curves that refuse no part, `8.2e-7` for
`0.45 0 0.55 1`); on that grid, a turn of less than a whole turn is within `1.03e-3°` of its eased
angle, and a point at radius `R` pixels within `1.8e-5 R` pixels of its place: `0.018` px at a
radius of 1000 pixels, a third of the browser checks' `0.05` px. A window can end anywhere, not
only on hundredths; nearer ends were not measured. The tests check the grid of twentieths (210
parts) on six of the curves and require `1.6e-6` there (measured at most `1.53e-6`). At four
decimals the same parts would be off by up to about `7.5e-5` of the change.

`PILean/Anim/Smil.lean` writes SMIL animation elements on a timeline: `animateRotate` (values
`θ cx cy` of an `animateTransform` of type `rotate`), `animateTranslate`, `animateOpacity`,
`animateD` (a morph between paths with the same commands, checked with `interpolable`) and
`seamOpacity` (the fades of the motion layer). Each is first a `Smil.Track` (values at the
boundaries, key times, one easing per interval) and then an element; a builder gives `none` for a
cycle that is not longer than zero. Every element has the same timing (`smilTiming`: the cycle as
`dur` to the microsecond, the key times to eight decimals, one spline per segment,
`calcMode="spline"`, indefinite repetition, `begin="0s"`), so all the animations of a document run
on one clock; `Smil.clockProblem?` checks a whole tree for that. The values are written at the
segment boundaries, a rest repeating its value under the identity spline `0 0 1 1`. The builders
write no static `transform`: a transform is only ever the animated value of an `animateTransform`
that `group` places, alone, in a `g` without attributes, and only `transform`, `opacity` and `d`
are animated, so the inline dark-theme rules, which restyle colours, keep working
(`Smil.invariantProblem?` checks a tree, and also refuses `gradientTransform`,
`patternTransform`, a `style` with a transform, and `additive` or `accumulate`). An actor turned in
several steps sits in one group per turn with the earliest turn innermost, so that every centre is
a point of the page (`Smil.nest` builds the chain in that order); `turnAngles` turns exact fractions
of a full turn per step into the angles after each key, and `uprightAngles` gives the
counter-rotation that keeps a label upright about its anchor.

A segment of length zero would give two equal key times in a row. `Smil.Options.gap` (default
`1/10000` of the cycle, at least `10⁻⁷` when above zero, at most `1/(2m)` for `m` intervals)
keeps consecutive key times that far apart: a time too close to the one before it moves later,
then one too close to the one after it moves earlier, so the first stays `0`, the last `1`, and
only times next to a short segment move. The written key times are proved to start at `0`, end at
`1`, lie in `[0, 1]` and increase strictly; a gap of `0` writes equal key times as they are.
`Smil.valueAt` computes the value of an animation element at a time as SMIL defines it and refuses
what SMIL makes an error (key times that do not start at `0` or end at `1` or decrease, counts that
disagree, spline values outside `[0, 1]`, a `dur` that is not a positive clock value), so tests
compare what a document shows with what the timeline means without a browser; key times written to
eight decimals move an angle by less than `1e-5` degrees on the tests' 22.6-second cycle.

### Motions of plane figures

A `Plane.Motion` (`PILean/Plane/Motion.lean`, `MotionPlan.lean`, `MotionOutput.lean`) animates a
plane figure through exact key frames: key `k` is a `Plane.Figure` (exact data, as any figure), and
each step between two keys says what its *actors* do (`MotionStep`, `Move`): an actor is a top-level
item with an id (`Item.actor`), which turns about a centre by an exact fraction of a full turn
(`Plane.Exact.turnAbout`), slides (`Plane.Exact.slideFromTo`), appears, vanishes or morphs.

*What is exact.* The key frames are the figures as written, drawn by the plane figures' own
pipeline in one view (`commonViewWith`, so nothing rescales during the loop; the view holds what
the turns sweep, `Motion.sweptItems`, and a check keeps every layer inside the picture while it
moves, `boundsProblems`), an actor's automatic labels placed as on the first key where it appears:
the stills (`Motion.keyFigure`) are those drawings, byte for byte, and no still or raster is
derived from the animation. The timing is the exact rational `Anim.Timeline` of the steps.

*What the checks promise.* The arrival check compares the actor in key `k`, carried by the declared
turn or slide (applied in floating point to the page points that fix its drawing, `anchors`: a
point, the ends of a segment, a circle's centre, a polygon's vertices, the ends of an arc, a label's
point), with the actor in key `k + 1`: the same leaves in order, of the same kinds, looks, texts,
placements and metadata, radii and every anchor within 0.01 px. It does not determine the direction
or the number of revolutions of a turn (for a turn by `1/5`, `6/5` and `-4/5` land too; a turn by a
whole turn or more is an error unless the step sets `allowFullTurns`), says nothing about what the
turn leaves alike (a disk centred on the turn's centre, a whole turn: a note says so), and does not
tell a slide from a turn with the same end points; for a single point and an angle that is not a
whole turn, the centre is determined. A polygon whose vertex list is the same after a symmetry turn
is refused (the next key lists the turned vertices in the turned order). A move that misses its key
is an error and is not animated as that move. The stronger guarantee is the rest check
(`Motion.restProblems`, part of `Motion.problems` for every motion): at the middle of every key's
rest the whole baked drawing, every path and every text in order, must be the key's still within
0.05 px (plus `5.5e-4 r` for a path of half-width `r`, the most two cubic approximations of one
circle of radius `r` differ, since a turned circle is not drawn by the same cubics as the next key
draws it; a text also unturned within `1e-4` radians); this bounds what the per-step tolerance adds
up to along a chain, and catches a wrong upright position or stacking order. The comparison is
between outlines: it does not see the phase of a dash pattern, so a dashed circle turned about its
own centre passes while its dashes move. The writer is checked against the baker for every motion
too (`Motion.writerProblems`): at the middle of every rest and every move, the written picture, read
with `Smil.valueAt`, must show what the baker draws, which checks what the baker never reads, such
as the angles of the counter-rotations. A key that draws its layers in another order than the
earlier keys is an error. An item without an id that changes between two keys is crossfaded with a
note; an actor that changes without a declared move, leaves without `vanish`, comes without `appear`
or has a morph that cannot be interpolated, an empty title, and neither a description nor a caption,
are errors under `checks := .fail`, the default, under which `Motion.svg?` and `Motion.animation?`
give the errors instead of the picture. `Motion.report` computes the keys, the plan and the problems
once, for all the checked outputs. The names that end in `Unchecked` (`Motion.toSvgUnchecked`,
`figureAtUnchecked`, `toAnimationUnchecked`) write whatever the problems say, for tests and tools.
An actor's recorded incidences (`Item.incident`) describe a key, not the drawing: two keys draw an
item alike, and a move carries it, whatever its records and their words in its title
(`Item.baseForm`); a layer whose records change between its keys is written without them, and the
stills keep each key's. Every key passes the layout checks as drawn; an automatic label of an actor
keeps its first key's placement on the later keys, where it must pass the checks too. Lines and rays
(drawn to the edge of the page) cannot turn or slide; a segment can. Labels and point markers keep
their look and ride the turns upright; ticks, angle marks and every other element turn with their
actor (a tick marks a direction, and the next key draws it turned).

*What the browser interpolates.* The animated SVG (`Motion.svg?`) writes every drawable part of
the motion once (a *layer*: an actor for as long as its steps carry it, an item without an id for
as long as the keys draw it alike) and moves it with SMIL on one clock: each turn is the
`animateTransform` of type `rotate` of a group of its own, the earliest turn innermost, so that
each centre is a point of the page and the browser draws true circular arcs; each slide is one of
type `translate`; labels and point markers sit inside a counter-rotation about their anchor by
minus the angle so far, so that they ride the turns upright; fades animate `opacity` and morphs
`d` (between drawings whose paths have the same commands, else the two crossfade). Between the
keys the browser computes the eased angle, offset, opacity and path data: that is floating point
in the browser, checked in Chromium. Actors that move alike in every step share one chain of
groups (a rigid body of many items is one chain), and consecutive layers shown on the same keys
share one opacity animation (points that appear together are one animation). Every group with an
actor carries `data-pilean-actor` and `data-pilean-anchor`, and every group of upright leaves
`data-pilean-upright` (a point's marker and its label, siblings with one anchor, share one
counter-rotation), so that tests can find them. The root has `role="img"` and the motion's
title, and a description with the captions; the poster key's still is inside, shown instead under
reduced motion. Only `transform`, `opacity` and `d` are animated and no static transform is
written, so the inline dark-theme rules keep working.

*The baked frames.* `MotionPlan.figureAtUnchecked` draws the same plan on the vector canvas at a
time: every layer's shapes turned and slid by its chain's transform then (labels and markers
translated only), at its opacity, with the values the SVG writes (rounded as written) at the key
times it writes; `Motion.animation?` makes it an `Animation` for APNG and GIF. What pins what is
listed in [`PROOFS.md`](PROOFS.md): the stills are the keys; the baker is the stills at every rest
(`Motion.restProblems`, every element); the tests read the written tree with `Smil.valueAt` and
require as many actors and upright groups as the plan declares, each anchor, opacity and whole
transform where the baker has it (`1e-6`), at 50 times, and compare the baker with the model
computed apart from the plan (`1e-3` px); `tools/motion-browser-check.py` checks in Chromium that
each key's rest is the key's still up to antialiasing (every channel of every pixel within the range
of the other picture's pixels at most one pixel away, widened by 40; this sees a label moved by
about 2 px or more) and at its positions (every actor and every label's anchor within 0.05 px), that
a quarter, a half and three quarters of each turn lie on the turn's circle (0.05 px) at the eased
angle (0.5°), that labels and markers are not turned (0.01°) and are all there, that reduced motion
shows the still and switching it off again shows the running clock (switched on inside one key's
rest and off again for a moment inside a later key's rest that certainly draws another picture, from
the rests' ends in the expectations; the check fails when the two moments draw the same picture,
since a frozen picture would then pass), that every appearance and disappearance has, before, in
and after its window, the opacity the plan has then (so a mark that never fades in fails), and
that the picture plays. A golden fixture with a first
hold of 2 seconds (`motion-long-hold`, written for the browser check only) is the case where fixed
moments would both fall in the first rest.

A morph is interpolated in the page's coordinates, so it must come before any turn or slide of its
layer (a later one starts a new layer, crossfaded). With figures between its keys (`Motion.between`)
a morph is sampled at `morphSamples` intervals: interval `i` ends at the time where the step's
easing has done `(i + 1) / n` of the step (`easedTime`), and every animation's value there is the
exact fraction `(i + 1) / n` of its change, so every animation of the step, turns included, follows
the eased motion piecewise linearly, within `1 / n` of its change, on one clock. Each interval is
written with the identity as the curve `1/3 1/3 2/3 2/3` (`straightEasing`), whose first coordinate
is its parameter, not as `0 0 1 1`, which is the same straight line but whose first coordinate has
no slope at its ends: Firefox solves that curve's parameter only to about `6e-3` of the interval
(a slide across a sampled step measured 0.23 px off its place). For a turn the
deviation is a gap in timing along the arc, not off it: the item stays on its circle and is ahead or
behind the eased angle by at most `1 / n` of the turn; measured, a quarter turn is within 5.79° of
the eased angle with 4 samples, 2.92° with 8 and 1.45° with 16, and a fifth of a turn within 1.16°
with the default 16. The plan (`MotionPlan`) holds every animated value as a function of a phase (a
key, or a fraction of a step) and is computed in a drawing environment on a given timeline
(`Motion.planOn`; `Motion.planIn` on the motion's own), so that a picture of several panels lays out
each motion in a frame of its own on one shared timeline (below).

### Rests of their own, fades in part of a step or a rest, keys that are not stills

A mark that announces the next move (a ring at the centre of the next turn, an arrow of its sense)
should appear while everything else stands still, stay through the move and go after it, without
lengthening the loop and without stills that show a transition rather than a state. Three
features of a motion give this, all declared per key and per step (`MotionKey` in
`Motion.keyOptions`, empty or one per key; `MotionStep.windows`):

* **A rest of its own.** `MotionKey.rest` is the length of the rest on that key, which wins over
  the pacing's (`Pacing.restOf`: the key's own, else `firstHold` on key 0, `lastHold` on the last
  key, `hold` on any other). It must be longer than zero (an error otherwise): every key is shown,
  and checked, in its rest.
* **Fades during a rest.** `MotionKey.fades` lists actors that appear or vanish during the rest on
  the key, each in a `Window` of the rest (its edges a fraction of the rest's time, or seconds after
  its start or before its end). A key's figure is the picture at the *end* of its rest, after its
  fades: an actor that appears during the rest on key `k` is in key `k` and not in key `k - 1`;
  one that vanishes is in key `k - 1` and not in key `k` (so none vanishes on key 0); the step
  from key `k - 1` arrives with the first absent and the second still there. The still of a key is
  therefore the state a reader studies, the mark of the next move already shown. The rules, each
  an error: an actor fades at most once in a rest; it does not move in the step before the rest
  (it is drawn as key `k - 1` draws it until it has gone, and no key would show where a move took
  it); its window lies in the rest, its end after its start; the rest goes on after the last fade
  ends, for at least `minStillPart` (0.1 s: the browser checks read a key there, in WebKit
  free-running only when that part is longer than twice the readings' jitter, measured at 36 ms,
  plus 20 ms), so that the key is shown still there; and windows in one rest are apart or the same, across
  the panels of a picture too, because each part of the rest between two ends of windows is one
  interval of the shared clock, a fade's part eased with the pacing's easing and any other part not
  eased. The key is shown still in the last part of its rest (`Timeline.stillPart?`): the rest
  check, the poster's time and the expectations' rests use its middle.
* **Fades in part of a step.** `MotionStep.windows` gives the window of an actor's appearance or
  disappearance in its step. Only fades: a turn, a slide or a morph runs through its whole step
  on the step's easing, because one interval of the clock has one spline for every animation in
  it, and a turn in part of a step would need an easing of its own beside a whole-step turn in the
  same intervals. The step is cut at the ends of its windows (across the panels of a picture,
  every panel's), each part eased as that part of the step is (`Easing.part`), so a turn in the
  same step follows its eased angle exactly and a fade in a window is eased as that part of the
  step is (in the first 0.3 s of an eased turn it eases in only). The rules, each an error: one
  window per actor in a step, on its appearance or disappearance, inside the step, its end after
  its start, and none in a step sampled for a morph (`Motion.between`), whose parts are not eased.
* **Keys that are not stills.** `MotionKey.still := false` marks a key that the motion passes
  through: it takes part in the timeline (it rests, as its own `rest` or the pacing says), in the
  arrival checks, in the rest check and in the browser checks of positions, and is recorded; it is
  not written as a still (no `-key-k` files: the other stills keep their key's number, so a
  motion's file names do not change when one key stops being a still), not listed in the grid of
  stills, the contact sheet or the figure page's stills, and not counted in their numbering (`Step
  k of N` counts the stills). Its caption is not needed (one that is not empty is a note, since it
  is not shown). The poster must be a still: an error, and the outputs stop at every level. The
  step table still lists every step, with a row of its own for the rest on a key that is not a
  still or that has fades (`Rest on key frame 3 (not a still)`, its duration and its fades with
  their windows): merging the steps around such a key would hide which move happens when.

The case of a mark that announces each turn: the rest on key 1 lasts 0.9 s; in it the ring at `A`
(the centre of the turn just done) fades out in the first 0.2 s, the ring at `B` (the centre of the
next turn) fades in over the next 0.2 s, and the triangle stands with the ring at `B` for 0.5 s;
the ring at `B` fades out in the last 0.3 s of the turn about `B`:

```lean
keyOptions := #[{},
  { rest := some (9 / 10),
    fades := #[("mA", .vanish, .seconds 0 (1 / 5)), ("mB", .appear, .seconds (1 / 5) (2 / 5))] },
  {}]
steps := #[{ moves := #[("T", turnAbout a (1 / 4))] },
  { moves := #[("T", turnAbout b (1 / 4)), ("mB", .vanish)],
    windows := #[("mB", .last (3 / 10))] }]
```

The rings need no keys of their own: key 0 shows the ring at `A`, key 1 the ring at `B`, and the
stills are one per state. The golden motions `motion-announce` and `motion-panels-announce` (the
same in two panels, with a narrow rendition, a key passed through that is not a still, and a point
that appears in the first 0.3 s of a turn) and the example site's `announceTurns` and
`announcePanels` show all of it.

The alternatives rejected: more keys with short rests (each fade a step between two keys), which
makes a pause a hand-over and multiplies near-duplicate stills; fades in a step only, reaching
back into the rest before it, which leaves the key's still without the mark that announces the
move; and a key's figure as the picture when its rest begins, which does the same.

*As written.* A layer's opacity is given at every boundary of the divided timeline from the phase
there (`MotionPhase`: in a rest, the fraction of the rest done; in a step, the fractions of its
time and of its change done), with its fades (`LayerFades`): in a rest, `0` before the window of an
appearance and `1` after it; in a step, the step's progress through the window. Consecutive layers
with the same opacity at every boundary share one opacity animation (layers shown on the same keys
without fades of their own have it).
Only `opacity` is animated for a fade, on the one clock; the reduced-motion rule and the stills are
untouched.

*Recorded.* A motion with a key that is not a still records its stills (`MotionSummary.stills`:
`;stills=0,1,3` at the end of the source record's value, `"stills": [0, 1, 3]` in the manifest;
neither is written when every key is a still), and the manifest requires the SVG and PNG of exactly those keys at each width. The page data
gives each still's key (`MotionData.stillKeys`) and every rest (`MotionData.rests`).

### Motions as panels on one clock

A `Plane.MotionPanels` (`PILean/Plane/MotionPanels.lean`) puts several motions side by side (or one
above another) in one `<svg>` on one timeline: the traditional view of a construction beside the
same construction in another frame, both moving at once. Each panel is a `Motion` with its own key
figures, steps and moves and its own view, under a title; the captions, the pacing, the title and
description and the level of checks are the picture's.

*One timeline.* All panels have the same number of keys, and step `j` of the picture is step `j` of
every panel. The step is idle only when every panel's step is idle; otherwise it lasts as long as
the longest kind of move any panel makes in it (a panel without moves idles while the others move),
unless the picture gives the step a duration or an easing of its own (`MotionPanels.timing`). A
panel's step may not set its own duration or easing: one step has one duration. A morph sampled in
one panel (`Motion.between`) divides the step for every panel at the same times, so the other
panels' turns there follow their eased motion piecewise linearly, as they would in a single motion.
Panels that sample one step in different numbers of intervals are sampled in their least common
multiple (at most 1024), which keeps every panel's own samples, when each panel's figures between
its keys answer at the fractions of that multiple (`Motion.stepSamples` carries the number to the
panel). When one does not, the step is drawn unsampled: each morph interpolated directly between its
keys, or crossfaded where it cannot be; that is an error under `.fail` and a note saying so under
`.warn`. Every panel is laid out on the shared timeline (`Motion.planOn`), so every animation
element of the picture has the same timing; the panels are in phase by construction, and the browser
check confirms it at every rest and at three points of every move.

*Common and independent scale.* Side by side, each panel gets a share of the width: the shares given
(`shares`, for a larger right panel), or under the common scale the least widths at which the panels
fit at one scale (found by bisection on the scale), or under independent scales the widths of the
panels' own key figures. Under `PanelScale.common` every panel is drawn at the smallest of the
scales at which each fits its share (`Frame.fit` of its reaches), and centred again at that scale,
so a unit length is as long in every panel; under `PanelScale.independent` each is fitted on its own
(a zoom panel). A panel's reaches are those of its keys and of what its turns sweep
(`Motion.sweptItems`), as for a single motion, so that nothing turns out of it; a panel whose keys
set a view of their own (a zoom) keeps that view, and what turns out of it is an error. The panels
side by side are as tall as the tallest needs, their content centred; stacked, each is as tall as it
needs. Because a panel's view is the union of all its keys (and sweeps), a panel can show empty room
at some keys (the golden picture's right panel is empty along its bottom at key 0 and filled there
at key 2): that is the price of one view through the loop, not slack the layout could trim. The
title band above the panels is the style's panel title size and title gap; a title wider than its
panel is made smaller, down to three quarters of its size (`titleFit`, measured by the style's text
engine), and one still too wide is an error, so titles never run into a neighbour. A gap below zero
(panels overlapping) is an error. A panel is placed by moving the origin of its frame on the page
(`shiftEnv`); nothing is wrapped in a `transform`, so the invariant of the SMIL builders holds for
the whole picture. A line or a ray in a panel is refused, since it is drawn to the edge of the whole
page, not of its panel.

*The narrow rendition.* With `narrowWidth`, `MotionPanels.narrow` is the same picture with its
panels stacked at that width (at one scale if the picture asks for it), checked and written as a
picture of its own.

*Ids and stills.* Every id, reference and `data-pilean-actor` of panel `i` carries the prefix `p{i +
1}-`, and the poster's ids `poster-p{i + 1}-`, so that panels may use the same actor ids; each
panel's moving picture is a group marked `data-pilean-panel`. The report checks that every id of the
document is distinct (`idProblems`). A picture's own prefix (`MotionPanels.idPrefix`, and
`Motion.idPrefix` for a single motion) goes before all of them, so that several pictures can be put
inline in one page; empty by default, which leaves every output as it was. Key `k` of the picture is
the composition of the panels' key-`k` stills (each panel's `Motion.keyFigure`, as laid out, drawn
in its shifted frame) under the titles; each panel's own key figure stays available
(`MotionPanelsReport.panelKeyFigure?`), and `stepRows` lists every step with its kind, duration and
every panel's moves, for a table of steps. A picture's stills carry the same ids as its moving
picture: a page that shows both inline gives them prefixes of their own.

*Checks.* Every check of a motion applies to each panel on the shared timeline and is reported with
the panel's name: arrival and the step rules, the layout checks of its keys, the stacking order, the
rest check of its whole drawing against its stills, its writer against its baker, and that nothing
leaves its panel while it moves (every layer drawn at eight times through every move, every point
within 0.5 px of the panel's box; the same check keeps a single motion inside its picture). Then the
picture's own problems: panels with different numbers of keys, captions that are not one per key,
sampling the panels disagree on, two panels with one title, a gap below zero, a panel whose content
or title does not fit its share, a panel's own step timing, a line or a ray in a panel, panels on
different backgrounds, an id twice in the document, a missing title or text alternative. Last come
the composed picture's rest check against the composed stills and its writer against the composed
baker; these run only for a well-formed picture with no error so far, and otherwise a note says that
the picture was not checked as a whole, so a picture written under `.warn` despite errors says so.
`.fail` is the default, under which `MotionPanels.svg?` and `animation?` give the errors instead of
the picture.

### Outputs of a motion

`PILean/Trust/Motion.lean` makes a motion, or a picture of panels, a figure of the build
(`@[figure illustration]` on a `Plane.Motion` or a `Plane.MotionPanels`). The outputs read a
*checked motion* (`CheckedMotion`), made only from a motion or a picture of panels
(`Motion.checked`, `MotionPanels.checked`, which compute its report; the constructor is private): the animated SVG of the checked route
(`svg?`, never a route that ends in `Unchecked`), the key stills ready-made (`MotionStill`), the
captions, the poster, the cycle, the table of the steps, the check level and the problems.
`ToCheckedMotion` says which report a type is checked by; `motionOutputs` writes the files. For a
motion declared as `d` with `n` keys the files are:

| Suffix | Formats | What it is |
|---|---|---|
| (none) | SVG | the animated SVG; for a page also its body without the file's own reduced-motion `style` and poster group (`MotionData.live`), the stills with their captions and the step table (`Output.motionPage`) |
| `-poster` | PNG, PDF | the poster key's still |
| `-keys` | SVG, PNG, PDF | the contact sheet: the title, then every still at its own size in a grid with its caption wrapped below it (`sheetOf`, one drawing, written like a frame of an explorer; its SVG with a `title` and a `desc` listing the captions); for print, PDF and the LeAnTeX path |
| `-key-k` | SVG, PNG | the still of key `k`, for every key `k` that is a still (every key, from 0, unless some key is not one): for a motion, byte for byte the files of `Motion.keyFigure k` (through `ExplorerFrame.ofPlane` and `stillOutputs`); for a picture of panels, `keyStillSvg k` and `keyStillPng k` |
| `-narrow`, `-narrow-key-k` | SVG; SVG, PNG | the narrow rendition and its stills: a picture of panels with a `narrowWidth` (stacked panels); a single motion has none |
| (none) | APNG, GIF | the baked frames, only with `MotionFigure.rasters` |

The grid has as many columns as fit in 800 pixels (two stills of 360 pixels), then as few as keep
the number of rows, so the rows are filled evenly; printed across a page of 6.5 inches its
14-pixel captions are about eight points tall. A stopped motion (an error under `fail`; at every
level, a motion that is not well formed, an id written twice, panels with different text engines)
renders none of the files, and gives no inline picture and no page data; a narrow rendition is
also stopped by its own errors. Every output records the motion (keys, cycle, captions, check
level, errors left) in its source record and the manifest (`docs/TRUST.md`, "Motions"). A picture
of panels uses one text engine, so that its stills and its sheet are drawn with it. The dark twin
of a motion, for a site with a dark theme, is the same outputs of `Motion.withStyle d`
(`MotionPanels.withStyle d`) with `d` the dark twin of `Motion.style` (`MotionPanels.style`): the
stills and the sheet are drawn by the same routes in that style, with no drawing code of their
own.

### A motion shown in a page

The Verso adapters (`verso/`, `verso/manual/`) show a motion inline wherever `:::figure` names one
(`PILeanVerso.motionHtml`, `PILeanVerso.motionCss`), with the *page player*: controls below the
picture, run by one small script of the site. Without the script the picture still plays and its
stills are still there.

* **The film.** What the player must know of an animated picture is a `PILeanVerso.Film`, whatever
  made the picture: the moving picture and its narrow rendition (`InlineSvg`), every animation of
  which runs on the clock of its `svg` element and lasts `duration`; the part of the cycle
  the scrub bar covers (`first`, `last`); the steps (`FilmStep`: a name, the moment `time` at which
  the picture is the step's still, the moment `start` from which its caption is shown, the caption,
  the suffix of its still's files); and the poster's moment and still. Times are exact.
  `Film.problem?` says why a film cannot be shown; such a film fails the build. `Film.ofMotion` is
  the film of a motion: its steps are the keys that are stills, a step's moment is the middle of
  the part of the key's rest in which it is shown still (`Timeline.restTime`), its caption is
  shown from the end of the rest on the still before, while the picture moves to it, and the bar
  leaves out the fades of the seam, where the picture is empty. `FilmStep.ofPauses` makes the
  steps of a film that has pause points only, and `Film.ofWeb` is the film of a scene
  (`docs/design/scenes.md`, "A scene in a page"). A film loops, or is played once (`loops := false`):
  then
  every animation has `repeatCount="indefinite"`, or every one has `repeatCount="1"` and
  `fill="freeze"`, and a film with both, or with those of the other kind, is refused
  (`Film.problem?`; on a built page, `markup_check.py`). `filmHtml` writes the markup of any film. All of it
  is the adapter's: the figures' files and fingerprints do not depend on the player.
* **The player.** `playerHtml` writes, after the stage, the group `div.pilean-player` with the
  attribute `hidden`: play and pause, a scrub bar (a slider over a drawing of the bar with a mark
  at each step's moment), previous and next step, replay; under them the captions of the steps, in
  one cell of a grid, the current one shown, so that the page keeps its place when the step
  changes; and a polite status region. `pilean-player.js` shows the controls, marks the motion
  `pilean-player-live` and drives the clocks of both renditions with `pauseAnimations`,
  `unpauseAnimations` and `setCurrentTime`. It changes nothing inside a picture, writes no markup
  and no style, asks for nothing over the network, and handles captions as text only. A film
  starts when half of it is in view (or it fills half of the window) and pauses when less than a
  quarter is, or when the page is hidden; a film the reader paused stays paused. Previous and next
  stop at a step and say its caption once; nothing is said while a film plays. A click on the
  picture plays and pauses. In the player, space plays and pauses, the arrows go a step back and
  on, and on the bar they move a little, with Home, End and Page Up and Page Down (a step); keys
  with Ctrl, ⌘, Alt or Shift are left to the browser, and Tab goes through the five controls and
  out. The last moment of the cycle is its first one again, so the bar stops a millisecond before
  it. While motion is off (the page's `data-motion="reduce"` or the reader's reduced motion, both
  watched) a film waits on its poster and moves only when the reader plays it. In print the
  controls are away and the stills are shown. Only a site that shows a motion carries the script
  and `pilean-player.css` (`traverseFigureWith`).
* **A film that is played once.** Its controls have the attribute `data-once`. The animations freeze
  on the last picture, exactly, and the player pauses the clock there, at `last`, the end of the
  film. A time set before it makes the animations active again, so the film can be scrubbed and
  stepped back from its end. The film is then as one the reader paused: coming back into view or switching
  motion on does not start it. Play, a click on the picture and replay start it over from `first`.
  Its steps are not counted around: next goes from the last step to the end, and previous from the
  end to the last step. Where only the player's script is blocked, the film plays once from
  the page's load, whether it is in view or not, and stays on its last picture; motion off shows the
  stills.
* **Formulas in captions.** A part of a caption between dollar signs is a formula (`captionRuns?`),
  as in PILean's own text. The document typesets it (`Formulas`, `DeclStyle.formulas`): in the
  Manual genre a `code` element `math inline` for Verso's KaTeX, in a Blueprint the markup of the
  formulas of its text, typeset when the site is built, or for the page's KaTeX where the Blueprint
  or LeAnTeX does not do so. Beside a formula that a script typesets are its words
  (`formulaWords`, from LeAnTeX's MathML: `x²`, `(a + b)/2`), and the stylesheet shows the words
  until the formula is typeset, so a page without scripts has no TeX. The status region has the
  whole caption as words (`data-say`). The source is escaped text wherever it is written, and KaTeX
  runs without trust, so that a formula can add no link, picture or script. A dollar sign that
  closes no formula leaves a motion's caption as text; in a film whose steps say that they have
  formulas (`FilmStep.math`) it is an error.
* **Markup.** A wrapper `div.pilean-motion` with the attribute `data-bp-motion` (what the Verso
  Blueprint motion switch looks for) holds the *stage* and the *stills*. The stage is a focusable
  group named "Figure N, animation". It holds the moving picture (`MotionData.live`) as an inline
  `svg.pilean-motion-live` named by the figure's text alternative and, for a picture of panels with
  a narrow rendition, the narrow one's beside it; both are in the page from its load, since an
  `svg` inserted by a script would start a clock of its own. Over them lies the poster key's still
  (`span.pilean-motion-still`, hidden from assistive technology): the poster key's files, light and
  dark, the narrow rendition's as the source for small screens. After the stage come the player's
  controls and the ordered list of stills `ol.pilean-motion-keys`, named "The key frames of Figure
  N": each still as a picture of its files (`-key-k`, `-narrow-key-k`, the `-dark` twins that
  follow the page's theme; `k` its key, `MotionData.stillKeys`), loaded lazily, with its caption
  "Step k of N: …", where `k` counts the stills and `N` is their number (a key that is not a still
  has no step here). Each picture's `img` carries the wide file's `width` and `height`, and its
  `source` for small screens the narrow file's own, so a lazy still reserves the box it is drawn in
  at every width (a `source` without them would leave the wide file's box until the narrow file
  loads: measured, a box 203 pixels tall becoming 668). Assistive technology reads the picture's
  text alternative, the player's controls, then the list once; with motion off and no player the
  stage is hidden from it and only the list is read. The moving picture gets no declaration links:
  without the player, hovering or focusing it shows the still instead, so they could not be
  reached.
* **Caption.** Where the player does not run, a motion's caption ends with a quiet note:
  "Animation; a still replaces it while you point at it or focus it, or after a click or tap until
  you click elsewhere." (`PILeanVerso.motionHintText`, both adapters; hidden by the player, while
  motion is off and in print). The still covers the picture; it does not stop the clock, so when
  the still goes the picture is where its clock has got to. On a Blueprint site the note is
  followed by the switch's link, "Animations can be turned off in the page menu."
  (`PILeanVerso.motionLinkText`), which the Blueprint shows only when its script runs.
* **Text alternative.** The directive's `alt`; where the Blueprint adapter takes the doc string
  instead, its first paragraph without code marks, so the name read aloud has no markup.
* **Ids.** Every id, reference to an id and `data-pilean-actor` of a moving picture gets a prefix
  made from the figure's anchor (`<anchor>-motion-mw-`, and `-mn-` for the narrow rendition), so
  several motions, their renditions and other inline pictures share a page; the stills are
  pictures of files and add no id.
* **Theme.** The moving picture's own `style` element restyles its light colours under the page's
  dark theme (`themeCss`), as for any inline picture; only `transform` and `opacity` are animated,
  so the restyling holds while it moves.
* **What is shown without the player** (its script blocked, or scripts off). Motion on (the
  default): the moving picture; the stills' captions stay in the accessibility tree, visually
  hidden, their pictures not drawn. Hover (on a device that hovers, `@media (hover: hover)`, so a
  tap on a phone does not leave it stuck) and focus (the keyboard, a click or a tap; the stage then
  has a 3-pixel ring in `--pilean-focus`, more than 3:1 against the light and the dark page): the
  poster key's still in the picture's own box, so nothing around it moves; the moving picture is
  only made transparent, so its text alternative stays in the accessibility tree, and its clock
  runs on underneath. After a click or a tap the still stays, through the focus, until a click
  elsewhere moves the focus away, as the caption's note says. Motion off (the root's
  `data-motion="reduce"`, which the Blueprint's switch sets, or the reader's
  `prefers-reduced-motion: reduce`) and print: the stage is hidden and the stills are a grid with
  their captions. All of it is the stylesheet's alone (its rules leave out the motions that the
  player runs, `PILeanVerso.unplayed`). Where the browser says that scripts are off (`@media
  (scripting: none)`) the stills are a grid below the moving picture. Firefox stops the clock of
  every SVG picture when scripts are off: there the picture stands, over its stills. Small screens
  (560 pixels or less, the plane figures' breakpoint): the narrow rendition, and the narrow stills.
* **Why the poster under hover and focus.** Where the player does not run, pointing at the picture,
  focusing it or clicking it is the reader's way to stop the motion in the page without a script
  (moving content that starts by itself and lasts more than five seconds needs a way to pause, stop
  or hide it, WCAG 2.2, 2.2.2), beside turning motion off. The still shown is the poster key's,
  which makes the picture jump to another state when the pointer arrives in the middle of the
  cycle. The alternatives weighed: freezing the picture where its clock is needs
  `SVGSVGElement.pauseAnimations()`, a script, since no style rule pauses SMIL
  (`animation-play-state` reaches CSS animations only); dimming it, or laying something over it,
  leaves it moving, so it stops nothing; and the still of the key nearest the moment cannot be
  chosen by a style rule, which cannot read the SMIL clock: a CSS animation stepping through the
  stills beside it would be a second clock, started when its style applies rather than when the
  picture's timeline starts, drifting from it, and in the middle of a move no key is the moment's
  either. The poster stays: one chosen state, the same each time (the still that reduced motion and
  print show too), so the jump is to a known picture, and moving the pointer away shows the picture
  where its clock has got to. The caption's note says that a still replaces the picture, which is
  true of the poster, and names no step.
* **The grid of stills.** Its columns are sized from the stills' own width `w` (the poster key's
  still; the narrow rendition's on small screens), which the adapter knows from the files: each
  column is at least `3/4 · w` wide, rounded up to a pixel (`PILeanVerso.stillColumnMin`,
  `stillFraction`), or as wide as the grid when the grid is narrower, so no still is shown at
  less than three quarters of its width (text drawn at 14 pixels at 10.5 pixels or more) unless
  it fills the grid's width alone; and no still is drawn larger than its own width (its
  `width` attribute, the narrow file's from its `source` on small screens, with `max-width:
  100%` and `height: auto`, so a narrow rendition's still keeps its width on a screen of 400 to 560
  pixels and every still's box is known before its file loads; `width: auto` would leave it
  empty, no box at all, until then). The
  list carries classes for the widths, `pilean-stills-wN` and, with a narrow rendition,
  `pilean-stills-nM` (`stillColumnClasses`), defined by a `style` element after the list
  (`stillColumnRules`), so a page defines only the widths it uses and needs no `style` attribute
  (a content policy without `style-src-attr` keeps the columns); one rule (`stillColumnCss`)
  makes the columns `minmax(min(var(--pilean-still-col), 100%), 1fr)`, as many as fit.
  So a picture of two panels 720 pixels wide gets one column in a page column of 800 pixels and
  a picture of 320 pixels three; on a phone, two stills share a row only when each still keeps
  three quarters of its width.
* **Hiding.** A moving picture is never hidden with `display: none`, in print too: Chromium
  freezes a picture whose `transform` is animated when it is hidden with `display: none` and
  shown again, until the animation repeats, although its clock runs. Emulating print media
  showed it; a real PDF print did not, in testing, and the rule holds for both. The stage while
  motion is off and the hidden rendition are hidden with `visibility: hidden; position:
  absolute`; under hover and focus the picture has `opacity: 0`. The browser checks show the
  picture following its clock after each of these, and that the check notices `display: none`.
* **Layout.** The stage is as wide as the picture and reserves its box: hover and focus change
  nothing around it, and the hidden rendition takes no space. Turning motion off replaces the
  picture by the taller grid of stills, a change the reader asked for.
* **The figure's page.** The motion is shown without its list of stills (`pilean-motion-bare`:
  turning motion off without the player shows the poster's still in the stage), since the page
  shows them below, once: the standing (for a linked motion, what a theorem about a motion can
  state, `motionLinkedWords`), `MotionData.words` (with `MotionData.checkWords` for a motion not
  checked strictly), the table of the steps (each step's keys, its duration exactly, and each move
  with its panel, actor and `MotionMoveRow.words`, a crossfade marked, a fade's window given;
  before a step, a row for the rest on its first key when that rest has fades or the key is not a
  still, and one for the last key's rest likewise) and the stills with their captions, in a grid
  sized as above; the files (the animated SVGs, the stills, the contact sheet with its PDF) are
  listed with the others, and the contact sheet is among them only. The code comes after all of
  this, and on every figure's page code longer than 60 lines (`codeFoldAbove`, counted over the
  declarations' source lines) is folded in a `details` element, closed, whose summary says how many
  declarations and lines it holds; the summary is a tab stop with a 3-pixel focus ring.
* **Files.** A site writes a motion's outputs (`motionOutputs`) and, of the dark motion, only what
  its pages show: the SVG of each still at each width (`-key-k-dark`, `-narrow-key-k-dark`). So `7
  + 6 s` files for `s` stills with a narrow rendition, `6 + 3 s` without (`7 + 4 s` and `6 + 2 s`
  without a dark twin; `tools/site/page_check.py`, `motion_files`). The pages reference the
  animated SVGs (`data-pilean-file`, the moving picture being their body) and the key stills' SVGs;
  the PNGs of the stills, the poster's PNG and PDF and the contact sheet (SVG, PNG, PDF) are
  offered on the figure's page for download, for print and for TeX, and the manifest requires the
  SVG and PNG of each key at each width.
* **Checks.** PILean's site checks (`tools/site/`, "Site checks" in `verso/README.md`) check every
  motion a site shows against its files and in a browser: `motion_browser.py` as a page without the
  player's script has it, `player_browser.py` with the player, used with the mouse, the keyboard
  and touch.

## Open design questions

Each question has a current default, which the code follows until the question is settled.

1. **Text in SVG: outlines or `<text>`.** Outlines look the same everywhere and need no installed
   font, but are larger and not selectable; `<text>` is smaller and selectable. *Default:*
   outlines everywhere, since LeAnTeX's strings are LaTeX; with the lettering selected, `<text>`
   in SVG, outlines in PNG (and in SVG on request, `outlines := true`).
2. **Default text family.** *Default:* LaTeX labels in New Computer Modern set by LeAnTeX, drawn as
   outlines in SVG, PDF and PNG; with the lettering selected, the lettering in images and a system
   sans-serif stack in SVG.
3. **Pixel model.** Straight or premultiplied alpha in `Image`. *Default:* straight alpha in the
   public `Image` (as Pillow's `RGBA`), premultiplied inside the rasteriser.
4. **Anti-aliasing.** Analytic area coverage or sub-row sampling. *Default:* analytic coverage
   (exact for polygons, as in font rasterisers).
5. **Default figure size and style.** *Default:* 640 × 400 px, pixels as the unit; one style,
   `Style.light` (with `Style.dark`), every constant a field of `Style`.
6. **Where figures live in a blueprint.** A Lean attribute (`@[figure]`) on a definition of type
   `Figure` that the site build renders, or explicit calls in the blueprint source. *Default:* the
   attribute, which also gives the trust layer its source declaration.
7. **Graph layout depth.** *Default:* the layered layout; circular, tree, stress and planar layouts
   are for small graphs.

