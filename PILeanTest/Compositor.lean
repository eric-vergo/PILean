/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.CompositorScenes

/-!
# Compositor checks

Named checks of `PILean.Compositor`:

* the arithmetic: `div255` against rounding for every product of two bytes, and one channel of
  `Pixel.over` against `s + d · (255 - a) / 255` rounded, on a grid of premultiplied pixels;
* the compositor against a reference: `reference` draws a display list one pixel at a time with
  the formulas alone (`Pixel.over` on every pixel of the clipped extent, the distance of a rounded
  box at every pixel), with none of the compositor's shortcuts (skipped transparent pixels, rows
  copied for opaque rectangles, the interval of a rounded box drawn as a rectangle). The two must
  give the same bytes on display lists with every primitive, clips, scaled textures and shapes
  that reach past the surface;
* clipping: no byte outside the clip changes, for every primitive;
* clips: a group restores the clip, an extra pop is harmless;
* the goldens: three scenes written as PNG files through PILean's own writer and compared byte for
  byte with `PILeanTest/compositor/*.png` (`lake exe pilean-test --update` rewrites them).
-/

namespace PILeanTest.Compositor

open PILean PILean.Compositor PILeanTest.CompositorScenes
open PILean.Raster (IRect)

/-! ### The arithmetic -/

/-- `div255 x` is `x / 255` rounded to the nearest integer for every `x ≤ 255 * 255`. -/
def div255Exact : Bool :=
  (List.range (255 * 255 + 1)).all fun x => (div255 x.toUInt32).toNat == (x + 127) / 255

/-- One channel of `Pixel.over` is `s + d · (255 - a) / 255` rounded, on a grid of premultiplied
source channels `s ≤ a` and destination channels `d`. -/
def overExact : Bool :=
  let alphas := [0, 1, 2, 17, 64, 127, 128, 200, 254, 255]
  let ds := [0, 1, 7, 64, 128, 199, 254, 255]
  alphas.all fun a => (List.range (a + 1)).all fun s => ds.all fun d =>
    let p := Pixel.over (Pixel.pack s.toUInt8 s.toUInt8 s.toUInt8 a.toUInt8)
      (Pixel.pack d.toUInt8 d.toUInt8 d.toUInt8 d.toUInt8)
    let want := s + (d * (255 - a) + 127) / 255
    p.blue.toNat == want && p.green.toNat == want && p.red.toNat == want &&
      p.alpha.toNat == a + (d * (255 - a) + 127) / 255

/-! ### The reference -/

/-- The source pixel of a primitive at `(x, y)` by its formula alone. -/
def refSource (p : Prim) (x y : Nat) : Pixel :=
  match p with
  | .rect _ c => c
  | .quad tex src dst c =>
    let sx := srcCoord src.x0 src.x1 dst.x0 dst.x1 x
    let sy := srcCoord src.y0 src.y1 dst.y0 dst.y1 y
    match tex.format with
    | .mask => c.scale (byteAt tex (sy * tex.width + sx))
    | .bgra => (texelAt tex (4 * (sy * tex.width + sx))).modulate c
  | .sdf box radius edge c =>
    let g := BoxGeom.of box radius
    c.scale (edgeCoverage edge
      (roundedBoxDistance g.cx g.cy g.hw g.hh g.r (x.toFloat + 0.5) (y.toFloat + 0.5)))
  | _ => 0

/-- A display list drawn one pixel at a time: every pixel of each primitive's extent inside the
clip and the surface becomes `Pixel.over` of the primitive's source pixel and what was there. The
result is the surface's pixels, row by row. -/
def reference (ops : Array Prim) (w h : Nat) (bg : Pixel) : Array Pixel := Id.run do
  let mut px := Array.replicate (w * h) bg
  let mut clips : List IRect := []
  let bounds : IRect := ⟨0, 0, w, h⟩
  for p in ops do
    let top := clips.headD bounds
    match p with
    | .pushClip r => clips := r.inter top :: clips
    | .popClip => clips := clips.tail
    | _ =>
      let k := (p.extent.inter top).inter bounds
      for y in [k.y0:k.y1] do
        for x in [k.x0:k.x1] do
          let i := y * w + x
          px := px.set! i (Pixel.over (refSource p x y) px[i]!)
  return px

/-- The pixels of a surface, row by row. -/
def pixels (s : Surface) : Array Pixel := Id.run do
  let mut out := #[]
  for y in [0:s.height] do
    for x in [0:s.width] do
      out := out.push (s.pixel x y)
  return out

/-- The background of the checks. -/
def bg : Pixel := solid 30 30 30

/-- The compositor's pixels of a display list on a `w × h` surface. -/
def drawn (ops : Array Prim) (w h : Nat) : Array Pixel := pixels (run ops (Surface.new w h bg))

/-- A BGRA texture: a gradient with transparent corners, premultiplied. -/
def image : Texture :=
  let (w, h) := (24, 16)
  let data := Id.run do
    let mut d := ByteArray.empty
    for y in [0:h] do
      for x in [0:w] do
        let a : Nat := if (x < 4 || x ≥ w - 4) && (y < 4 || y ≥ h - 4) then 0 else 64 + 8 * x
        let p := Pixel.ofStraight (x * 10).toUInt8 (y * 15).toUInt8 200 a.toUInt8
        d := d.push p.blue |>.push p.green |>.push p.red |>.push p.alpha
    return d
  { width := w, height := h, format := .bgra, data }

/-- Rounded boxes of every edge, with radii whole, half and not on a grid, sizes even and odd,
some reaching past the surface. -/
def boxes : Array Prim :=
  let shapes : Array (IRect × Float) :=
    #[(⟨10, 10, 90, 50⟩, 8), (⟨100, 12, 161, 47⟩, 0), (⟨170, 8, 200, 70⟩, 15),
      (⟨20, 80, 140, 141⟩, 12.5), (⟨150, 90, 230, 130⟩, 3.3), (⟨200, 140, 260, 200⟩, 40),
      (⟨0, 150, 40, 210⟩, 6)]
  let edges : Array (Edge × Pixel) :=
    #[(.fill, solid 200 60 40), (.stroke 1, Pixel.ofStraight 255 255 255 200),
      (.stroke 2.5, solid 90 160 250), (.shadow 6, Pixel.ofStraight 0 0 0 120),
      (.fill, Pixel.ofStraight 40 200 90 128)]
  shapes.flatMap fun (b, r) => edges.map fun (e, c) => Prim.sdf b r e c

/-- Quads: glyphs, scaled glyphs, an image at its size and scaled up and down, under clips. -/
def quads : Array Prim :=
  #[glyph 3 4 4 (solid 220 220 220), glyph 40 20 4 (Pixel.ofStraight 255 200 0 160),
    .quad atlas (glyphSrc 7) ⟨40, 0, 68, 72⟩ (solid 120 220 255),
    .quad atlas (glyphSrc 9) ⟨70, 10, 77, 28⟩ (solid 255 255 255),
    .quad image ⟨0, 0, 24, 16⟩ ⟨90, 4, 114, 20⟩ (solid 255 255 255),
    .quad image ⟨0, 0, 24, 16⟩ ⟨120, 4, 192, 52⟩ (Pixel.ofStraight 255 255 255 200),
    .quad image ⟨4, 2, 20, 14⟩ ⟨200, 4, 208, 10⟩ (solid 255 255 255),
    .pushClip ⟨0, 60, 100, 90⟩,
    glyph 11 10 50 (solid 255 120 120),
    .quad image ⟨0, 0, 24, 16⟩ ⟨60, 70, 160, 130⟩ (solid 255 255 255),
    .popClip,
    .quad image ⟨0, 0, 24, 16⟩ ⟨250, 190, 290, 230⟩ (solid 255 255 255)]

/-- Rectangles and clips: opaque, translucent and transparent rectangles, nested groups, an empty
clip, a pop with nothing pushed, rectangles past the surface. -/
def rects : Array Prim :=
  #[.rect ⟨10, 10, 120, 60⟩ (solid 200 0 0), .rect ⟨60, 30, 200, 90⟩ (Pixel.ofStraight 0 0 255 100),
    .rect ⟨0, 0, 400, 5⟩ (solid 0 255 0), .rect ⟨5, 5, 50, 50⟩ 0,
    .pushClip ⟨20, 100, 180, 180⟩, .rect ⟨0, 0, 300, 300⟩ (Pixel.ofStraight 255 255 0 60),
    .pushClip ⟨100, 0, 300, 140⟩, .rect ⟨0, 0, 300, 300⟩ (solid 0 200 200),
    .pushClip ⟨0, 0, 0, 0⟩, .rect ⟨0, 0, 300, 300⟩ (solid 255 255 255), .popClip,
    .popClip, .rect ⟨0, 170, 300, 300⟩ (solid 100 100 100), .popClip,
    .popClip, .rect ⟨230, 200, 600, 600⟩ (solid 10 20 30)]

/-- The display lists compared with the reference, on a 260 × 220 surface. -/
def cases : Array (String × Array Prim) :=
  #[("rounded boxes", boxes), ("quads", quads), ("rectangles and clips", rects),
    ("an editor frame", editorFrame 260 220), ("a typing frame", typingFrame 260 36),
    ("everything under a clip", #[.pushClip ⟨30, 25, 210, 190⟩] ++ boxes ++ quads ++ rects)]

/-- The compositor gives the reference's pixels. -/
def referenceChecks : Array (String × Bool) :=
  cases.map fun (name, ops) =>
    (s!"compositor: {name} give the reference's pixels",
      drawn ops 260 220 == reference ops 260 220 bg)

/-! ### Clipping -/

/-- Every byte outside `clip` is unchanged after each primitive drawn under `clip`, on a surface
whose bytes are all different. -/
def clipChecks : Array (String × Bool) :=
  let (w, h) := (120, 90)
  let s : Surface := ⟨w, h, ⟨Array.ofFn (n := w * h * 4) fun i => (i.val * 7 + 3).toUInt8⟩⟩
  let clip : IRect := ⟨17, 11, 83, 64⟩
  let ops := boxes ++ quads ++ rects ++ #[.rect ⟨0, 0, w, h⟩ (solid 1 2 3)]
  let kept := ops.all fun p =>
    let s' := draw clip s p
    (List.range (w * h * 4)).all fun j =>
      clip.Contains (j / 4 % w) (j / 4 / w) || s'.data[j]! == s.data[j]!
  let changed := ops.any fun p => (draw clip s p).data != s.data
  #[("compositor: no byte outside the clip changes, for every primitive", kept && changed)]

/-- A group restores the clip; a pop with nothing pushed keeps the surface as the clip. -/
def clipStackChecks : Array (String × Bool) :=
  let c : Clips := ⟨⟨0, 0, 100, 100⟩, []⟩
  let after (l : List Prim) : Clips := (l.foldl step (Surface.new 100 100, c)).2
  let group := [Prim.pushClip ⟨10, 10, 50, 50⟩, .rect ⟨0, 0, 9, 9⟩ (solid 1 1 1),
    .pushClip ⟨20, 0, 90, 30⟩, .popClip, .popClip]
  #[("compositor: a balanced group restores the clips", (after group).top == c.top &&
      (after group).stack.isEmpty),
    ("compositor: the clip inside nested groups is their intersection",
      (after (group.take 3)).top == ⟨20, 10, 50, 30⟩),
    ("compositor: a pop with nothing pushed leaves the surface as the clip",
      (after [.popClip, .popClip]).top == c.base)]

/-- The checks. -/
def checks : Array (String × Bool) :=
  #[("compositor: div255 rounds every product of two bytes", div255Exact),
    ("compositor: one channel of source over destination is s + d (255 - a) / 255 rounded",
      overExact)] ++
  referenceChecks ++ clipChecks ++ clipStackChecks

/-! ### Goldens -/

/-- The scenes written as goldens: an editor frame at a quarter of Retina in each direction, a
typing frame, and a sheet of every primitive. -/
def goldens : Array (String × Nat × Nat × Array Prim) :=
  #[("editor-frame.png", 720, 450, editorFrame 720 450),
    ("typing-frame.png", 720, 36, typingFrame 720 0),
    ("primitives.png", 260, 220, boxes ++ quads ++ rects)]

/-- The PNG of a scene. -/
def png (w h : Nat) (ops : Array Prim) : ByteArray :=
  ((run ops (Surface.new w h bg)).toImage.writePng).toOption.getD .empty

/-- Compares each golden with `PILeanTest/compositor/`, or rewrites them when `update` holds. -/
def goldenChecks (update : Bool) : IO (Array (String × Bool)) := do
  let mut r := #[]
  for (name, w, h, ops) in goldens do
    let path : System.FilePath := "PILeanTest" / "compositor" / name
    let bytes := png w h ops
    if update then
      IO.FS.createDirAll ("PILeanTest" / "compositor")
      IO.FS.writeBinFile path bytes
      IO.println s!"wrote {path}"
    else
      let old ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
      r := r.push (s!"compositor golden {path}: same", !bytes.isEmpty && old.data == bytes.data)
  return r

end PILeanTest.Compositor
