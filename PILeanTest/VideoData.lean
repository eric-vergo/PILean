/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.AnimData
import PILean.Video

/-!
# Data for the video tests

Frame sequences that reach the limits of the Animation codec's codes, a builder of QuickTime
files that shares no code with the writer (`HandMov`), and a walker of the atom tree.
-/

namespace PILeanTest.VideoData

open PILean PILean.Anim PILeanTest.AnimData

/-- An RGBA image from a function of the pixel's place. -/
def gen (w h : Nat) (f : Nat → Nat → Rgba) : Image := Id.run do
  let mut d := ByteArray.emptyWithCapacity (w * h * 4)
  for y in [0:h] do
    for x in [0:w] do
      let c := f x y
      d := (((d.push c.r).push c.g).push c.b).push c.a
  return { mode := .rgba, width := w, height := h, data := d }

/-- A pseudo-random RGBA image, opaque unless `alpha`. -/
def noise (seed : UInt32) (w h : Nat) (alpha : Bool := false) : Image := Id.run do
  let mut s := seed
  let mut d := ByteArray.emptyWithCapacity (w * h * 4)
  for i in [0:w * h * 4] do
    s := lcg s
    d := d.push (if i % 4 == 3 && !alpha then 255 else (s >>> 16).toUInt8)
  return { mode := .rgba, width := w, height := h, data := d }

/-- A colour made from a number, opaque. -/
def tone (k : Nat) : Rgba :=
  ⟨(37 * k + 11).toUInt8, (91 * k + 5).toUInt8, (53 * k + 200).toUInt8, 255⟩

/-- The dark gray of the backgrounds. -/
def gray : Rgba := ⟨40, 40, 40, 255⟩

/-- Frames of one pixel, with a repeated frame. -/
def onePixel : FrameSeq :=
  seqOf #[Image.new .rgba 1 1 (tone 1), Image.new .rgba 1 1 (tone 2), Image.new .rgba 1 1 (tone 2),
    Image.new .rgba 1 1 (tone 3)] (1, 10)

/-- Four noise frames of an odd size. -/
def oddNoise : FrameSeq := seqOf ((Array.range 4).map fun k => noise (k.toUInt32 + 1) 7 5) (1, 25)

/-- One column and one row. -/
def column : FrameSeq := seqOf ((Array.range 3).map fun k => noise (k.toUInt32 + 9) 1 9) (1, 12)

/-- One row. -/
def row : FrameSeq := seqOf ((Array.range 3).map fun k => noise (k.toUInt32 + 19) 9 1) (1, 12)

/-- Lines of 2000 pixels: a skip of 1999 pixels, a run of 2000 pixels, a literal run of 2000
pixels, skips of 999 pixels between changes, a frame with no change, a change of only the first
line, of only the last line, and of the two outer lines with the middle line unchanged. -/
def wide : FrameSeq :=
  let w := 2000
  let h := 3
  let n := noise 3 w h
  let f0 := Image.new .rgba w h gray
  let f1 := f0.putpixel 1999 1 (tone 4)
  let f2 := gen w h fun x y =>
    if y == 0 then tone 5 else if y == 2 then n.getpixel x y else f1.getpixel x y
  let f3 := ((f2.putpixel 0 1 (tone 6)).putpixel 1000 1 (tone 7)).putpixel 1999 1 (tone 8)
  let f5 := gen w h fun x y => if y == 0 then tone 9 else f3.getpixel x y
  let f6 := gen w h fun x y => if y == 2 then tone 10 else f5.getpixel x y
  let f7 := gen w h fun x y => if y == 1 then f6.getpixel x y else tone (11 + x / 700 + y)
  seqOf #[f0, f1, f2, f3, f3, f5, f6, f7] (1, 30)

/-- The lengths at and around the limits of the codes (127 pixels in a run, 254 in a skip). -/
def edgeLengths : List Nat :=
  [1, 2, 126, 127, 128, 129, 253, 254, 255, 256, 507, 508, 509, 510, 598]

/-- For each length `g` of `edgeLengths`, a frame with a skip of `g` pixels at the start of the
first line and a skip of `g` pixels inside the second line, each followed by the unchanged
background. -/
def skips : FrameSeq :=
  let base := Image.new .rgba 600 2 gray
  seqOf (edgeLengths.foldl (fun fs g =>
    (fs.push (((base.putpixel g 0 (tone g)).putpixel 0 1 (tone (g + 1))).putpixel (g + 1) 1
      (tone (g + 2)))).push base) #[base]) (1, 30)

/-- A line of runs of every length of `edgeLengths`, each of another colour, above a line of
noise; the second frame shifts the colours. -/
def runs : FrameSeq :=
  let w := edgeLengths.foldl (· + ·) 0
  let colourAt := fun (x shift : Nat) => Id.run do
    let mut left := x
    let mut k := 0
    for g in edgeLengths do
      if left < g then break
      left := left - g
      k := k + 1
    return tone (k + shift)
  let n := noise 5 w 2
  seqOf ((Array.range 3).map fun s => gen w 2 fun x y =>
    if y == 0 then colourAt x s else n.getpixel x y) (1, 30)

/-- Noise lines whose widths are the lengths of `edgeLengths`: literal runs at the limits. -/
def literals : Array (String × FrameSeq) :=
  edgeLengths.toArray.map fun g =>
    (s!"noise line of {g} pixels",
      seqOf ((Array.range 3).map fun k => noise (k.toUInt32 + g.toUInt32) g 1) (1, 30))

/-- Noise with alpha. -/
def alphaNoise : FrameSeq :=
  seqOf ((Array.range 4).map fun k => noise (k.toUInt32 + 31) 13 6 (alpha := true)) (1, 15)

/-- 130 frames of 8 × 8 pixels with a dot that moves by one pixel: more frames than the default
distance between key frames. -/
def longDots : FrameSeq :=
  let base := Image.new .rgba 8 8 gray
  seqOf ((Array.range 130).map fun i => base.putpixel (i % 8) (i / 8 % 8) (tone i)) (1, 30)

/-- Five frames with delays that share no small denominator. -/
def uneven : FrameSeq :=
  { seqOf ((Array.range 5).map fun k => noise (k.toUInt32 + 41) 4 4) (1, 1) with
    delays := #[(1, 3), (1, 7), (2, 5), (1, 30), (1001, 30000)] }

/-- Three frames with delays of one and two sevenths of a second: the time scale of 600 ticks
does not hold them. -/
def sevenths : FrameSeq :=
  { seqOf ((Array.range 3).map fun k => noise (k.toUInt32 + 51) 2 2) (1, 7) with
    delays := #[(1, 7), (2, 7), (1, 7)] }

/-- The sequences of the round trips, by name. -/
def fixtures : Array (String × FrameSeq) :=
  sequences ++ #[("1 x 1", onePixel), ("odd size 7 x 5", oddNoise), ("1 x 9", column),
    ("9 x 1", row), ("lines of 2000 pixels", wide), ("skips at the code limits", skips),
    ("runs at the code limits", runs), ("alpha noise", alphaNoise), ("130 dot frames", longDots),
    ("uneven delays", uneven),
    ("delays of sevenths", sevenths)] ++ literals

/-- True if every pixel of every frame is opaque. -/
def isOpaque (s : FrameSeq) : Bool :=
  s.frames.all fun im => match im.toRgbaData with
    | some d => (List.range (d.size / 4)).all fun i => Png.byteAt d (4 * i + 3) == 255
    | none => false

/-! ### A builder of QuickTime files that is not the writer -/

/-- Two bytes, most significant first. -/
def u16 (n : Nat) : ByteArray := ⟨#[(n >>> 8).toUInt8, n.toUInt8]⟩

/-- Four bytes, most significant first. -/
def u32 (n : Nat) : ByteArray := Png.be32 n.toUInt32

/-- Eight bytes, most significant first. -/
def u64 (n : Nat) : ByteArray := u32 (n >>> 32) ++ u32 (n % 2 ^ 32)

/-- The byte arrays joined. -/
def cat (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) ByteArray.empty

/-- An atom: size, type and body. -/
def atom (ty : String) (body : ByteArray) : ByteArray := cat [u32 (body.size + 8), ty.toUTF8, body]

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := Png.filledBytes n

/-- A QuickTime file described by hand. -/
structure HandMov where
  /-- Width. -/
  w : Nat
  /-- Height. -/
  h : Nat
  /-- The pixel depth of the sample description. -/
  depth : Nat := 24
  /-- The codec's four characters. -/
  fmt : String := "rle "
  /-- The samples. -/
  samples : Array ByteArray
  /-- The number of samples in each chunk. -/
  perChunk : Array Nat
  /-- The runs of the time-to-sample table: count and duration. -/
  runs : Array (Nat × Nat)
  /-- The time scale of the media. -/
  timescale : Nat := 30
  /-- The sample numbers of the key frames, from 1, or none for no table. -/
  keys : Option (Array Nat) := none
  /-- True if the sample-size table states one size for all samples. -/
  uniform : Bool := false
  /-- True if the chunk offsets have 64 bits. -/
  co64 : Bool := false
  /-- True if the media header has version 1. -/
  mdhd1 : Bool := false
  /-- An edit list: track duration, media time and rate (16.16) of each entry. -/
  edits : Array (Nat × Nat × Nat) := #[]
  /-- True if a composition-offset table is present. -/
  ctts : Bool := false
  /-- True if the edit list has version 1 (64-bit durations and media times). -/
  elst1 : Bool := false
  /-- The time scale of the movie header, when it is not the time scale of the media. The
  durations of the movie and the track headers are in this scale. -/
  movieScale : Option Nat := none

/-- The file: `free`, `wide`, `mdat` (three unused bytes before every chunk), then `moov`, whose
atoms are not in the writer's order; a sound track with no tables comes before the video track;
the sample description ends with four zero bytes. -/
def HandMov.build (m : HandMov) : ByteArray := Id.run do
  let mut data := ByteArray.empty
  let mut offsets : Array Nat := #[]
  let mut k := 0
  for n in m.perChunk do
    data := data ++ ⟨#[0xAA, 0xBB, 0xCC]⟩
    offsets := offsets.push (24 + data.size)
    for _ in [0:n] do
      data := data ++ m.samples.getD k ByteArray.empty
      k := k + 1
  let total := m.runs.foldl (fun a r => a + r.1 * r.2) 0
  let scale := m.movieScale.getD m.timescale
  let shown := total * scale / max 1 m.timescale
  let entry := atom m.fmt (cat [zeros 6, u16 1, u16 0, u16 0, "hand".toUTF8, u32 0, u32 1024,
    u16 m.w, u16 m.h, u32 0x480000, u32 0x480000, u32 0, u16 1, ⟨#[4]⟩, "test".toUTF8,
    zeros 27, u16 m.depth, u16 0xFFFF, zeros 4])
  let stsd := atom "stsd" (cat [u32 0, u32 1, entry])
  let stts := atom "stts" (cat ([u32 0, u32 m.runs.size] ++
    m.runs.toList.map fun (c, d) => u32 c ++ u32 d))
  let stscRuns := Id.run do
    let mut rs : Array (Nat × Nat) := #[]
    for h : i in [0:m.perChunk.size] do
      if (rs.back?.map (·.2)) != some m.perChunk[i] then rs := rs.push (i + 1, m.perChunk[i])
    return rs
  let stsc := atom "stsc" (cat ([u32 0, u32 stscRuns.size] ++
    stscRuns.toList.map fun (c, n) => cat [u32 c, u32 n, u32 1]))
  let stsz := atom "stsz" (if m.uniform then
      cat [u32 0, u32 (m.samples.getD 0 ByteArray.empty).size, u32 m.samples.size]
    else cat ([u32 0, u32 0, u32 m.samples.size] ++ m.samples.toList.map (u32 ·.size)))
  let stco := if m.co64 then atom "co64" (cat ([u32 0, u32 offsets.size] ++ offsets.toList.map u64))
    else atom "stco" (cat ([u32 0, u32 offsets.size] ++ offsets.toList.map u32))
  let stss := match m.keys with
    | some ks => atom "stss" (cat ([u32 0, u32 ks.size] ++ ks.toList.map u32))
    | none => ByteArray.empty
  let ctts := if m.ctts then atom "ctts" (cat [u32 0, u32 1, u32 m.samples.size, u32 0])
    else ByteArray.empty
  let stbl := atom "stbl" (cat [stco, stsz, stsc, ctts, stts, stss, stsd])
  let hdlr := fun (kind sub : String) =>
    atom "hdlr" (cat [u32 0, kind.toUTF8, sub.toUTF8, zeros 12, ⟨#[0]⟩])
  let dinf := atom "dinf" (atom "dref" (cat [u32 0, u32 1, atom "alis" (u32 1)]))
  let minf := atom "minf" (cat [stbl, dinf, hdlr "dhlr" "alis",
    atom "vmhd" (cat [u32 1, zeros 8])])
  let mdhd := if m.mdhd1 then
      atom "mdhd" (cat [u32 0x01000000, u64 7, u64 7, u32 m.timescale, u64 total, u32 0])
    else atom "mdhd" (cat [u32 0, u32 7, u32 7, u32 m.timescale, u32 total, u32 0])
  let mdia := atom "mdia" (cat [hdlr "mhlr" "vide", minf, mdhd])
  let matrix := cat [u32 0x10000, zeros 12, u32 0x10000, zeros 12, u32 0x40000000]
  let tkhd := atom "tkhd" (cat [u32 0xF, u32 7, u32 7, u32 2, u32 0, u32 shown, zeros 8,
    zeros 8, matrix, u32 (m.w <<< 16), u32 (m.h <<< 16)])
  let edts := if m.edits.isEmpty then ByteArray.empty else
    atom "edts" (atom "elst" (cat ([u32 (if m.elst1 then 0x01000000 else 0), u32 m.edits.size] ++
      m.edits.toList.map fun (d, t, r) =>
        if m.elst1 then cat [u64 d, u64 t, u32 r] else cat [u32 d, u32 t, u32 r])))
  let sound := atom "trak" (atom "mdia" (hdlr "mhlr" "soun"))
  let mvhd := atom "mvhd" (cat [u32 0, u32 7, u32 7, u32 scale, u32 shown,
    u32 0x10000, u16 0x100, zeros 10, matrix, zeros 24, u32 3])
  let moov := atom "moov" (cat [atom "udta" (zeros 4), sound,
    atom "trak" (cat [mdia, edts, tkhd]), mvhd])
  return cat [atom "free" ByteArray.empty, atom "wide" ByteArray.empty, atom "mdat" data, moov]

/-! ### A walker of the atom tree -/

/-- The 64-bit number at `i`. -/
def u64At (b : ByteArray) (i : Nat) : Nat := (Png.getBe32 b i <<< 32) + Png.getBe32 b (i + 4)

/-- The atoms that hold atoms. -/
def containers : List String := ["moov", "trak", "mdia", "minf", "dinf", "stbl"]

/-- The atoms between `lo` and `hi`, with those inside the containers: path, start of the body
and end. None if a size is smaller than its header, or the atoms do not fill the range
exactly. -/
def walk (b : ByteArray) (lo hi : Nat) (pre : String := "") :
    Nat → Option (Array (String × Nat × Nat))
  | 0 => none
  | fuel + 1 => Id.run do
    let mut pos := lo
    let mut out : Array (String × Nat × Nat) := #[]
    for _ in [0:(hi - lo) / 8 + 1] do
      if pos == hi then break
      if pos + 8 > hi then return none
      let ty := Png.latin1String (b.extract (pos + 4) (pos + 8))
      let (sz, hd) := if Png.getBe32 b pos == 1 then (u64At b (pos + 8), 16)
        else (Png.getBe32 b pos, 8)
      if sz < hd || pos + sz > hi then return none
      out := out.push (pre ++ ty, pos + hd, pos + sz)
      if containers.contains ty then
        match walk b (pos + hd) (pos + sz) (pre ++ ty ++ "/") fuel with
        | none => return none
        | some xs => out := out ++ xs
      pos := pos + sz
    return if pos == hi then some out else none

/-- The atom tree of a file. -/
def tree (b : ByteArray) : Array (String × Nat × Nat) := (walk b 0 b.size "" 8).getD #[]

/-- The body of the atom at a path: start and end (0 and 0 if there is none). -/
def bodyOf (t : Array (String × Nat × Nat)) (path : String) : Nat × Nat :=
  ((t.find? (·.1 == path)).map (·.2)).getD (0, 0)

/-- The path of the sample table. -/
def stblPath : String := "moov/trak/mdia/minf/stbl/"

end PILeanTest.VideoData
