/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.VideoData
import PILeanTest.AnimFiles
import PILeanTest.Examples
import PILean.Trust.Sha256

/-!
# Video tests

The Animation codec's encoder against stated bytes and its decoder against samples written by
hand; round trips of QuickTime files through writer and reader for both codecs, with and without
alpha; exact durations; the atom tree of the writer's files; files built by hand in another atom
order; refusals, truncated and mutated files; the animations of the gallery; pinned digests.
-/

namespace PILeanTest.Video

-- The checks are functions, and their closed parts stay inside them: a program that links this
-- module does not compute them when it starts.
set_option compiler.extract_closed false

open PILean PILean.Anim PILean.Video PILeanTest.AnimData PILeanTest.VideoData

/-- True if the read sequence has the frames (as RGBA samples) and the delays (as numbers) of
`s`. -/
def sameFrames (r s : FrameSeq) : Bool :=
  r.width == s.width && r.height == s.height && r.frames.size == s.frames.size &&
    (r.frames.zip s.frames).all (fun (a, b) => a.mode == .rgba && some a.data == b.toRgbaData) &&
    r.delays.size == s.delays.size &&
    (r.delays.zip s.delays).all fun (a, b) => a.1 * b.2 == b.1 * a.2

/-- The file of a sequence, or no bytes. -/
def movOf (s : FrameSeq) (codec : Codec := .animation) (alpha : Bool := false)
    (opts : Options := {}) : ByteArray := (s.toMov codec alpha opts).toOption.getD ByteArray.empty

/-- True if the file of the sequence reads back as the sequence. -/
def roundTrip (s : FrameSeq) (codec : Codec) (alpha : Bool) (opts : Options := {}) : Bool :=
  match s.toMov codec alpha opts with
  | .ok b => match readMov b with
    | .ok r => sameFrames r s
    | .error _ => false
  | .error _ => false

/-- A sample of the Animation codec: the bytes after the size, with the size before them. -/
def sized (xs : List UInt8) : ByteArray := u32 (xs.length + 4) ++ ⟨xs.toArray⟩

/-- RGBA samples from a list of pixels. -/
def px (cs : List Rgba) : ByteArray :=
  cs.foldl (fun d c => (((d.push c.r).push c.g).push c.b).push c.a) ByteArray.empty

/-- An opaque colour. -/
def rgb (r g b : UInt8) : Rgba := ⟨r, g, b, 255⟩

/-- True if the frames of a sequence, encoded one after the other (the first as a key frame, the
others against the frame before) and decoded onto the frame before, give the frames again. -/
def rleChain (s : FrameSeq) (alpha : Bool) : Bool := Id.run do
  let depth := if alpha then 32 else 24
  let mut canvas := Png.filledBytes (s.width * s.height * 4)
  let mut prev : Option ByteArray := none
  for im in s.frames do
    let some cur := im.toRgbaData | return false
    let sample := QtRle.encodeFrame cur prev s.width s.height alpha
    match QtRle.decodeFrame canvas s.width s.height depth sample with
    | .ok c => if c != cur then return false else canvas := c
    | .error _ => return false
    let key := QtRle.encodeFrame cur none s.width s.height alpha
    match QtRle.decodeFrame (noise 77 s.width s.height true).data s.width s.height depth key with
    | .ok c => if c != cur then return false
    | .error _ => return false
    prev := some cur
  return true

/-- The line range that an inter frame's header states: first line and number of lines. -/
def lineRange (sample : ByteArray) : Nat × Nat :=
  (Png.getBe32 sample 6 >>> 16, Png.getBe32 sample 10 >>> 16)

/-- The checks of the Animation codec alone. -/
def rleChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let c := rgb 1 2 3
  let four := px [c, c, c, c]
  let base := px (List.replicate 12 c)
  let changed := px ((List.replicate 6 c) ++ [rgb 9 8 7] ++ List.replicate 5 c)
  let mut r : Array (String × Bool) := #[
    ("rle: a key frame of four equal pixels is one run (24 bits)",
      QtRle.encodeFrame four none 4 1 false ==
        sized [0, 0, 1, 0xFC, 1, 2, 3, 0xFF, 0]),
    ("rle: the same with 32 bits stores alpha first",
      QtRle.encodeFrame four none 4 1 true ==
        sized [0, 0, 1, 0xFC, 0xFF, 1, 2, 3, 0xFF, 0]),
    ("rle: a frame with no change is one line with no codes",
      QtRle.encodeFrame base (some base) 4 3 false ==
        sized [0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0xFF, 0]),
    ("rle: one changed pixel is a line range, a skip and a literal run",
      QtRle.encodeFrame changed (some base) 4 3 false ==
        sized [0, 8, 0, 1, 0, 0, 0, 1, 0, 0, 3, 1, 9, 8, 7, 0xFF, 0]),
    ("rle: two different pixels then two equal ones are a literal run and a run",
      QtRle.encodeFrame (px [rgb 1 1 1, rgb 2 2 2, c, c]) none 4 1 false ==
        sized [0, 0, 1, 2, 1, 1, 1, 2, 2, 2, 0xFE, 1, 2, 3, 0xFF, 0]),
    ("rle: a change of the first line alone states lines 0 to 0",
      let s := wide
      let f := fun (i : Nat) => ((s.frames.getD i (Image.new .rgba 1 1)).toRgbaData).getD .empty
      lineRange (QtRle.encodeFrame (f 5) (some (f 4)) 2000 3 false) == (0, 1) &&
      lineRange (QtRle.encodeFrame (f 6) (some (f 5)) 2000 3 false) == (2, 1) &&
      lineRange (QtRle.encodeFrame (f 7) (some (f 6)) 2000 3 false) == (0, 3) &&
      lineRange (QtRle.encodeFrame (f 1) (some (f 0)) 2000 3 false) == (1, 1)),
    ("rle: a skip of 1999 pixels takes 8 skip codes, then one pixel",
      let s := wide
      let f := fun (i : Nat) => ((s.frames.getD i (Image.new .rgba 1 1)).toRgbaData).getD .empty
      let t := tone 4
      QtRle.encodeFrame (f 1) (some (f 0)) 2000 3 false ==
        sized ([0, 8, 0, 1, 0, 0, 0, 1, 0, 0, 255] ++ (List.replicate 6 [0, 255]).flatten ++
          [0, 222, 1, t.r, t.g, t.b, 0xFF, 0]))]
  for (nm, s) in fixtures do
    r := r.push (s!"rle: {nm} decodes to the frames (32 bits)", rleChain s true)
    if isOpaque s then
      r := r.push (s!"rle: {nm} decodes to the frames (24 bits)", rleChain s false)
  let blank := px (List.replicate 6 (rgb 0 0 0))
  let dec := fun (canvas : ByteArray) (depth : Nat) (xs : List UInt8) =>
    QtRle.decodeFrame canvas 3 2 depth (sized xs)
  let is := fun (x : Except AnimError ByteArray) (cs : List Rgba) => x.toOption == some (px cs)
  let k := rgb 0 0 0
  let a := rgb 10 20 30
  let b := rgb 40 50 60
  r := r ++ #[
    ("rle reader: a full frame of literal runs and a run",
      is (dec blank 24 [0, 0, 1, 3, 10, 20, 30, 40, 50, 60, 10, 20, 30, 0xFF, 1, 0xFD, 40, 50, 60,
        0xFF, 0]) [a, b, a, b, b, b]),
    ("rle reader: a full-frame header with skips keeps the canvas",
      is (dec (px [a, a, a, a, a, a]) 24 [0, 0, 2, 1, 40, 50, 60, 0xFF, 1, 0xFF, 0])
        [a, b, a, a, a, a]),
    ("rle reader: a skip code inside a line",
      is (dec blank 24 [0, 0, 1, 1, 10, 20, 30, 0, 2, 1, 40, 50, 60, 0xFF, 1, 0xFF])
        [a, k, b, k, k, k]),
    ("rle reader: a line range",
      is (dec blank 24 [0, 8, 0, 1, 0, 0, 0, 1, 0, 0, 3, 1, 40, 50, 60, 0xFF, 0])
        [k, k, k, k, k, b]),
    ("rle reader: a skip count of 0 ends the frame",
      is (dec (px [a, a, a, b, b, b]) 24 [0, 0, 0]) [a, a, a, b, b, b] &&
      is (dec (px [a, a, a, b, b, b]) 24 [0, 0, 1, 0xFE, 40, 50, 60, 0xFF, 0, 9, 9])
        [b, b, a, b, b, b]),
    ("rle reader: 32 bits reads alpha, red, green, blue",
      is (dec blank 32 [0, 0, 1, 0xFD, 7, 10, 20, 30, 0xFF, 2, 1, 0, 40, 50, 60, 0xFF, 0])
        [⟨10, 20, 30, 7⟩, ⟨10, 20, 30, 7⟩, ⟨10, 20, 30, 7⟩, k, ⟨40, 50, 60, 0⟩, k]),
    ("rle reader: a size below the sample's is the end of the data",
      is (QtRle.decodeFrame blank 3 2 24 (sized [0, 0, 0] ++ ⟨#[1, 2, 3]⟩)) [k, k, k, k, k, k]),
    ("rle reader: a run of 128 pixels (code 0x80)",
      match QtRle.decodeFrame (Png.filledBytes (130 * 4)) 130 1 24
        (sized [0, 0, 2, 0x80, 1, 2, 3, 0xFF, 0]) with
      | .ok d => d == Png.filledBytes 4 ++ px (List.replicate 128 c) ++ Png.filledBytes 4
      | .error _ => false),
    ("rle reader refuses: a run past the end of the line",
      !isOk (dec blank 24 [0, 0, 1, 0xFC, 1, 2, 3, 0xFF, 0])),
    ("rle reader refuses: a literal run past the end of the line",
      !isOk (dec blank 24 [0, 0, 3, 2, 1, 2, 3, 1, 2, 3, 0xFF, 0])),
    ("rle reader refuses: a skip past the end of the line",
      !isOk (dec blank 24 [0, 0, 5, 0xFF, 0]) && !isOk (dec blank 24 [0, 0, 1, 0, 5, 0xFF, 0])),
    ("rle reader refuses: a literal run cut short", !isOk (dec blank 24 [0, 0, 1, 2, 1, 2, 3])),
    ("rle reader refuses: a line without its end code", !isOk (dec blank 24 [0, 0, 1])),
    ("rle reader refuses: a skip code of 0 inside a line",
      !isOk (dec blank 24 [0, 0, 1, 0, 0, 0xFF, 0])),
    ("rle reader refuses: a line range outside the frame",
      !isOk (dec blank 24 [0, 8, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0xFF, 1, 0xFF, 0]) &&
      !isOk (dec blank 24 [0, 8, 0, 9, 0, 0, 0, 1, 0, 0, 1, 0xFF, 0])),
    ("rle reader refuses: a size above the sample's, a sample with no header",
      !isOk (QtRle.decodeFrame blank 3 2 24 (u32 99 ++ ⟨#[0, 0, 0]⟩)) &&
      !isOk (QtRle.decodeFrame blank 3 2 24 (u32 5 ++ ⟨#[0]⟩)) &&
      !isOk (QtRle.decodeFrame blank 3 2 24 ByteArray.empty)),
    ("rle reader refuses: a depth other than 24 and 32, a canvas of another size",
      !isOk (dec blank 16 [0, 0, 0]) && !isOk (dec (px [k]) 24 [0, 0, 0]))]
  return r

/-- Round trips of every fixture through the writer and the reader. -/
def roundTripChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let mut r : Array (String × Bool) := #[]
  for (nm, s) in fixtures do
    if s.width % 8 == 0 then
      r := r.push (s!"mov: {nm} round trips exactly (raw)",
        roundTrip s .raw true && (!isOpaque s || roundTrip s .raw false))
    else
      r := r.push (s!"mov: {nm} has a width that is not a multiple of 8, refused (raw)",
        match s.toMov .raw true with | .error (.invalidInput _) => true | _ => false)
    for (cn, codec) in #[("animation", Codec.animation), ("png", Codec.png)] do
      r := r.push (s!"mov: {nm} round trips exactly ({cn}, 32 bits)", roundTrip s codec true)
      if isOpaque s then
        r := r.push (s!"mov: {nm} round trips exactly ({cn}, 24 bits)", roundTrip s codec false)
      else
        r := r.push (s!"mov: {nm} has transparent pixels, refused without alpha ({cn})",
          match s.toMov codec false with | .error (.invalidInput _) => true | _ => false)
  for (nm, s) in #[("moving square", movingSquare), ("130 dot frames", longDots)] do
    r := r.push (s!"mov: {nm} round trips with 64-bit offsets and every key distance",
      roundTrip s .animation false { wideOffsets := true } &&
      roundTrip s .png true { wideOffsets := true } &&
      [0, 1, 2, 7, 1000].all fun k => roundTrip s .animation true { keyInterval := k })
  return r

/-- The information of a file, or none. -/
def infoOf (b : ByteArray) : Option MovInfo := (readMovInfo b).toOption

/-- The indices of the key frames of a file. -/
def keysOf (b : ByteArray) : List Nat :=
  match infoOf b with
  | some i => (List.range i.keys.size).filter fun k => i.keys.getD k false
  | none => []

/-- The checks of durations and key frames. -/
def timeChecks (_ : Unit) : Array (String × Bool) :=
  let i30 := infoOf (movOf longDots)
  let un := infoOf (movOf uneven)
  let total := fun (i : MovInfo) => i.durations.foldl (· + ·) 0
  #[("mov: the time scale is a multiple of every denominator and at least 600",
      timeScale #[(1, 30)] == 600 && timeScale #[(1, 60), (1, 60)] == 600 &&
      timeScale #[(1, 1000)] == 1000 && timeScale #[(1, 7)] == 602 &&
      timeScale #[(2, 4), (3, 9)] == 600 &&
      timeScale uneven.delays == 210000),
    ("mov: 30 frames a second are 20 ticks of 600 for every frame, 10 a second are 60 ticks",
      match i30, infoOf (movOf movingSquare) with
      | some i, some j => i.timeScale == 600 && i.durations == Array.replicate 130 20 &&
          i.movieTimeScale == 600 && i.movieDuration == 20 * 130 &&
          j.timeScale == 600 && j.durations == Array.replicate 12 60 && j.movieDuration == 720
      | _, _ => false),
    ("mov: uneven delays are exact, and their sum is the duration of the movie",
      match un with
      | some i => i.timeScale == 210000 && i.durations == #[70000, 30000, 84000, 7000, 7007] &&
          i.movieDuration == total i && total i == 198007
      | none => false),
    ("mov: the reader gives the delays in lowest terms",
      match readMov (movOf uneven) with
      | .ok s => s.delays == #[(1, 3), (1, 7), (2, 5), (1, 30), (1001, 30000)]
      | .error _ => false),
    ("mov: a delay of zero, a denominator of zero and a time scale beyond 31 bits are refused",
      let s := uneven
      !isOk ({ s with delays := s.delays.set! 1 (0, 5) }.toMov) &&
      !isOk ({ s with delays := s.delays.set! 1 (1, 0) }.toMov) &&
      !isOk ({ s with delays := s.delays.set! 1 (1, 2 ^ 31 + 11) }.toMov) &&
      !isOk ({ s with delays := s.delays.set! 1 (2 ^ 31, 1) }.toMov)),
    ("mov: the writer refuses an empty sequence, a frame of another size and no frames pushed",
      !isOk ({ uneven with frames := #[], delays := #[] }.toMov) &&
      !isOk ({ uneven with width := 5 }.toMov) && !isOk ({ uneven with width := 0 }.toMov) &&
      !isOk ((Writer.new 4 4).bind Writer.finish) && !isOk (Writer.new 0 4) &&
      !isOk (Writer.new 4 70000)),
    ("mov: key frames of 130 dot frames: at most 60 frames apart (50 when asked), and frame 64, \
      where the dot goes from the last corner to the first",
      keysOf (movOf longDots) == [0, 60, 64, 124, 128] &&
      keysOf (movOf longDots .animation false { keyInterval := 50 }) == [0, 50, 64, 114, 128]),
    ("mov: a frame is a key frame exactly when it is the first, the key distance is reached or \
      `Anim.diffRect` gives the whole frame",
      fixtures.all fun (_, s) =>
        let fs := s.frames.filterMap (·.toRgbaData)
        let full : Rect := { x := 0, y := 0, w := s.width, h := s.height }
        s.frames.size ≥ 60 ||
          keysOf (movOf s .animation true) == (List.range fs.size).filter fun i =>
            i == 0 || diffRect (fs.getD (i - 1) .empty) (fs.getD i .empty) s.width s.height 4 ==
              some full),
    ("mov: a frame that changes every line and column is a key frame",
      keysOf (movOf oddNoise) == [0, 1, 2, 3] && keysOf (movOf wide) == [0, 2, 7]),
    ("mov: every PNG sample and every sample with no compression is a key frame",
      keysOf (movOf longDots .png) == List.range 130 &&
      keysOf (movOf longDots .raw) == List.range 130),
    ("mov: the information lists codec, size, depth, tracks and frame count",
      match infoOf (movOf alphaNoise .animation true), infoOf (movOf oddNoise .png) with
      | some a, some p => a.codec == .animation && a.width == 13 && a.height == 6 &&
          a.depth == 32 && a.tracks == 1 && a.sizes.size == 4 && p.codec == .png &&
          p.depth == 24 && p.width == 7 && p.height == 5 && p.offsets.size == 4
      | _, _ => false)]

/-- The entries of a table of 32-bit numbers: `n` numbers from `at`. -/
def table32 (b : ByteArray) (pos n : Nat) : List Nat :=
  (List.range n).map fun i => Png.getBe32 b (pos + 4 * i)

/-- The checks of the atom tree of the writer's file for a sequence. -/
def structureOf (nm : String) (s : FrameSeq) (codec : Codec) (alpha : Bool) (wideOff : Bool) :
    Array (String × Bool) :=
  let b := movOf s codec alpha { wideOffsets := wideOff }
  let t := tree b
  let top := (t.filter fun x => !x.1.contains '/').map (·.1)
  let n := s.frames.size
  let (stsz, _) := bodyOf t (stblPath ++ "stsz")
  let sizes := table32 b (stsz + 12) n
  let (co, coEnd) := bodyOf t (stblPath ++ (if wideOff then "co64" else "stco"))
  let offsets := if wideOff then (List.range n).map fun i => u64At b (co + 8 + 8 * i)
    else table32 b (co + 8) n
  let (mdat, mdatEnd) := bodyOf t "mdat"
  let (stsd, stsdEnd) := bodyOf t (stblPath ++ "stsd")
  let ext := ((walk b (stsd + 8 + 86) stsdEnd "" 1).getD #[]).map (·.1)
  let allKey := (keysOf b).length == n
  let names := ((t.filter fun x => x.1.startsWith stblPath).map fun x =>
    (x.1.drop stblPath.length).toString).toList
  let pre := s!"mov tree ({nm}): "
  #[(pre ++ "the sizes of the atoms are consistent, and the file is ftyp, moov, mdat",
      top == #["ftyp", "moov", "mdat"] && b.size > 0),
    (pre ++ "the brand is QuickTime's",
      let (f, e) := bodyOf t "ftyp"
      b.extract f e == cat ["qt  ".toUTF8, u32 0x200, "qt  ".toUTF8]),
    (pre ++ "one track with header, media and tables",
      ((t.map (·.1)).filter fun p => !p.startsWith stblPath).toList ==
        ["ftyp", "moov", "moov/mvhd", "moov/trak", "moov/trak/tkhd", "moov/trak/mdia",
          "moov/trak/mdia/mdhd", "moov/trak/mdia/hdlr", "moov/trak/mdia/minf",
          "moov/trak/mdia/minf/vmhd", "moov/trak/mdia/minf/hdlr", "moov/trak/mdia/minf/dinf",
          "moov/trak/mdia/minf/dinf/dref", "moov/trak/mdia/minf/stbl", "mdat"]),
    (pre ++ "the sample table has its atoms, the key-frame table only if a frame is not one",
      names == ["stsd", "stts"] ++ (if allKey then [] else ["stss"]) ++
        ["stsc", "stsz", if wideOff then "co64" else "stco"]),
    (pre ++ "the dates are zero",
      ["moov/mvhd", "moov/trak/tkhd", "moov/trak/mdia/mdhd"].all fun p =>
        let (x, _) := bodyOf t p
        x > 0 && Png.getBe32 b (x + 4) == 0 && Png.getBe32 b (x + 8) == 0),
    (pre ++ "one size and one offset for each frame",
      Png.getBe32 b (stsz + 8) == n && Png.getBe32 b (co + 4) == n &&
      coEnd == co + 8 + (if wideOff then 8 else 4) * n),
    (pre ++ "the offsets point at the samples, one after the other, to the end of the file",
      offsets.head? == some mdat && mdatEnd == b.size &&
      (List.range n).all (fun i =>
        offsets.getD i 0 + sizes.getD i 0 ==
          (if i + 1 < n then offsets.getD (i + 1) 0 else b.size))),
    (pre ++ "every sample starts as its codec says",
      (List.range n).all fun i =>
        let o := offsets.getD i 0
        match codec with
        | .animation => Png.getBe32 b o == sizes.getD i 0
        | .png => b.extract o (o + 8) == Png.pngSignature
        | .raw => sizes.getD i 0 == s.width * s.height * 4),
    (pre ++ "the sample description states codec, size, depth and one description",
      Png.getBe32 b (stsd + 4) == 1 &&
      b.extract (stsd + 12) (stsd + 16) ==
        (match codec with | .animation => "rle " | .png => "png " | .raw => "raw ").toUTF8 &&
      Png.getBe32 b (stsd + 8 + 32) == (s.width <<< 16) + s.height &&
      Png.getBe32 b (stsd + 8 + 82) >>> 16 == (if alpha || codec == .raw then 32 else 24) &&
      Png.getBe32 b (stsd + 8 + 82) % 65536 == 0xFFFF),
    (pre ++ "the description's extensions are colr, fiel and pasp",
      ext == #["colr", "fiel", "pasp"]),
    (pre ++ "64-bit offsets come with a 64-bit size of mdat, and only when asked for",
      (Png.getBe32 b (mdat - 16) == 1) == wideOff)]

/-- The checks of the atom tree. -/
def structureChecks (_ : Unit) : Array (String × Bool) :=
  structureOf "moving square, animation" movingSquare .animation false false ++
  structureOf "alpha noise, animation, 32 bits" alphaNoise .animation true false ++
  structureOf "moving square, png" movingSquare .png false false ++
  structureOf "130 dot frames, animation, 64-bit offsets" longDots .animation false true ++
  structureOf "odd size, png, 64-bit offsets" oddNoise .png true true ++
  structureOf "moving square, raw" movingSquare .raw false false ++
  structureOf "growing bar, raw, with alpha" growingBar .raw true false

/-- Three key frames of one pixel, each 13 bytes. -/
def handSamples : Array ByteArray :=
  #[sized [0, 0, 1, 1, 10, 20, 30, 0xFF, 0], sized [0, 0, 1, 1, 40, 50, 60, 0xFF, 0],
    sized [0, 0, 1, 1, 70, 80, 90, 0xFF, 0]]

/-- A file built by hand: five samples in chunks of two, two and one. -/
def handFive : HandMov :=
  { w := 2, h := 1, samples := #[sized [0, 0, 1, 0xFE, 1, 2, 3, 0xFF, 0],
      sized [0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 4, 5, 6, 0xFF, 0], sized [0, 0, 0],
      sized [0, 0, 1, 2, 9, 9, 9, 8, 8, 8, 0xFF, 0],
      sized [0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 7, 7, 7, 0xFF, 0]],
    perChunk := #[2, 2, 1], runs := #[(2, 3), (1, 10), (2, 1)], timescale := 30,
    keys := some #[1, 4] }

/-- The checks of the reader on files built by hand. -/
def handChecks (_ : Unit) : Array (String × Bool) :=
  let five := readMov handFive.build
  let frames := fun (r : Except AnimError FrameSeq) => match r with
    | .ok s => s.frames.toList.map (·.data)
    | .error _ => []
  let expect := [px [rgb 1 2 3, rgb 1 2 3], px [rgb 1 2 3, rgb 4 5 6], px [rgb 1 2 3, rgb 4 5 6],
    px [rgb 9 9 9, rgb 8 8 8], px [rgb 7 7 7, rgb 8 8 8]]
  let one : HandMov :=
    { w := 1, h := 1, samples := handSamples, perChunk := #[1, 1, 1], runs := #[(3, 5)],
      uniform := true }
  let oneFrames := [px [rgb 10 20 30], px [rgb 40 50 60], px [rgb 70 80 90]]
  let png := fun (c : Rgba) => (Image.new .rgb 2 2 c).writePng.toOption.getD ByteArray.empty
  let pngMov : HandMov :=
    { w := 2, h := 2, fmt := "png ", samples := #[png (rgb 1 2 3), png (rgb 4 5 6)],
      perChunk := #[2], runs := #[(2, 7)], timescale := 7 }
  #[("mov reader: a file with mdat first, chunks of several samples and a sound track",
      frames five == expect),
    ("mov reader: its durations, key frames and tracks",
      match readMovInfo handFive.build, five with
      | .ok i, .ok s => i.durations == #[3, 3, 10, 1, 1] && i.timeScale == 30 &&
          i.keys == #[true, false, false, true, false] && i.tracks == 2 &&
          i.offsets == #[27, 40, 64, 71, 90] &&
          s.delays == #[(1, 10), (1, 10), (1, 3), (1, 30), (1, 30)]
      | _, _ => false),
    ("mov reader: one size for all samples, a media header of version 1, 64-bit offsets",
      frames (readMov one.build) == oneFrames &&
      frames (readMov { one with mdhd1 := true }.build) == oneFrames &&
      frames (readMov { one with co64 := true }.build) == oneFrames &&
      frames (readMov { one with perChunk := #[3] }.build) == oneFrames),
    ("mov reader: PNG samples of another writer's layout, two in a chunk",
      frames (readMov pngMov.build) == [px (List.replicate 4 (rgb 1 2 3)),
        px (List.replicate 4 (rgb 4 5 6))]),
    ("mov reader: samples with no compression at 24 and 32 bits; a sample of another size is \
      refused",
      let raw : HandMov :=
        { w := 2, h := 1, fmt := "raw ", perChunk := #[1, 1], runs := #[(2, 1)],
          samples := #[⟨#[1, 2, 3, 4, 5, 6]⟩, ⟨#[9, 8, 7, 6, 5, 4]⟩] }
      let deep := { raw with depth := 32, samples := #[⟨#[7, 1, 2, 3, 0, 4, 5, 6]⟩] ,
                             perChunk := #[1], runs := #[(1, 1)] }
      frames (readMov raw.build) == [px [rgb 1 2 3, rgb 4 5 6], px [rgb 9 8 7, rgb 6 5 4]] &&
      frames (readMov deep.build) == [px [⟨1, 2, 3, 7⟩, ⟨4, 5, 6, 0⟩]] &&
      !isOk (readMov { raw with w := 3 }.build) && !isOk (readMov { deep with depth := 24 }.build)),
    ("mov reader: an edit list that plays the whole media is accepted, any other is refused",
      isOk (readMov { one with edits := #[(15, 0, 0x10000)] }.build) &&
      !isOk (readMov { one with edits := #[(15, 5, 0x10000)] }.build) &&
      !isOk (readMov { one with edits := #[(15, 0, 0x20000)] }.build) &&
      !isOk (readMov { one with edits := #[(5, 0, 0x10000), (10, 0, 0x10000)] }.build)),
    ("mov reader refuses: composition offsets", !isOk (readMov { one with ctts := true }.build)),
    ("mov reader refuses: a codec that it does not have, a depth of 16",
      (match readMov { one with fmt := "jpeg" }.build with
        | .error (.unsupported _) => true | _ => false) &&
      (match readMov { one with depth := 16 }.build with
        | .error (.unsupported _) => true | _ => false)),
    ("mov reader refuses: tables that disagree in the number of samples",
      !isOk (readMov { one with runs := #[(2, 5)] }.build) &&
      !isOk (readMov { one with runs := #[(4, 5)] }.build) &&
      !isOk (readMov { one with perChunk := #[1, 1] }.build) &&
      !isOk (readMov { one with perChunk := #[2, 2] }.build) &&
      !isOk (readMov { one with keys := some #[1, 4] }.build) &&
      !isOk (readMov { one with keys := some #[2, 1] }.build) &&
      !isOk (readMov { one with keys := some #[0] }.build)),
    ("mov reader refuses: a time scale of zero, a size of zero, no samples",
      !isOk (readMov { one with timescale := 0 }.build) &&
      !isOk (readMov { one with w := 0 }.build) &&
      !isOk (readMov { one with samples := #[], perChunk := #[], runs := #[] }.build)),
    ("mov reader refuses: a first frame that is larger than the stated frame",
      !isOk (readMov { pngMov with w := 3 }.build) &&
      (let long := handSamples.set! 0 (sized [0, 0, 1, 0xFD, 1, 2, 3, 0xFF, 0])
       !isOk (readMov { one with w := 2, samples := long }.build)))]

/-- A file built by hand of `n` frames of `w × h` pixels, each a sample of 7 bytes of the
Animation codec that changes nothing. -/
def stillMov (w h n : Nat) : ByteArray :=
  ({ w, h, samples := Array.replicate n (sized [0, 0, 0]), perChunk := #[n], runs := #[(n, 1)],
     uniform := true } : HandMov).build

/-- The checks of samples with no compression, of edit lists, and of the limits. -/
def limitChecks (_ : Unit) : Array (String × Bool) :=
  let refused := fun (r : Except AnimError ByteArray) =>
    match r with | .error (.invalidInput _) => true | _ => false
  let one : HandMov :=
    { w := 1, h := 1, samples := handSamples, perChunk := #[3], runs := #[(3, 5)] }
  let ok := fun (m : HandMov) => isOk (readMov m.build)
  let whole : Nat := 0x10000
  #[("mov raw: samples with no compression have 32 bits also without alpha",
      (infoOf (movOf movingSquare .raw false)).map (·.depth) == some 32 &&
      roundTrip movingSquare .raw false && roundTrip longDots .raw false),
    ("mov raw: a width that is not a multiple of 8 is refused; 8, 40 and 48 are written",
      refused (oddNoise.toMov .raw true) && refused (onePixel.toMov .raw false) &&
      refused (row.toMov .raw true) && !isOk (Writer.new 7 5 .raw) &&
      !isOk (Writer.new 12 8 .raw true) && isOk (Writer.new 8 5 .raw) &&
      roundTrip growingBar .raw true && roundTrip movingSquare .raw true &&
      roundTrip longDots .raw true),
    ("mov raw: the Animation codec and PNG samples take every width",
      isOk (Writer.new 7 5) && isOk (Writer.new 7 5 .png)),
    ("mov reader: an edit list must play the whole media: one tick less or more is refused",
      ok { one with edits := #[(15, 0, whole)] } && !ok { one with edits := #[(14, 0, whole)] } &&
      !ok { one with edits := #[(5, 0, whole)] } && !ok { one with edits := #[(16, 0, whole)] } &&
      !ok { one with edits := #[(0, 0, whole)] }),
    ("mov reader: the duration of an edit is in the time scale of the movie",
      ok { one with movieScale := some 600, edits := #[(300, 0, whole)] } &&
      !ok { one with movieScale := some 600, edits := #[(15, 0, whole)] } &&
      !ok { one with movieScale := some 600, edits := #[(100, 0, whole)] } &&
      ok { one with movieScale := some 7, edits := #[(3, 0, whole)] } &&
      ok { one with movieScale := some 7, edits := #[(4, 0, whole)] } &&
      !ok { one with movieScale := some 7, edits := #[(2, 0, whole)] }),
    ("mov reader: an edit list of version 1 is read: the whole media, a part, another start",
      ok { one with elst1 := true, edits := #[(15, 0, whole)] } &&
      !ok { one with elst1 := true, edits := #[(5, 0, whole)] } &&
      !ok { one with elst1 := true, edits := #[(15, 3, whole)] } &&
      !ok { one with elst1 := true, edits := #[(15, 0, 2 * whole)] } &&
      !ok { one with elst1 := true, edits := #[(2 ^ 32 + 15, 0, whole)] }),
    ("mov reader: the default limits read 40 frames of 1920 x 1080 pixels",
      match readMov (stillMov 1920 1080 40) with
      | .ok s => s.frames.size == 40 && s.width == 1920
      | .error _ => false),
    ("mov: 64-bit offsets start at a file of 2^32 bytes",
      !needsWideOffsets 0 && !needsWideOffsets (2 ^ 32 - 1) && needsWideOffsets (2 ^ 32) &&
      needsWideOffsets (2 ^ 33)),
    ("mov reader: frames one at a time are the frames of `readMov`, with number and delay",
      fixtures.all fun (_, s) =>
        let b := movOf s .animation true
        match readMov b, readMovFrames b (0, #[], #[])
          (fun (n, fs, ds) i im d => pure (if i == n then n + 1 else 0, fs.push im.data, ds.push d))
        with
        | .ok q, .ok (n, fs, ds) => n == q.frames.size && fs == q.frames.map (·.data) &&
            ds == q.delays && n == s.frames.size
        | _, _ => false),
    ("mov reader: one frame at a time needs the byte limit for one frame only; an error of the \
      function ends the reading",
      let b := movOf movingSquare
      let count := fun (lim : Limits) =>
        (readMovFrames b (0 : Nat) (fun n _ _ _ => pure (n + 1)) lim).toOption
      count { maxBytes := 48 * 32 * 4 } == some 12 &&
      count { maxBytes := 48 * 32 * 4 - 1 } == none &&
      !isOk (readMov b { maxBytes := 48 * 32 * 4 }) &&
      (match readMovFrames b (0 : Nat)
          (fun n i _ _ => if i == 3 then throw .truncated else pure (n + 1)) with
        | .error .truncated => true
        | _ => false)),
    ("mov: the writer takes 65535 frames and refuses one more; the reader reads them",
      let im := Image.new .rgba 1 1
      let full := (Writer.new 1 1).bind fun w0 =>
        (List.range 65535).foldlM (fun w _ => w.push im (1, 30)) w0
      match full with
      | .ok w => !isOk (w.push im (1, 30)) &&
          ((w.finish.toOption.bind infoOf).map (·.sizes.size)) == some 65535
      | .error _ => false)]

/-- A copy of `b` with the 32-bit number at `pos` replaced. -/
def poke32 (b : ByteArray) (pos v : Nat) : ByteArray :=
  b.extract 0 pos ++ u32 v ++ b.extract (pos + 4) b.size

/-- Refusals of damaged copies of the writer's files. -/
def rejectionChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let mut r : Array (String × Bool) := #[]
  let isTooLarge := fun (x : Except AnimError FrameSeq) =>
    match x with | .error (.tooLarge _) => true | _ => false
  for (cn, codec) in #[("animation", Codec.animation), ("png", Codec.png)] do
    let b := movOf onePixel codec
    let big := movOf movingSquare codec
    let t := tree big
    let at_ := fun (p : String) => (bodyOf t (stblPath ++ p)).1
    r := r ++ #[
      (s!"mov reject ({cn}): every shorter length of the file",
        b.size > 600 && (List.range b.size).all fun n => !isOk (readMov (b.extract 0 n))),
      (s!"mov reject ({cn}): a byte added at the end, a byte added at the start",
        !isOk (readMov (b.push 0)) && !isOk (readMov (ByteArray.empty.push 0 ++ b))),
      (s!"mov reject ({cn}): the caps on pixels, frames and bytes",
        isTooLarge (readMov big { maxPixels := 100 }) &&
        isTooLarge (readMov big { maxFrames := 3 }) &&
        isTooLarge (readMov big { maxBytes := 5000 }) && isOk (readMov big AnimFiles.tight)),
      (s!"mov reject ({cn}): a sample offset moved by one byte, forward or back",
        (List.range movingSquare.frames.size).all fun i =>
          let p := at_ "stco" + 8 + 4 * i
          !isOk (readMov (poke32 big p (Png.getBe32 big p + 1))) &&
          !isOk (readMov (poke32 big p (Png.getBe32 big p - 1)))),
      (s!"mov reject ({cn}): an offset outside the media data, a size beyond the file",
        !isOk (readMov (poke32 big (at_ "stco" + 8) 40)) &&
        !isOk (readMov (poke32 big (at_ "stco" + 8) 0xFFFFFFF0)) &&
        !isOk (readMov (poke32 big (at_ "stsz" + 12) 0x7FFFFFFF))),
      (s!"mov reject ({cn}): a sample size changed by one",
        (List.range movingSquare.frames.size).all fun i =>
          let p := at_ "stsz" + 12 + 4 * i
          !isOk (readMov (poke32 big p (Png.getBe32 big p - 1)))),
      (s!"mov reject ({cn}): counts of the tables changed",
        !isOk (readMov (poke32 big (at_ "stsz" + 8) (movingSquare.frames.size - 1))) &&
        !isOk (readMov (poke32 big (at_ "stsz" + 8) 0xFFFFFFFF)) &&
        !isOk (readMov (poke32 big (at_ "stco" + 4) 0xFFFFFFFF)) &&
        !isOk (readMov (poke32 big (at_ "stts" + 4) 0x10000000)) &&
        !isOk (readMov (poke32 big (at_ "stts" + 8) 0xFFFFFFFF)) &&
        !isOk (readMov (poke32 big (at_ "stsc" + 4) 0)) &&
        !isOk (readMov (poke32 big (at_ "stsc" + 12) 2)) &&
        !isOk (readMov (poke32 big (at_ "stsd" + 4) 0))),
      (s!"mov reject ({cn}): a width that the samples do not have",
        !isOk (readMov (poke32 big (at_ "stsd" + 8 + 32)
          (((movingSquare.width - 1) <<< 16) + movingSquare.height)))),
      (s!"mov reject ({cn}): no moov, two moov, an atom size of 3, a size past the end",
        let (m, mEnd) := bodyOf t "moov"
        !isOk (readMov (big.extract 0 (m - 8) ++ big.extract mEnd big.size)) &&
        !isOk (readMov (big ++ big.extract (m - 8) mEnd)) &&
        !isOk (readMov (poke32 big (m - 8) 3)) &&
        !isOk (readMov (poke32 big (m - 8) 0x7FFFFFFF)) &&
        !isOk (readMov (poke32 big (m - 4) 0x6D6F6F78)))]
  r := r.push ("mov reject: an empty file, a PNG file, 64 zero bytes",
    !isOk (readMov ByteArray.empty) && !isOk (readMov (Png.filledBytes 64)) &&
    !isOk (readMov ((Image.new .rgb 2 2).writePng.toOption.getD ByteArray.empty)))
  return r

/-- The checks of mutated copies: each ends in a value or an error; the number of refusals. -/
def mutationChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let mut r : Array (String × Bool) := #[]
  for (nm, s, alpha) in #[("1 x 1", onePixel, false), ("moving square", movingSquare, false),
      ("transparent", transparentFrames, true), ("odd noise", oddNoise, false)] do
    for (cn, codec) in #[("animation", Codec.animation), ("png", Codec.png)] do
      let b := movOf s codec alpha
      let (ok, bad) := AnimFiles.mutate b 400 (7 + b.size.toUInt32) fun m =>
        isOk (readMov m AnimFiles.tight)
      r := r.push (s!"mutated mov ({nm}, {cn}): 400 copies end in a value or an error",
        ok + bad == 400)
      r := r.push (s!"mutated mov ({nm}, {cn}): most are refused", bad > 250)
      let (ok2, bad2) := AnimFiles.mutate b 200 (3 + b.size.toUInt32) fun m =>
        isOk (readMovInfo m AnimFiles.tight)
      r := r.push (s!"mutated mov ({nm}, {cn}): the information of 200 copies ends in a value \
        or an error", ok2 + bad2 == 200)
  let hand := handFive.build
  let (ok, bad) := AnimFiles.mutate hand 600 11 fun m => isOk (readMov m AnimFiles.tight)
  r := r.push ("mutated mov (built by hand): 600 copies end in a value or an error",
    ok + bad == 600 && bad > 300)
  return r

/-- The SHA-256 of bytes, in hexadecimal. -/
def sha (b : ByteArray) : String := Sha256.hex (Sha256.hash b)

/-- Determinism and pinned digests. -/
def digestChecks (_ : Unit) : Array (String × Bool) :=
  #[("mov: two encodings of one sequence are the same bytes",
      fixtures.all fun (_, s) =>
        (s.toMov .animation true).toOption == (s.toMov .animation true).toOption &&
          (s.toMov .png true).toOption == (s.toMov .png true).toOption),
    ("mov: the writer one frame at a time gives the bytes of `toMov`",
      let w := (Writer.new movingSquare.width movingSquare.height).bind fun w0 =>
        (movingSquare.frames.zip movingSquare.delays).foldlM (fun w (f, d) => w.push f d) w0
      (w.bind Writer.finish).toOption == some (movOf movingSquare) &&
        (movOf movingSquare).size > 0),
    ("mov: pinned SHA-256 of the moving square, Animation codec",
      sha (movOf movingSquare) ==
        "a0abfb47643e187eeee07794fec37d7028b48c215b907e3a4f6cebed72be36a4"),
    ("mov: pinned SHA-256 of the moving square, PNG codec",
      sha (movOf movingSquare .png) ==
        "46a18c5be9a2ca2f76b551e856febce8bc06b5e4aa5adedbadce619c2801b4bc"),
    ("mov: pinned SHA-256 of the transparent frames, Animation codec with alpha",
      sha (movOf transparentFrames .animation true) ==
        "580f051be849395664c68dff901c0cb0af9de1211a9084a40df2330028293e39")]

/-- The animations of the gallery through both codecs: the frames come back exactly, and the
durations add up to the frame count over the frame rate. -/
def galleryChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let mut r : Array (String × Bool) := #[]
  for (nm, a) in PILeanTest.Examples.animations do
    let s := a.frameSeq
    for (cn, codec) in #[("animation", Codec.animation), ("png", Codec.png)] do
      let b := movOf s codec
      r := r.push (s!"mov gallery: {nm} round trips exactly ({cn})",
        match readMov b with | .ok x => sameFrames x s | .error _ => false)
      r := r.push (s!"mov gallery: the duration of {nm} is frames / fps exactly ({cn})",
        match infoOf b with
        | some i => i.durations.size == a.frameCount && i.movieTimeScale == i.timeScale &&
            i.movieDuration * (max a.fps 1) == a.frameCount * i.timeScale &&
            i.durations.foldl (· + ·) 0 == i.movieDuration
        | none => false)
  let short : Animation := { Examples.Animations.wave with duration := 0.2 }
  r := r.push ("mov gallery: `Animation.toMov` draws one frame at a time and gives the file of \
    the frame sequence",
    short.toMov.toOption == some (movOf short.frameSeq) && (movOf short.frameSeq).size > 0 &&
    (short.toMov .png).toOption == some (movOf short.frameSeq .png))
  return r

/-- The groups of checks, by name. -/
def groups : Array (String × (Unit → Array (String × Bool))) :=
  #[("codec", rleChecks), ("round trips", roundTripChecks),
    ("time", timeChecks), ("atom tree", structureChecks),
    ("files built by hand", handChecks), ("raw, edit lists and limits", limitChecks),
    ("refusals", rejectionChecks),
    ("mutations", mutationChecks), ("digests", digestChecks),
    ("gallery", galleryChecks)]

/-- All pure checks. -/
def checks (_ : Unit) : Array (String × Bool) := groups.flatMap fun (_, f) => f ()

/-- Runs the groups one after the other and prints the failures and the time of each group. -/
def run : IO UInt32 := do
  let mut bad := 0
  let mut all := 0
  for (nm, f) in groups do
    let t0 ← IO.monoMsNow
    let r ← IO.lazyPure f
    for (name, ok) in r do
      if !ok then IO.println s!"FAIL {name}"
    bad := bad + (r.filter (!·.2)).size
    all := all + r.size
    let ms := (← IO.monoMsNow) - t0
    IO.println s!"video checks, {nm}: {(r.filter (·.2)).size} of {r.size} hold, {ms} ms"
  IO.println s!"video checks: {all - bad} of {all} hold"
  return (if bad == 0 then 0 else 1)

end PILeanTest.Video
