/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILeanTest.H264Data
import PILean.Trust.Sha256

/-!
# H.264 and MP4 tests

The player copy (`FrameSeq.toMp4`) against the reader of `PILean.Video.Mp4Read` and
`PILean.Video.H264.Read`, which is written from the standard and shares only its constant tables
with the encoder:

* the conversion: the coefficients from the rational values, and the largest round-trip error,
  over all 2^24 colours, of `toYcc` then `toRgb` for both ranges;
* the tables: each code table is a prefix code, and the decoder's search reads each code back;
* lossless round trips: for every clip of `H264Data.clips` and every setting of
  `H264Data.settings` (each `Intra_16x16` and `Intra_4x4` mode alone, `I_PCM` alone, inter
  without skipping, inter only, key-frame intervals, the limited range), the decoded Y′CbCr is
  the encoder's input exactly, the RGB is within the bound of the conversion, the delays are the
  same rationals, and the decoder's count of macroblock types shows the forced mode in use;
* property tests over random sizes (1 to 70 on a side) and random clips;
* long still stretches cost a few bytes a frame (`P_Skip`);
* the container: the box tree, `moov` before `mdat`, `stss` against the key frames, exact
  durations, `co64` on request;
* refusals of the writer, typed errors of the reader on truncated, mutated and hostile files,
  and fuzzing of the reader on mutated files (a value or an error, never a panic);
* pinned SHA-256 digests of three files.

## Planted defects

Each change below was made to the source by a script, one at a time; the checks of this module
(`pilean-test --h264-checks`) failed for every one of them, and passed again after the change was
taken back. The column "caught by" names a check that failed.

| Change | File | Caught by |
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
| The `P_Skip` vector ignores a still left neighbour | `Encode` | round trip, scroll 128 × 48 |
| `frame_num` does not advance | `Encode` | round trip, one pixel (the decoder checks `frame_num`) |
| No emulation prevention before a byte of 3 | `Bits` | round trip, column 1 × 33 |
| The Cb coefficient of red off by one | `Color` | conversion: the full-range coefficients |
| `avcC` states lengths of 3 bytes | `Mp4` | round trip, one pixel |
| The first level after the trailing ones not raised by 2 | `Read` | round trip, odd noise 7 × 5 |
| `nC` rounds down | `Read` | round trip, odd noise 7 × 5 |
| The horizontal bypass sum runs down the columns | `Read` | round trip, odd noise 7 × 5 |
| Samples to the right of the macroblock count as available | `Read` | round trip, flat 37 × 23, intra4 mode 3 |
| Diagonal down left: the corner sample weighs 2 | `Read` | round trip, column 1 × 33, intra4 mode 3 |
| The `P_Skip` vector ignores a still neighbour above | `Read` | round trip, scroll noise 128 × 48, inter only |
| The DC levels of `Intra_16x16` transposed | `Read` | round trip, odd noise 7 × 5, intra16 mode 2 |
| Key-frame numbers off by one | `Mp4Read` | key frames every 3 frames |
| Cb and Cr swapped in the RGB | `Mp4Read` | round trip, one pixel |

One more change was tried and is equivalent, so no check can catch it: in the decoder, not
copying the neighbour A into B and C on the first line of macroblocks (8.4.1.3.1). For a
16 × 16 partition, A is then the only neighbour with reference index 0 when it is inter, so the
predictor is its vector either way, and the median of three zero vectors when it is intra.
-/

namespace PILeanTest.VideoH264

-- The checks are functions, and their closed parts stay inside them: a program that links this
-- module does not compute them when it starts.
set_option compiler.extract_closed false

open PILean PILean.Anim PILean.Video PILeanTest.AnimData PILeanTest.VideoData
  PILeanTest.H264Data

/-- The largest round-trip error of `toYcc` then `toRgb` with the full range, over all 2^24
colours. -/
def fullBound : Nat := 1

/-- The largest round-trip error of `toYcc` then `toRgb` with the limited range, over all 2^24
colours. -/
def limitedBound : Nat := 2

/-- The largest difference of a component between two RGBA frames (alpha not counted). -/
def maxDiff (a b : ByteArray) : Nat := Id.run do
  if a.size != b.size then return 1000
  let mut m := 0
  for i in [0:a.size] do
    if i % 4 != 3 then
      let (x, y) := (a[i]!.toNat, b[i]!.toNat)
      m := max m (if x ≥ y then x - y else y - x)
  return m

/-- The conversion checks. With `exhaustive`, the bounds are checked over all 2^24 colours; if
not, over every eleventh red value. -/
def colorChecks (exhaustive : Bool) : Array (String × Bool) :=
  let reds := if exhaustive then List.range 256 else (List.range 24).map (11 * ·)
  let f := H264.forwardMatrix .full
  let l := H264.forwardMatrix .limited
  #[("conversion: each row of the full-range matrix sums to 2^16, 0 and 0",
      f[0]! + f[1]! + f[2]! == 65536 && f[4]! + f[5]! + f[6]! == 0 && f[8]! + f[9]! + f[10]! == 0),
    ("conversion: each row of the limited-range matrix sums to 219/255, 0 and 0 of 2^16",
      l[0]! + l[1]! + l[2]! == H264.fixed 219 255 && l[4]! + l[5]! + l[6]! == 0 &&
        l[8]! + l[9]! + l[10]! == 0),
    ("conversion: the full-range coefficients are those of BT.709 times 2^16, rounded",
      f == #[13933, 46871, 4732, 0, -7509, -25259, 32768, 8388608,
        32768, -29763, -3005, 8388608]),
    ("conversion: the limited-range coefficients are those of BT.709 times 2^16, rounded",
      l == #[11966, 40254, 4064, 1048576, -6596, -22188, 28784, 8388608,
        28784, -26145, -2639, 8388608]),
    ("conversion: the inverse coefficients are those of BT.709 times 2^16, rounded",
      H264.inverseMatrix .full == #[65536, 103206, 12276, 30679, 121609] &&
        H264.inverseMatrix .limited == #[76309, 117489, 13975, 34925, 138438]),
    ("conversion: black, white and grays are Y′ = gray, Cb = Cr = 128 (full range)",
      (List.range 256).all fun v => H264.toYcc f v.toUInt8 v.toUInt8 v.toUInt8 ==
        (v.toUInt8, 128, 128)),
    ("conversion: white is 235 and black is 16 in the limited range",
      H264.toYcc l 255 255 255 == (235, 128, 128) && H264.toYcc l 0 0 0 == (16, 128, 128)),
    (s!"conversion: the round trip is within {fullBound} (full range)",
      H264.roundTripError .full reds ≤ fullBound),
    (s!"conversion: the round trip is within {limitedBound} (limited range)",
      H264.roundTripError .limited reds ≤ limitedBound),
    (s!"conversion: the bound {fullBound} is reached (full range)",
      H264.roundTripError .full reds == fullBound || !exhaustive),
    (s!"conversion: the bound {limitedBound} is reached (limited range)",
      H264.roundTripError .limited reds == limitedBound || !exhaustive)]

/-- True if each code of the table rows (lengths, codes) is a prefix code: no code is a prefix
of another, every code fits its length, and the Kraft sum is at most 1. -/
def prefixCode (lens codes : Array Nat) : Bool := Id.run do
  let es := (lens.zip codes).filter (·.1 > 0)
  for (l, c) in es do
    if c ≥ 1 <<< l then return false
  for h : i in [0:es.size] do
    for h' : j in [0:es.size] do
      if i != j then
        let (li, ci) := es[i]
        let (lj, cj) := es[j]
        if li ≤ lj && cj >>> (lj - li) == ci then return false
  let kraft := es.foldl (fun s (l, _) => s + (1 <<< (16 - l))) 0
  return kraft ≤ 1 <<< 16

/-- The checks of the code tables: prefix codes, and the decoder reads each code back. -/
def tableChecks (_ : Unit) : Array (String × Bool) :=
  #[("tables: each column of coeff_token is a prefix code",
      (List.range 4).all fun t => prefixCode H264.coeffTokenLen[t]! H264.coeffTokenCode[t]!),
    ("tables: each row of total_zeros is a prefix code",
      (List.range 15).all fun t => prefixCode H264.totalZerosLen[t]! H264.totalZerosCode[t]!),
    ("tables: each row of run_before is a prefix code",
      (List.range 7).all fun t => prefixCode H264.runBeforeLen[t]! H264.runBeforeCode[t]!),
    ("tables: the decoder reads every coeff_token back",
      (List.range 4).all fun t => (List.range 68).all fun k =>
        let len := H264.coeffTokenLen[t]![k]!
        len == 0 || H264.readCodeOf H264.coeffTokenLen[t]! H264.coeffTokenCode[t]!
          (H264.coeffTokenCode[t]![k]! <<< (32 - len)) == some (k, len)),
    ("tables: coded_block_pattern maps each code number to a different pattern",
      (List.range 16).all (fun k => H264.cbpIntra.contains k && H264.cbpInter.contains k)),
    ("tables: the zig-zag scan visits each position once",
      (List.range 16).all (H264.zigzag.contains ·))]

/-- The Y′CbCr input of the encoder for a sequence: frame after frame, three planes. -/
def yccInput (range : H264.Range) (s : FrameSeq) : Array ByteArray :=
  s.frames.map (yccOf range)

/-- The outcome of a round trip of a sequence through the writer and the reader. -/
structure Trip where
  /-- The file was written. -/
  written : Bool
  /-- The Y′CbCr frames read back are the encoder's input. -/
  lossless : Bool
  /-- The largest difference of a component of the RGB read back and the source. -/
  rgbError : Nat
  /-- The delays read back are the same rationals. -/
  delays : Bool
  /-- The decoder's counts of macroblock types and modes. -/
  stats : H264.Stats
  /-- The size of the file. -/
  bytes : Nat

/-- The round trip of a sequence with the settings `o`. -/
def trip (s : FrameSeq) (o : Mp4Options) : Trip :=
  match s.toMp4 o with
  | .error _ => { written := false, lossless := false, rgbError := 1000, delays := false
                  stats := {}, bytes := 0 }
  | .ok b =>
    let ycc := readMp4Ycc b
    let rgb := readMp4 b
    let (lossless, stats) := match ycc with
      | .ok (fs, st) => (fs == yccInput o.range s, st)
      | .error _ => (false, {})
    let (err, delays) := match rgb with
      | .ok r =>
        (if r.frames.size != s.frames.size then 1000 else
          (r.frames.zip s.frames).foldl (fun m (a, b) =>
            max m (maxDiff a.data (b.toRgbaData.getD .empty))) 0,
         r.delays.size == s.delays.size &&
          (r.delays.zip s.delays).all fun (a, b) => a.1 * b.2 == b.1 * a.2)
      | .error _ => (1000, false)
    { written := true, lossless, rgbError := err, delays, stats, bytes := b.size }

/-- True if the stats show no type or mode in use that the setting excludes (`I_PCM` stands in
where a forced `Intra_16x16` mode lacks its neighbours, and DC where a forced `Intra_4x4` mode
does); `tripChecks` checks that each mode is in use somewhere. -/
def forcedInUse (name : String) (st : H264.Stats) : Bool :=
  if name == "pcm" then st.pcm > 0 && st.intra16.all (· == 0) && st.intra4.all (· == 0)
  else if name.startsWith "intra16 mode " then
    let m := (name.drop 13).toNat!
    (List.range 4).all (fun k => k == m || st.intra16[k]! == 0) && st.intra4.all (· == 0)
  else if name.startsWith "intra4 mode " then
    let m := (name.drop 12).toNat!
    (List.range 9).all (fun k => k == m || k == 2 || st.intra4[k]! == 0) &&
      st.intra16.all (· == 0)
  else true

/-- The round trips of every clip with every setting. -/
def tripChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let mut r : Array (String × Bool) := #[]
  let mut modes16 : Array Nat := Array.replicate 4 0
  let mut modes4 : Array Nat := Array.replicate 9 0
  for (cn, s) in clips do
    for (sn, o) in settings do
      let t := trip s o
      let bound := if o.range == .full then fullBound else limitedBound
      r := r.push (s!"mp4 {cn}, {sn}: the decoded Y′CbCr is the input, the RGB within \
        {bound}, the delays exact", t.written && t.lossless && t.rgbError ≤ bound && t.delays)
      if forcedInUse sn t.stats then pure () else
        r := r.push (s!"mp4 {cn}, {sn}: no type or mode that the setting excludes is in use",
        false)
      modes16 := (modes16.zip t.stats.intra16).map fun (a, b) => a + b
      modes4 := (modes4.zip t.stats.intra4).map fun (a, b) => a + b
  r := r.push ("mp4: every Intra_16x16 mode and every Intra_4x4 mode occurs in the round trips",
    modes16.all (· > 0) && modes4.all (· > 0))
  return r

/-- A pseudo-random number generator step. -/
def next (s : UInt32) : UInt32 := lcg s

/-- Property tests: clips of random sizes (1 to 70 on a side), random kinds (noise, flat,
gradient, still) and random settings, each round trip lossless. -/
def propertyChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let mut r : Array (String × Bool) := #[]
  let mut seed : UInt32 := 2024
  for k in [0:24] do
    seed := next seed
    let w := (seed >>> 16).toNat % 70 + 1
    seed := next seed
    let h := (seed >>> 16).toNat % 70 + 1
    seed := next seed
    let kind := (seed >>> 16).toNat % 4
    seed := next seed
    let (sn, o) := settings[(seed >>> 16).toNat % settings.size]!
    let n := 2 + k % 3
    let s := match kind with
      | 0 => noiseClip w h n (k + 1)
      | 1 => clip w h n (flatFrame w h (k % 5))
      | 2 => clip w h n (gradientFrame w h)
      | _ => clip w h n fun i => if i % 2 == 0 then flatFrame w h 3 0 else noise 7 w h
    let t := trip s o
    let bound := if o.range == .full then fullBound else limitedBound
    r := r.push (s!"property {k}: {w}x{h}, kind {kind}, {sn}: lossless",
      t.written && t.lossless && t.rgbError ≤ bound && t.delays)
  return r

/-- The bytes of the samples of a file, from its tables. -/
def sampleSizes (b : ByteArray) : Array Nat :=
  match readMp4Info b with
  | .ok i => i.sizes
  | .error _ => #[]

/-- Checks of compression: still frames cost a few bytes, a moved square is found by the motion
search, and flat frames compress far below their raw size. -/
def compressionChecks (_ : Unit) : Array (String × Bool) :=
  let still := clip 160 96 12 fun _ => flatFrame 160 96 3 2
  let moving := clip 160 96 6 (flatFrame 160 96 16)
  let stillSizes := sampleSizes ((still.toMp4).toOption.getD .empty)
  let movingSizes := sampleSizes ((moving.toMp4).toOption.getD .empty)
  let noMotion := sampleSizes ((moving.toMp4 { tools := { inter := false } }).toOption.getD .empty)
  let t := trip still {}
  #[("mp4: a still frame after the first is at most 12 bytes (skipped macroblocks)",
      stillSizes.size == 12 && (stillSizes.extract 1 12).all (· ≤ 12)),
    ("mp4: the still clip's later frames are all P_Skip",
      t.stats.skip == 11 * 60),
    ("mp4: with motion search, the frames of a moving square are smaller than without",
      movingSizes.size == 6 && noMotion.size == 6 &&
        (movingSizes.extract 1 6).foldl (· + ·) 0 < (noMotion.extract 1 6).foldl (· + ·) 0),
    ("mp4: a flat key frame of 160 x 96 is below a tenth of its raw size",
      stillSizes.size == 12 && stillSizes[0]! * 10 < 160 * 96 * 3),
    ("mp4: the motion search uses inter macroblocks for a moving square",
      (trip moving {}).stats.inter > 0)]

/-- Checks of the container. -/
def containerChecks (_ : Unit) : Array (String × Bool) :=
  let s := clip 40 30 7 (flatFrame 40 30 3)
  let s := { s with delays := #[(1, 30), (1, 30), (1, 7), (2, 7), (1, 30), (1, 1000), (1, 30)] }
  let b := (s.toMp4 { keyInterval := 3 }).toOption.getD .empty
  let t := tree b
  let kinds := t.map (·.1)
  let wide := (s.toMp4 { wideOffsets := true }).toOption.getD .empty
  #[("mp4: the boxes are ftyp, moov, mdat in that order",
      (kinds.filter (!·.contains '/')) == #["ftyp", "moov", "mdat"]),
    ("mp4: the sample table has stsd, stts, stss, stsc, stsz, stco",
      ["stsd", "stts", "stss", "stsc", "stsz", "stco"].all fun k =>
        kinds.contains (stblPath ++ k)),
    ("mp4: key frames every 3 frames are frames 1, 4 and 7",
      match readMp4Info b with
      | .ok i => i.keys == #[true, false, false, true, false, false, true]
      | .error _ => false),
    ("mp4: the delays read back are the same rationals",
      match readMp4 b with
      | .ok r => r.delays.map (fun d => reduceFrac d.1 d.2) ==
          s.delays.map (fun d => reduceFrac d.1 d.2)
      | .error _ => false),
    ("mp4: the time scale is the least multiple of 600 of the denominators (21000)",
      match readMp4Info b with
      | .ok i => i.timeScale == 21000
      | .error _ => false),
    ("mp4: wide offsets give co64 and the same frames",
      (tree wide).any (·.1 == stblPath ++ "co64") && (readMp4Ycc wide).toOption.map (·.1) == (readMp4Ycc b).toOption.map (·.1) &&
        (readMp4Ycc b).toOption.isSome),
    ("mp4: the size in the file is the frame's size (cropping)",
      match readMp4Info b with
      | .ok i => i.width == 40 && i.height == 30
      | .error _ => false),
    ("mp4: every frame of an all-key file is a key frame and there is no stss",
      let k := (s.toMp4 { keyInterval := 1 }).toOption.getD .empty
      !(tree k).any (·.1 == stblPath ++ "stss") &&
        (readMp4Info k).toOption.map (·.keys.all id) == some true)]

/-- Checks of the writer's refusals. -/
def refusalChecks (_ : Unit) : Array (String × Bool) :=
  let isInvalid := fun (x : Except AnimError ByteArray) => match x with
    | .error (.invalidInput _) => true
    | _ => false
  let isInvalidW := fun (x : Except AnimError Mp4Writer) => match x with
    | .error (.invalidInput _) => true
    | _ => false
  let s := clip 8 8 2 (flatFrame 8 8 1)
  #[("mp4 writer: a width of 0 is refused", isInvalidW (Mp4Writer.new 0 8)),
    ("mp4 writer: a side beyond H.264's levels is refused", isInvalidW (Mp4Writer.new 16881 16)),
    ("mp4 writer: too many macroblocks are refused", isInvalidW (Mp4Writer.new 16880 16880)),
    ("mp4 writer: the largest size of the largest level is accepted",
      (Mp4Writer.new 8192 4352).toOption.isSome),
    ("mp4 writer: a frame that is not opaque is refused",
      isInvalid ({ s with frames := s.frames.set! 1 (noise 3 8 8 true) }.toMp4)),
    ("mp4 writer: a delay of 0 is refused",
      isInvalid ({ s with delays := #[(1, 30), (0, 30)] }.toMp4)),
    ("mp4 writer: a frame of another size is refused",
      isInvalid ({ s with frames := s.frames.push (Image.new .rgba 9 8 gray)
                          delays := s.delays.push (1, 30) }.toMp4)),
    ("mp4 writer: no frames are refused", isInvalid ({ s with frames := #[], delays := #[] }.toMp4))]

/-- The `level_idc` of the sequence parameter set of a file. -/
def levelOf (b : ByteArray) : Nat :=
  match readMp4Info b with
  | .ok i => i.sps[3]!.toNat
  | .error _ => 0

/-- Checks of the levels (Table A-1) and of the limits that follow from them. -/
def levelChecks (_ : Unit) : Array (String × Bool) :=
  let isInvalid := fun (x : Except AnimError ByteArray) => match x with
    | .error (.invalidInput _) => true
    | _ => false
  let fast := clip 16 16 1 (flatFrame 16 16 1)
  let s720 := { clip 1280 720 2 (flatFrame 1280 720 1) with delays := #[(2, 61), (2, 61)] }
  let vertical := clip 64 192 4 fun i => gen 64 192 fun x y =>
    let t := (y + 80 * (3 - i)) % 512
    ⟨(t / 2).toUInt8, (255 - t / 2).toUInt8, (x * 4).toUInt8, 255⟩
  let vt := trip vertical { tools := { searchRange := 128 } }
  #[("levels: 1080p at 60 frames a second is level 4.2", H264.levelFor 120 68 489600 0 == 42),
    ("levels: 1080p at 1 frame a second needs level 4 for its frame size",
      H264.levelFor 120 68 8160 0 == 40),
    ("levels: 720p at 30 frames a second is level 3.1, a little more is 3.2",
      H264.levelFor 80 45 108000 0 == 31 && H264.levelFor 80 45 111600 0 == 32),
    ("levels: the bit rate counts with the factor 4 of High 4:4:4 Predictive",
      H264.levelFor 1 1 1 (4 * 64000) == 10 && H264.levelFor 1 1 1 (4 * 64000 + 1) == 11),
    ("levels: no level fits 16.8 million macroblocks a second",
      !H264.levelFits 1 1 16711681 0 && H264.levelFits 1 1 16711680 0),
    ("levels: a frame rate of 30.5 counts as 31 (720p: level 3.2)",
      levelOf (s720.toMp4.toOption.getD .empty) == 32),
    ("mp4 writer: a frame rate that no level permits is refused",
      isInvalid ({ fast with delays := #[(1, 20000000)] }.toMp4)),
    ("mp4 writer: vertical motion vectors stay within the range of every level (±64 samples)",
      vt.written && vt.lossless && vt.stats.maxMvy ≤ 4 * 64)]

/-- A file of the small test clip, and its frames. -/
def smallFile : ByteArray :=
  ((clip 40 30 4 (flatFrame 40 30 3)).toMp4 { keyInterval := 2 }).toOption.getD .empty

/-- True if the reader gives a value or an error of one of the reader's kinds. A panic of
Lean's runtime prints a message and returns a default value, which this check cannot see; the
reader's bounds (`PILeanTest.Bounds`) run fuzzed and truncated files in a child process that
aborts on a panic. -/
def readsOrErrs (b : ByteArray) : Bool :=
  match readMp4Ycc b with
  | .ok _ => true
  | .error (.malformed _) | .error .truncated | .error (.unsupported _)
  | .error (.tooLarge _) => true
  | .error (.invalidInput _) => false

/-- Checks of the reader on damaged and hostile files. -/
def readerChecks (_ : Unit) : Array (String × Bool) := Id.run do
  let b := smallFile
  let mut r : Array (String × Bool) := #[
    ("mp4 reader: the small file reads", (readMp4Ycc b).toOption.isSome),
    ("mp4 reader: an empty file is an error", (readMp4Ycc ByteArray.empty).toOption.isNone),
    ("mp4 reader: a QuickTime file of the Animation codec is unsupported",
      match readMp4Ycc (((clip 8 8 2 (flatFrame 8 8 1)).toMov).toOption.getD .empty) with
      | .error (.unsupported _) => true
      | _ => false),
    ("mp4 reader: a frame larger than the limits is refused before decoding",
      match readMp4Ycc b { maxPixels := 100, maxFrames := 10, maxBytes := 1 <<< 20 } with
      | .error (.tooLarge _) => true
      | _ => false),
    ("mp4 reader: more frames than the limits are refused",
      match readMp4Ycc b { maxPixels := 1 <<< 20, maxFrames := 2, maxBytes := 1 <<< 20 } with
      | .error (.tooLarge _) => true
      | _ => false)]
  -- Every truncation of the file.
  let mut truncOk := true
  for k in [0:b.size] do
    truncOk := truncOk && readsOrErrs (b.extract 0 k) &&
      (readMp4Ycc (b.extract 0 k)).toOption.isNone
  r := r.push (s!"mp4 reader: each of the {b.size} truncations of the small file is an error",
    truncOk)
  -- Streams built by hand.
  let isUnsupported := fun (x : Except AnimError (Array ByteArray × H264.Stats)) => match x with
    | .error (.unsupported _) => true
    | _ => false
  let isMalformed := fun (x : Except AnimError (Array ByteArray × H264.Stats)) => match x with
    | .error (.malformed _) => true
    | _ => false
  let black := ByteArray.mk (Array.replicate (3 * 256) 0)
  let pcmFile := fun (pps : ByteArray) (deblock : Nat × Int × Int) =>
    handMp4 16 16 (handSps 1 1 16 16) pps #[pcmIdr 1 0 deblock]
  r := r ++ #[
    ("mp4 reader: a hand-built I_PCM picture decodes",
      (readMp4Ycc (pcmFile (handPps) (1, 0, 0))).toOption.map (·.1) == some #[black]),
    ("mp4 reader: deblocking on with offsets of ±6 decodes the same samples (at QP 0 it changes \
      none)",
      (readMp4Ycc (pcmFile (handPps) (0, 6, -6))).toOption.map (·.1) == some #[black]),
    ("mp4 reader: a deblocking offset of 7 is malformed",
      isMalformed (readMp4Ycc (pcmFile (handPps) (0, 7, 0))) &&
        isMalformed (readMp4Ycc (pcmFile (handPps) (2, 0, -7)))),
    ("mp4 reader: a chroma QP offset other than 0 is unsupported",
      isUnsupported (readMp4Ycc (pcmFile (handPps 1) (1, 0, 0))) &&
        isUnsupported (readMp4Ycc (pcmFile (handPps 0 (some (-2))) (1, 0, 0)))),
    ("mp4 reader: a picture cropped by 16 samples or more on a side is unsupported",
      isUnsupported (readMp4Ycc (cropBomb 64 64 3)) &&
        isUnsupported (readMp4Ycc (handMp4 16 16 (handSps 2 1 16 16) (handPps) #[pcmIdr 2]))),
    ("mp4 reader: decoding work beyond the limit is refused before decoding",
      match readMp4Ycc (skipRun 32 32 20) { maxWork := 3 * 512 * 512 * 10 } with
      | .error (.tooLarge _) => true
      | _ => false),
    ("mp4 reader: decoding work within the limit is done",
      (readMp4Ycc (skipRun 4 4 5) { maxWork := 3 * 64 * 64 * 6 }).toOption.isSome)]
  -- Fuzz: random bytes changed in the file.
  let mut seed : UInt32 := 77
  let mut fuzzOk := true
  let mut decoded := 0
  for _ in [0:400] do
    let mut m := b
    seed := next seed
    let count := 1 + (seed >>> 16).toNat % 4
    for _ in [0:count] do
      seed := next seed
      let pos := (seed >>> 8).toNat % b.size
      seed := next seed
      m := m.set! pos (seed >>> 16).toUInt8
    fuzzOk := fuzzOk && readsOrErrs m
    if (readMp4Ycc m).toOption.isSome then decoded := decoded + 1
  r := r.push ("mp4 reader: 400 files with random bytes changed each read or end in an error",
    fuzzOk)
  return r

/-- The SHA-256 of three files, in hexadecimal. -/
def digests : Array (String × FrameSeq × Mp4Options × String) := #[
  ("flat 37x23", clip 37 23 5 (flatFrame 37 23 3), {},
    "f21a50e4b866add61824751cdd87593bb38179c1cecca638a6b873c4aaace65b"),
  ("noise 33x17, intra only", noiseClip 33 17 3 7, { keyInterval := 1 },
    "fd5f16b713f56f23e5ac38e2483fa43e77139038c493b36c4440823dff98b27a"),
  ("gradient 50x34, limited range", clip 50 34 4 (gradientFrame 50 34), { range := .limited },
    "83996810960fc7dbe9962a7f0690e0fb45184520837fbde35a2c7338555ca68c")]

/-- The digest checks. -/
def digestChecks (_ : Unit) : Array (String × Bool) :=
  digests.map fun (nm, s, o, want) =>
    let got := match s.toMp4 o with
      | .ok b => Sha256.hex (Sha256.hash b)
      | .error _ => ""
    (s!"mp4: the SHA-256 of {nm} is pinned", got == want)

/-- All checks of this module (the conversion over every eleventh red value; `--h264-checks`
runs it over all colours). -/
def checks (exhaustive : Bool := false) : Array (String × Bool) :=
  colorChecks exhaustive ++ tableChecks () ++ tripChecks () ++ propertyChecks () ++
    compressionChecks () ++ containerChecks () ++ refusalChecks () ++ levelChecks () ++
    readerChecks () ++
    digestChecks ()

/-- Runs the checks and prints the failures; exit status 1 if any fails. -/
def run (exhaustive : Bool) : IO UInt32 := do
  let r := checks exhaustive
  for (name, ok) in r do if !ok then IO.eprintln s!"FAIL {name}"
  IO.println s!"{(r.filter (·.2)).size} of {r.size} hold"
  return if r.all (·.2) then 0 else 1

end PILeanTest.VideoH264
