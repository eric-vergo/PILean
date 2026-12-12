/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILean.Video.H264.Bits
import PILean.Video.H264.Tables
import PILean.Video.H264.Color
import PILean.Png.Tables

/-!
# The H.264 encoder

A lossless H.264 encoder: the High 4:4:4 Predictive profile (`profile_idc` 244), 8 bits,
Y′CbCr 4:4:4 (`chroma_format_idc` 3), `qpprime_y_zero_transform_bypass_flag` 1 and QP 0, so that
the residual of each sample is stored as it is and the decoded picture is the encoded picture.
Entropy coding is CAVLC. Each picture is one slice.

## Main definitions

* `Video.H264.Picture`: the three planes of a picture, padded to whole macroblocks.
* `Video.H264.Picture.ofRgba`: a picture from RGBA samples (`PILean.Video.H264.Color`).
* `Video.H264.Tools`: the macroblock types and prediction modes that the encoder may choose.
* `Video.H264.Encoder`, `Encoder.new`, `Encoder.encode`: the encoder of a sequence of pictures.
* `Video.H264.spsPayload`, `ppsPayload`, `levelFor`: the parameter sets.

## Implementation notes

* Macroblock types: `I_PCM` (the samples as they are), `Intra_16x16` (vertical, horizontal, DC,
  plane), `Intra_4x4` (all nine modes), and in P pictures `P_L0_16x16` with whole-sample motion
  vectors against the picture before, and `P_Skip`. In 4:4:4 the Cb and Cr planes use the
  prediction mode of the luma plane (8.3.4.5) and are coded like it (7.3.5.3).
* Lossless prediction: with the transform bypass, vertical and horizontal intra prediction
  predict each sample from the sample above or to the left of it (8.5.15), not only from the
  samples outside the block; the encoder's residual is that difference.
* Mode choice: for each 4 × 4 block the mode with the least estimated cost; for the
  `Intra_16x16` modes the least estimated cost; motion vectors by a search on the luma plane from
  candidates (zero, the predicted vector, the neighbours' vectors, the vector of the same
  macroblock in the picture before) and a pattern search around the best. Among the best of each
  type, and `I_PCM`, the macroblock takes the type with the fewest bits, counted exactly. A
  macroblock that the skip vector predicts exactly is skipped.
* Reconstruction: lossless, so the reconstructed picture is the input picture and the encoder
  predicts from its input.
* Parameter sets: one of each, sent in the sample description (`avcC`), not in the stream.
  `pic_order_cnt_type` 2 (output order is decoding order), one reference frame, deblocking off
  (`disable_deblocking_filter_idc` 1), the colour description and the range in the VUI.
* All arithmetic is on integers; the output is a function of the input alone.

## References

* ITU-T H.264 (08/2021): 7.3 (syntax), 7.4 (semantics), 8.3 (intra prediction), 8.4.1
  (motion vector prediction), 8.5.15 (intra residual transform-bypass decoding), 9.2 (CAVLC),
  Annex A (profiles and levels), Annex E (VUI).

The encoder is written from the specification.
-/

namespace PILean.Video.H264

/-! ### Pictures -/

/-- A picture: three planes (Y′, Cb, Cr) of `width × height` samples, one after the other.
`width` and `height` are multiples of 16. -/
structure Picture where
  /-- The width in samples, a multiple of 16. -/
  width : Nat
  /-- The height in samples, a multiple of 16. -/
  height : Nat
  /-- The samples: the Y′ plane, then Cb, then Cr, each line by line from the top. -/
  data : ByteArray
deriving Inhabited

/-- The sample of plane `c` at column `x` and row `y`. -/
@[inline] def Picture.at (p : Picture) (c x y : Nat) : Nat :=
  (p.data[c * (p.width * p.height) + y * p.width + x]!).toNat

/-- The sample of plane `c` at `(x, y)` with the coordinates clamped into the picture, as
motion compensation reads a reference picture (8.4.2.2.1). -/
@[inline] def Picture.clamped (p : Picture) (c : Nat) (x y : Int) : Nat :=
  let cx := if x < 0 then 0 else min x.toNat (p.width - 1)
  let cy := if y < 0 then 0 else min y.toNat (p.height - 1)
  p.at c cx cy

/-- The least multiple of 16 that is `n` or more. -/
def roundUp16 (n : Nat) : Nat := (n + 15) / 16 * 16

/-- The picture of RGBA samples of `w × h` pixels (alpha is not read), converted by the forward
matrix `m` (`forwardMatrix`) and padded to whole macroblocks by repeating the last column and the
last row. -/
def Picture.ofRgba (m : Array Int) (d : ByteArray) (w h : Nat) : Picture := Id.run do
  let (pw, ph) := (roundUp16 w, roundUp16 h)
  let mut ys := ByteArray.emptyWithCapacity (pw * ph)
  let mut cbs := ByteArray.emptyWithCapacity (pw * ph)
  let mut crs := ByteArray.emptyWithCapacity (pw * ph)
  for y in [0:ph] do
    let sy := min y (h - 1)
    for x in [0:pw] do
      let i := 4 * (sy * w + min x (w - 1))
      let (a, b, c) := toYcc m d[i]! d[i + 1]! d[i + 2]!
      ys := ys.push a
      cbs := cbs.push b
      crs := crs.push c
  return { width := pw, height := ph, data := (ys ++ cbs) ++ crs }

/-- The samples of a picture inside the top-left `w × h` pixels, plane after plane. -/
def Picture.crop (p : Picture) (w h : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (3 * w * h)
  for c in [0:3] do
    for y in [0:h] do
      let o := c * (p.width * p.height) + y * p.width
      out := out ++ p.data.extract o (o + w)
  return out

/-! ### Settings -/

/-- The macroblock types and prediction modes that the encoder may choose. `I_PCM` is the last
resort: when no other type is allowed at a macroblock, it is `I_PCM`. -/
structure Tools where
  /-- `I_PCM` may be chosen. -/
  pcm : Bool := true
  /-- The `Intra_16x16` modes that may be chosen (0 vertical, 1 horizontal, 2 DC, 3 plane). -/
  intra16 : List Nat := [0, 1, 2, 3]
  /-- The `Intra_4x4` modes that may be chosen (0 to 8). DC (2) is used where no allowed mode
  has its neighbours. The list empty: no `Intra_4x4` macroblock. -/
  intra4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  /-- `P_L0_16x16` may be chosen in P pictures. -/
  inter : Bool := true
  /-- `P_Skip` may be chosen in P pictures. -/
  skip : Bool := true
  /-- The motion search reaches this many samples from each candidate (0: candidates only). -/
  searchRange : Nat := 16
deriving Repr, Inhabited

/-- The encoder's settings. -/
structure EncodeOptions where
  /-- The range of the Y′CbCr samples. -/
  range : Range := .full
  /-- The largest number of pictures from one IDR picture to the next. With 0 or 1, each
  picture is an IDR picture. -/
  keyInterval : Nat := 60
  /-- The types and modes that the encoder may choose. -/
  tools : Tools := {}
deriving Repr, Inhabited

/-! ### Parameter sets -/

/-- The value of `log2_max_frame_num`. -/
def log2MaxFrameNum : Nat := 8

/-- The levels (Table A-1) as `level_idc`, the largest macroblock rate `MaxMBPS`, the largest
frame size `MaxFS` in macroblocks, and the largest bit rate `MaxBR` in 1000 bits a second. -/
def levels : List (Nat × Nat × Nat × Nat) :=
  [(10, 1485, 99, 64), (11, 3000, 396, 192), (12, 6000, 396, 384), (13, 11880, 396, 768),
   (20, 11880, 396, 2000), (21, 19800, 792, 4000), (22, 20250, 1620, 4000),
   (30, 40500, 1620, 10000), (31, 108000, 3600, 14000), (32, 216000, 5120, 20000),
   (40, 245760, 8192, 20000), (41, 245760, 8192, 50000), (42, 522240, 8704, 50000),
   (50, 589824, 22080, 135000), (51, 983040, 36864, 240000), (52, 2073600, 36864, 240000),
   (60, 4177920, 139264, 240000), (61, 8355840, 139264, 480000), (62, 16711680, 139264, 800000)]

/-- True if the limits of level `l` (an entry of `levels`) hold for pictures of `mbw × mbh`
macroblocks at `mbps` macroblocks a second and `bps` bits a second (with the factor 4 of
`cpbBrVclFactor` of the High 4:4:4 Predictive profile, Table A-2): the frame size, each side
(`8 * MaxFS ≥ side²`, A.3.1), the macroblock rate and the bit rate. -/
def levelHolds (l : Nat × Nat × Nat × Nat) (mbw mbh mbps bps : Nat) : Bool :=
  let (_, maxMbps, maxFs, maxBr) := l
  mbw * mbh ≤ maxFs && mbw * mbw ≤ 8 * maxFs && mbh * mbh ≤ 8 * maxFs && mbps ≤ maxMbps &&
    bps ≤ 4 * 1000 * maxBr

/-- True if some level holds (`levelHolds`). -/
def levelFits (mbw mbh mbps bps : Nat) : Bool :=
  levels.any (levelHolds · mbw mbh mbps bps)

/-- The least level that holds (`levelHolds`); 62 when none does (`levelFits` is false). -/
def levelFor (mbw mbh mbps bps : Nat) : Nat :=
  match levels.find? (levelHolds · mbw mbh mbps bps) with
  | some (l, _, _, _) => l
  | none => 62

/-- The largest picture, in macroblocks, of any level. -/
def maxFrameMbs : Nat := 139264

/-- The payload of the sequence parameter set (7.3.2.1.1) for pictures of `w × h` samples at
`level`: High 4:4:4 Predictive, 4:4:4, 8 bits, lossless, cropping to `w × h`, and a VUI with
square pixels, the colour description (primaries 1, transfer 13, matrix 1), the range, and the
bitstream restriction (no reordering, one frame buffered). -/
def spsPayload (w h level : Nat) (range : Range) : ByteArray :=
  let (mbw, mbh) := (roundUp16 w / 16, roundUp16 h / 16)
  let crop := roundUp16 w != w || roundUp16 h != h
  let b : BitWriter := {}
  let b := ((b.bits 244 8).bits 0 8).bits level 8
  let b := b.ue 0 |>.ue 3 |>.flag false |>.ue 0 |>.ue 0 |>.flag true |>.flag false
  let b := b.ue (log2MaxFrameNum - 4) |>.ue 2 |>.ue 1 |>.flag false
  let b := b.ue (mbw - 1) |>.ue (mbh - 1) |>.flag true |>.flag true
  let b := if crop then
      b.flag true |>.ue 0 |>.ue (roundUp16 w - w) |>.ue 0 |>.ue (roundUp16 h - h)
    else b.flag false
  -- VUI (E.1.1).
  let b := b.flag true
  let b := b.flag true |>.bits 1 8 |>.flag false
  let b := b.flag true |>.bits 5 3 |>.flag (range == .full) |>.flag true
  let b := b.bits 1 8 |>.bits 13 8 |>.bits 1 8
  let b := b.flag false |>.flag false |>.flag false |>.flag false |>.flag false
  let b := b.flag true |>.flag true |>.ue 0 |>.ue 0 |>.ue 15 |>.ue 15 |>.ue 0 |>.ue 1
  b.trailing

/-- The payload of the picture parameter set (7.3.2.2): CAVLC, one slice group, one reference
index, QP 0 (`pic_init_qp_minus26` −26), the deblocking control in the slice header. -/
def ppsPayload : ByteArray :=
  let b : BitWriter := {}
  let b := b.ue 0 |>.ue 0 |>.flag false |>.flag false |>.ue 0 |>.ue 0 |>.ue 0
  let b := b.flag false |>.bits 0 2 |>.se (-26) |>.se 0 |>.se 0
  let b := b.flag true |>.flag false |>.flag false
  b.trailing

/-! ### Intra prediction -/

/-- The DC value of `n` neighbours on each side (`n` is 4 or 16): the mean of the available ones,
or 128. -/
def dcOf (top left : Option Nat) (n : Nat) : Int :=
  let sh := Nat.log2 n
  match top, left with
  | some t, some l => ((t + l + n) >>> (sh + 1) : Nat)
  | some t, none => ((t + n / 2) >>> sh : Nat)
  | none, some l => ((l + n / 2) >>> sh : Nat)
  | none, none => 128

/-- `v` clamped to 0..255. -/
@[inline] def clip1 (v : Int) : Int := if v < 0 then 0 else if v > 255 then 255 else v

/-- True if `Intra_16x16` mode `mode` has its neighbours, at a macroblock with the left and the
top neighbours `left` and `top`. -/
def i16Available (mode : Nat) (left top : Bool) : Bool :=
  match mode with
  | 0 => top
  | 1 => left
  | 2 => true
  | _ => left && top

/-- The residual of plane `c` of the macroblock at `(x0, y0)` under `Intra_16x16` mode `mode`,
line by line (256 values). Vertical and horizontal prediction predict each sample from the
sample above it or to its left (8.5.15); the mode must have its neighbours. -/
def i16Residual (p : Picture) (c x0 y0 mode : Nat) : Array Int := Id.run do
  let s := fun (x y : Nat) => (p.at c x y : Int)
  let mut r : Array Int := Array.emptyWithCapacity 256
  match mode with
  | 0 =>
    for y in [0:16] do
      for x in [0:16] do r := r.push (s (x0 + x) (y0 + y) - s (x0 + x) (y0 + y - 1))
  | 1 =>
    for y in [0:16] do
      for x in [0:16] do r := r.push (s (x0 + x) (y0 + y) - s (x0 + x - 1) (y0 + y))
  | 2 =>
    let top := if y0 > 0 then some ((List.range 16).foldl (fun a x => a + p.at c (x0 + x) (y0 - 1)) 0)
      else none
    let left := if x0 > 0 then
        some ((List.range 16).foldl (fun a y => a + p.at c (x0 - 1) (y0 + y)) 0)
      else none
    let dc := dcOf top left 16
    for y in [0:16] do
      for x in [0:16] do r := r.push (s (x0 + x) (y0 + y) - dc)
  | _ =>
    -- p[i, -1] is the line above, p[-1, i] the column to the left; index -1 is the corner.
    let top := fun (i : Int) => (p.at c ((x0 : Int) + i).toNat (y0 - 1) : Int)
    let left := fun (i : Int) => (p.at c (x0 - 1) ((y0 : Int) + i).toNat : Int)
    let hh := (List.range 8).foldl (fun (a : Int) (i : Nat) =>
      a + ((i : Int) + 1) * (top (8 + (i : Int)) - top (6 - (i : Int)))) 0
    let vv := (List.range 8).foldl (fun (a : Int) (i : Nat) =>
      a + ((i : Int) + 1) * (left (8 + (i : Int)) - left (6 - (i : Int)))) 0
    let a := 16 * (left 15 + top 15)
    let b := (5 * hh + 32) / 64
    let cc := (5 * vv + 32) / 64
    for y in [0:16] do
      for x in [0:16] do
        let pr := clip1 ((a + b * ((x : Int) - 7) + cc * ((y : Int) - 7) + 16) / 32)
        r := r.push (s (x0 + x) (y0 + y) - pr)
  return r

/-- Which neighbours of a 4 × 4 block are available: to the left, above, above to the right
(columns 4 to 7 of the line above), and the corner above to the left. -/
structure Avail4 where
  /-- The column to the left. -/
  left : Bool
  /-- The line above, columns 0 to 3. -/
  top : Bool
  /-- The line above, columns 4 to 7. -/
  topRight : Bool
  /-- The sample above to the left. -/
  corner : Bool

/-- True if `Intra_4x4` mode `mode` has its neighbours (8.3.1.2): vertical, diagonal down left
and vertical left need the line above; horizontal and horizontal up the column to the left;
diagonal down right, vertical right and horizontal down all three. -/
def i4Available (mode : Nat) (a : Avail4) : Bool :=
  match mode with
  | 0 | 3 | 7 => a.top
  | 1 | 8 => a.left
  | 2 => true
  | _ => a.top && a.left && a.corner

/-- The availability of the neighbours of 4 × 4 block `blk` of the macroblock at `(mbx, mby)`
in a picture of `mbw` macroblocks a line (6.4.11.4 with one slice): the right half of the line
above is missing for blocks 3, 7, 11, 13 and 15, whose samples there come later or are in the
macroblock to the right, and for block 5 when there is no macroblock above to the right. -/
def avail4 (mbw mbx mby blk : Nat) : Avail4 :=
  let x0 := 16 * mbx + blockX[blk]!
  let y0 := 16 * mby + blockY[blk]!
  let topRight :=
    if blk == 3 || blk == 7 || blk == 11 || blk == 13 || blk == 15 then false
    else if blk == 5 then mby > 0 && mbx + 1 < mbw
    else y0 > 0
  { left := x0 > 0, top := y0 > 0, topRight, corner := x0 > 0 && y0 > 0 }

/-- The neighbours of the 4 × 4 block of plane `c` at `(x0, y0)` (8.3.1.2): index 0 is the
corner above to the left, 1 to 8 the line above (columns 4 to 7 repeat column 3 when they are
missing), 9 to 12 the column to the left; 0 where missing. -/
def i4Neighbours (p : Picture) (c x0 y0 : Nat) (a : Avail4) : Array Int := Id.run do
  let mut nb : Array Int := Array.replicate 13 0
  if a.corner then nb := nb.set! 0 (p.at c (x0 - 1) (y0 - 1))
  if a.top then
    for i in [0:8] do
      nb := nb.set! (1 + i) (p.at c (x0 + (if i < 4 || a.topRight then i else 3)) (y0 - 1))
  if a.left then
    for j in [0:4] do nb := nb.set! (9 + j) (p.at c (x0 - 1) (y0 + j))
  return nb

/-- The 16 samples of the 4 × 4 block of plane `c` at `(x0, y0)`, line by line. -/
def i4Source (p : Picture) (c x0 y0 : Nat) : Array Int := Id.run do
  let mut r : Array Int := Array.emptyWithCapacity 16
  for y in [0:4] do
    for x in [0:4] do r := r.push (p.at c (x0 + x) (y0 + y))
  return r

/-- The residual of a 4 × 4 block with the samples `src` and the neighbours `nb`
(`i4Neighbours`) under `Intra_4x4` mode `mode` (8.3.1.2), line by line (16 values). Vertical
and horizontal prediction predict each sample from the sample above it or to its left (8.5.15).
The mode must have its neighbours. -/
def i4ResidualOf (src nb : Array Int) (mode : Nat) (a : Avail4) : Array Int := Id.run do
  let t := fun (i : Int) => nb[(i + 1).toNat]!
  let l := fun (j : Int) => if j < 0 then nb[0]! else nb[9 + j.toNat]!
  let dc : Int :=
    if mode == 2 then
      dcOf (if a.top then some (nb[1]! + nb[2]! + nb[3]! + nb[4]!).toNat else none)
        (if a.left then some (nb[9]! + nb[10]! + nb[11]! + nb[12]!).toNat else none) 4
    else 0
  let mut r : Array Int := Array.emptyWithCapacity 16
  for y in [0:4] do
    for x in [0:4] do
      let (xi, yi) : Int × Int := (x, y)
      let pr : Int := match mode with
        | 0 => if y == 0 then t xi else src[4 * (y - 1) + x]!
        | 1 => if x == 0 then l yi else src[4 * y + x - 1]!
        | 2 => dc
        | 3 =>
          if x == 3 && y == 3 then (t 6 + 3 * t 7 + 2) / 4
          else (t (xi + yi) + 2 * t (xi + yi + 1) + t (xi + yi + 2) + 2) / 4
        | 4 =>
          if x > y then (t (xi - yi - 2) + 2 * t (xi - yi - 1) + t (xi - yi) + 2) / 4
          else if x < y then (l (yi - xi - 2) + 2 * l (yi - xi - 1) + l (yi - xi) + 2) / 4
          else (t 0 + 2 * t (-1) + l 0 + 2) / 4
        | 5 =>
          let z := 2 * xi - yi
          let xs := xi - yi / 2
          if z ≥ 0 && z % 2 == 0 then (t (xs - 1) + t xs + 1) / 2
          else if z ≥ 0 then (t (xs - 2) + 2 * t (xs - 1) + t xs + 2) / 4
          else if z == -1 then (l 0 + 2 * t (-1) + t 0 + 2) / 4
          else (l (yi - 1) + 2 * l (yi - 2) + l (yi - 3) + 2) / 4
        | 6 =>
          let z := 2 * yi - xi
          let ys := yi - xi / 2
          if z ≥ 0 && z % 2 == 0 then (l (ys - 1) + l ys + 1) / 2
          else if z ≥ 0 then (l (ys - 2) + 2 * l (ys - 1) + l ys + 2) / 4
          else if z == -1 then (l 0 + 2 * t (-1) + t 0 + 2) / 4
          else (t (xi - 1) + 2 * t (xi - 2) + t (xi - 3) + 2) / 4
        | 7 =>
          let xs := xi + yi / 2
          if y % 2 == 0 then (t xs + t (xs + 1) + 1) / 2
          else (t xs + 2 * t (xs + 1) + t (xs + 2) + 2) / 4
        | _ =>
          let z := xi + 2 * yi
          let ys := yi + xi / 2
          if z > 5 then l 3
          else if z == 5 then (l 2 + 3 * l 3 + 2) / 4
          else if z % 2 == 0 then (l ys + l (ys + 1) + 1) / 2
          else (l ys + 2 * l (ys + 1) + l (ys + 2) + 2) / 4
      r := r.push (src[4 * y + x]! - pr)
  return r

/-- The residual of plane `c` of the 4 × 4 block at `(x0, y0)` under `Intra_4x4` mode `mode`,
line by line (16 values): `i4ResidualOf` of its samples and neighbours. -/
def i4Residual (p : Picture) (c x0 y0 mode : Nat) (a : Avail4) : Array Int :=
  i4ResidualOf (i4Source p c x0 y0) (i4Neighbours p c x0 y0 a) mode a

/-! ### CAVLC -/

/-- An estimate of the bits of one residual value, for the choice of modes. -/
@[inline] def costOf (v : Int) : Nat :=
  let a := v.natAbs
  if a == 0 then 1 else 2 * Nat.log2 a + 3

/-- The estimated bits of residual values. -/
def costOfAll (r : Array Int) : Nat := r.foldl (fun s v => s + costOf v) 0

/-- The writer with `level_prefix` and `level_suffix` (9.2.2.1) of one level, given as
`levelCode`, under `suffixLength`. -/
def writeLevel (w : BitWriter) (levelCode sl : Nat) : BitWriter := Id.run do
  if sl == 0 && levelCode < 14 then return w.bits 1 (levelCode + 1)
  if sl == 0 && levelCode < 30 then return (w.bits 1 15).bits (levelCode - 14) 4
  if sl > 0 && levelCode < (15 <<< sl) then
    return (w.bits 1 ((levelCode >>> sl) + 1)).bits levelCode sl
  -- level_prefix 15 and more: levelCode = (15 << sl) + (15 if sl = 0) + suffix for prefix 15,
  -- and + (1 << (prefix − 3)) − 4096 for a prefix of 16 or more.
  let base := (15 <<< sl) + (if sl == 0 then 15 else 0)
  let rest := levelCode - base
  if rest < 4096 then return (w.bits 1 16).bits rest 12
  let mut pre := 16
  for _ in [0:16] do
    if rest - ((1 <<< (pre - 3)) - 4096) < (1 <<< (pre - 3)) then break
    pre := pre + 1
  return (w.bits 1 (pre + 1)).bits (rest - ((1 <<< (pre - 3)) - 4096)) (pre - 3)

/-- The writer with the CAVLC code of one block (7.3.5.3.2, 9.2) of `coef.size` (15 or 16)
coefficients in scan order, under the context `nC`, and the number of nonzero coefficients
(`TotalCoeff`). -/
def writeBlock (w : BitWriter) (nC : Nat) (coef : Array Int) : BitWriter × Nat := Id.run do
  -- The nonzero coefficients from the last to the first, and their positions.
  let mut levels : Array Int := #[]
  let mut pos : Array Nat := #[]
  for k in [0:coef.size] do
    let i := coef.size - 1 - k
    let v := coef[i]!
    if v != 0 then
      levels := levels.push v
      pos := pos.push i
  let total := levels.size
  let mut t1 := 0
  for v in levels do
    if t1 < 3 && v.natAbs == 1 then t1 := t1 + 1 else break
  let tab := tokenTable nC
  let mut w := w.bits (coeffTokenCode[tab]!)[4 * total + t1]! (coeffTokenLen[tab]!)[4 * total + t1]!
  if total == 0 then return (w, 0)
  for i in [0:t1] do
    w := w.flag (levels[i]! < 0)
  let mut sl := if total > 10 && t1 < 3 then 1 else 0
  for i in [t1:total] do
    let v := levels[i]!
    let code0 := if v > 0 then 2 * v.toNat - 2 else 2 * v.natAbs - 1
    let code := if i == t1 && t1 < 3 then code0 - 2 else code0
    w := writeLevel w code sl
    if sl == 0 then sl := 1
    if v.natAbs > (3 <<< (sl - 1)) && sl < 6 then sl := sl + 1
  if total < coef.size then
    let tz := pos[0]! + 1 - total
    w := w.bits (totalZerosCode[total - 1]!)[tz]! (totalZerosLen[total - 1]!)[tz]!
    let mut left := tz
    for i in [0:total - 1] do
      if left > 0 then
        let run := pos[i]! - pos[i + 1]! - 1
        let row := min left 7 - 1
        w := w.bits (runBeforeCode[row]!)[run]! (runBeforeLen[row]!)[run]!
        left := left - run
  return (w, total)

/-! ### Macroblocks -/

/-- The choice for one macroblock. Motion vectors are in quarter samples. -/
inductive MbChoice where
  /-- `I_PCM`. -/
  | pcm
  /-- `Intra_16x16` with its mode. -/
  | intra16 (mode : Nat)
  /-- `Intra_4x4` with the mode of each block, by `luma4x4BlkIdx`. -/
  | intra4 (modes : Array Nat)
  /-- `P_L0_16x16` with its motion vector. -/
  | inter (mvx mvy : Int)
deriving Inhabited

/-- The state of the picture that the coding of a macroblock reads: for each 4 × 4 block of
each plane its `TotalCoeff` (16 for `I_PCM`), for each 4 × 4 block its `Intra_4x4` mode (2 for
any other macroblock type), and for each macroblock whether it is predicted from the reference
picture and its motion vector. -/
structure Grids where
  /-- The width in 4 × 4 blocks. -/
  gw : Nat
  /-- The height in 4 × 4 blocks. -/
  gh : Nat
  /-- `TotalCoeff` of each 4 × 4 block, plane after plane. -/
  tc : ByteArray
  /-- The `Intra_4x4` mode of each 4 × 4 block. -/
  modes : ByteArray
  /-- 1 for each macroblock predicted from reference index 0. -/
  inter : ByteArray
  /-- The horizontal motion vector of each macroblock. -/
  mvx : Array Int
  /-- The vertical motion vector of each macroblock. -/
  mvy : Array Int

/-- The empty grids for `mbw × mbh` macroblocks. -/
def Grids.new (mbw mbh : Nat) : Grids :=
  { gw := 4 * mbw, gh := 4 * mbh, tc := Png.filledBytes (48 * mbw * mbh)
    modes := Png.filledBytes (16 * mbw * mbh) 2
    inter := Png.filledBytes (mbw * mbh)
    mvx := Array.replicate (mbw * mbh) 0, mvy := Array.replicate (mbw * mbh) 0 }

/-- `luma4x4BlkIdx` of the block at column `bx` and row `by` (0 to 3) of a macroblock. -/
def blockAt : Array Nat := #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15]

/-- `nC` of block `blk` of plane `c` (9.2.1): the rounded mean of `TotalCoeff` of the blocks to
the left and above, those of the macroblock being coded from `loc` (`16 * c + blkIdx`). -/
def contextNC (g : Grids) (loc : Array Nat) (c mbx mby blk : Nat) : Nat :=
  let bx := blockX[blk]! / 4
  let by_ := blockY[blk]! / 4
  let gx := 4 * mbx + bx
  let gy := 4 * mby + by_
  let base := c * g.gw * g.gh
  let a : Option Nat := if bx > 0 then some loc[16 * c + blockAt[4 * by_ + bx - 1]!]!
    else if gx > 0 then some (g.tc[base + gy * g.gw + gx - 1]!).toNat else none
  let b : Option Nat := if by_ > 0 then some loc[16 * c + blockAt[4 * (by_ - 1) + bx]!]!
    else if gy > 0 then some (g.tc[base + (gy - 1) * g.gw + gx]!).toNat else none
  match a, b with
  | some a, some b => (a + b + 1) / 2
  | some a, none => a
  | none, some b => b
  | none, none => 0

/-- The predicted `Intra_4x4` mode of block `blk` (8.3.1.1): the lesser mode of the blocks to the
left and above, 2 when one of them is outside the picture; `loc` holds the modes of the
macroblock being coded. -/
def predMode (g : Grids) (loc : Array Nat) (mbx mby blk : Nat) : Nat :=
  let bx := blockX[blk]! / 4
  let by_ := blockY[blk]! / 4
  let gx := 4 * mbx + bx
  let gy := 4 * mby + by_
  let a : Option Nat := if bx > 0 then some loc[blockAt[4 * by_ + bx - 1]!]!
    else if gx > 0 then some (g.modes[gy * g.gw + gx - 1]!).toNat else none
  let b : Option Nat := if by_ > 0 then some loc[blockAt[4 * (by_ - 1) + bx]!]!
    else if gy > 0 then some (g.modes[(gy - 1) * g.gw + gx]!).toNat else none
  match a, b with
  | some a, some b => min a b
  | _, _ => 2

/-- The coefficients of block `blk` of plane `c` in zig-zag order, from the residual of a
macroblock (768 values: three planes of 16 lines of 16), from index `first` of the scan. -/
def blockCoefs (res : Array Int) (c blk first : Nat) : Array Int := Id.run do
  let mut out : Array Int := Array.emptyWithCapacity 16
  for k in [first:16] do
    let z := zigzag[k]!
    out := out.push res[256 * c + (blockY[blk]! + z / 4) * 16 + blockX[blk]! + z % 4]!
  return out

/-- The DC coefficients of an `Intra_16x16` macroblock's plane `c` in zig-zag order: the first
sample of each 4 × 4 block, the blocks taken as a 4 × 4 array (8.5.10). -/
def dcCoefs (res : Array Int) (c : Nat) : Array Int := Id.run do
  let mut out : Array Int := Array.emptyWithCapacity 16
  for k in [0:16] do
    let z := zigzag[k]!
    out := out.push res[256 * c + (4 * (z / 4)) * 16 + 4 * (z % 4)]!
  return out

/-- The residual of the macroblock at `(x0, y0)` predicted from `ref` with a motion vector of
`(dx, dy)` whole samples: three planes of 16 lines of 16. -/
def interResidual (p ref : Picture) (x0 y0 : Nat) (dx dy : Int) : Array Int := Id.run do
  let mut r : Array Int := Array.emptyWithCapacity 768
  for c in [0:3] do
    for y in [0:16] do
      for x in [0:16] do
        r := r.push ((p.at c (x0 + x) (y0 + y) : Int) -
          ref.clamped c ((x0 + x : Nat) + dx) ((y0 + y : Nat) + dy))
  return r

/-- The motion vector predictor of a 16 × 16 partition (8.4.1.3) at `(mbx, mby)` and the vector
of `P_Skip` (8.4.1.1), in quarter samples. -/
def mvPredictors (g : Grids) (mbw mbx mby : Nat) : (Int × Int) × (Int × Int) :=
  let at_ := fun (ok : Bool) (x y : Nat) =>
    if ok then
      let i := y * mbw + x
      if g.inter[i]! == 1 then (0, g.mvx[i]!, g.mvy[i]!) else (-1, 0, 0)
    else ((-1 : Int), (0 : Int), (0 : Int))
  let availA := mbx > 0
  let availB := mby > 0
  let availC := mby > 0 && mbx + 1 < mbw
  let availD := mby > 0 && mbx > 0
  let a := at_ availA (mbx - 1) mby
  let b := at_ availB mbx (mby - 1)
  let c := if availC then at_ true (mbx + 1) (mby - 1) else at_ availD (mbx - 1) (mby - 1)
  let (b, c) := if !availB && !(availC || availD) && availA then (a, a) else (b, c)
  let hits := [a, b, c].filter (·.1 == 0)
  let med := fun (u v w : Int) => max (min u v) (min (max u v) w)
  let mvp : Int × Int :=
    if hits.length == 1 then (hits[0]!.2.1, hits[0]!.2.2)
    else (med a.2.1 b.2.1 c.2.1, med a.2.2 b.2.2 c.2.2)
  let skip : Int × Int :=
    if !availA || !availB then (0, 0)
    else if a.1 == 0 && a.2.1 == 0 && a.2.2 == 0 then (0, 0)
    else if b.1 == 0 && b.2.1 == 0 && b.2.2 == 0 then (0, 0)
    else mvp
  (mvp, skip)

/-- The residual of a macroblock for a choice (three planes of 16 lines of 16), or no values
for `I_PCM`. -/
def residualOf (p ref : Picture) (mbw mbx mby : Nat) : MbChoice → Array Int
  | .pcm => #[]
  | .intra16 mode =>
    (i16Residual p 0 (16 * mbx) (16 * mby) mode ++ i16Residual p 1 (16 * mbx) (16 * mby) mode) ++
      i16Residual p 2 (16 * mbx) (16 * mby) mode
  | .intra4 modes => Id.run do
    let mut r : Array Int := Array.replicate 768 0
    for blk in [0:16] do
      let x0 := 16 * mbx + blockX[blk]!
      let y0 := 16 * mby + blockY[blk]!
      let av := avail4 mbw mbx mby blk
      for c in [0:3] do
        let b := i4Residual p c x0 y0 modes[blk]! av
        for k in [0:16] do
          r := r.set! (256 * c + (blockY[blk]! + k / 4) * 16 + blockX[blk]! + k % 4) b[k]!
    return r
  | .inter mvx mvy => interResidual p ref (16 * mbx) (16 * mby) (mvx / 4) (mvy / 4)

/-- The writer with one macroblock (7.3.5) after `mb_type`'s offset `typeBase` (0 in I slices, 5
in P slices for intra types), and the `TotalCoeff` of its 48 blocks (`16 * plane + blkIdx`).
`res` is `residualOf` the choice; `mvp` is the motion vector predictor. -/
def writeMb (w : BitWriter) (g : Grids) (p : Picture) (mbx mby typeBase : Nat) (ch : MbChoice)
    (res : Array Int) (mvp : Int × Int) : BitWriter × Array Nat := Id.run do
  let mut w := w
  let mut loc : Array Nat := Array.replicate 48 0
  match ch with
  | .pcm =>
    w := (w.ue (typeBase + 25)).align
    for c in [0:3] do
      for y in [0:16] do
        for x in [0:16] do
          w := w.bits (p.at c (16 * mbx + x) (16 * mby + y)) 8
    return (w, Array.replicate 48 16)
  | .intra16 mode =>
    let anyAc := (List.range 3).any fun c => (List.range 16).any fun blk =>
      (blockCoefs res c blk 1).any (· != 0)
    w := w.ue (typeBase + 1 + mode + (if anyAc then 12 else 0))
    w := w.se 0
    for c in [0:3] do
      w := (writeBlock w (contextNC g loc c mbx mby 0) (dcCoefs res c)).1
      if anyAc then
        for blk in [0:16] do
          let (w', n) := writeBlock w (contextNC g loc c mbx mby blk) (blockCoefs res c blk 1)
          w := w'
          loc := loc.set! (16 * c + blk) n
    return (w, loc)
  | .intra4 modes =>
    w := w.ue typeBase
    let mut chosen : Array Nat := Array.replicate 16 2
    for blk in [0:16] do
      let pm := predMode g chosen mbx mby blk
      let m := modes[blk]!
      if m == pm then w := w.flag true
      else w := (w.flag false).bits (if m < pm then m else m - 1) 3
      chosen := chosen.set! blk m
    let cbp := cbpOf res
    w := w.ue ((cbpIntra.findIdx? (· == cbp)).getD 0)
    if cbp > 0 then
      let (w', l') := writeBlocks (w.se 0) g loc res cbp mbx mby
      w := w'
      loc := l'
    return (w, loc)
  | .inter mvx mvy =>
    w := (w.ue 0).se (mvx - mvp.1) |>.se (mvy - mvp.2)
    let cbp := cbpOf res
    w := w.ue ((cbpInter.findIdx? (· == cbp)).getD 0)
    if cbp > 0 then
      let (w', l') := writeBlocks (w.se 0) g loc res cbp mbx mby
      w := w'
      loc := l'
    return (w, loc)
where
  /-- `CodedBlockPatternLuma`: bit `b8` set when a block of 8 × 8 block `b8` of any plane has a
  nonzero coefficient. -/
  cbpOf (res : Array Int) : Nat := Id.run do
    let mut cbp := 0
    for b8 in [0:4] do
      let nz := (List.range 3).any fun c => (List.range 4).any fun k =>
        (blockCoefs res c (4 * b8 + k) 0).any (· != 0)
      if nz then cbp := cbp + (1 <<< b8)
    return cbp
  /-- The 4 × 4 blocks of the three planes whose 8 × 8 block has its bit in `cbp`. -/
  writeBlocks (w : BitWriter) (g : Grids) (loc : Array Nat) (res : Array Int)
      (cbp mbx mby : Nat) : BitWriter × Array Nat := Id.run do
    let mut w := w
    let mut loc := loc
    for c in [0:3] do
      for blk in [0:16] do
        if (cbp >>> (blk / 4)) % 2 == 1 then
          let (w', n) := writeBlock w (contextNC g loc c mbx mby blk) (blockCoefs res c blk 0)
          w := w'
          loc := loc.set! (16 * c + blk) n
    return (w, loc)

/-! ### Mode decision -/

/-- The `Intra_4x4` modes of a macroblock, each block's mode the allowed mode with the least
estimated cost (residual and the bits of the mode); DC where no allowed mode has its
neighbours. -/
def chooseIntra4 (g : Grids) (p : Picture) (mbw mbx mby : Nat) (allowed : List Nat) :
    Array Nat := Id.run do
  let mut chosen : Array Nat := Array.replicate 16 2
  for blk in [0:16] do
    let x0 := 16 * mbx + blockX[blk]!
    let y0 := 16 * mby + blockY[blk]!
    let av := avail4 mbw mbx mby blk
    let pm := predMode g chosen mbx mby blk
    let srcs := (List.range 3).map fun c => (i4Source p c x0 y0, i4Neighbours p c x0 y0 av)
    let mut best := 2
    let mut bestCost := 0
    let mut first := true
    for m in allowed do
      if i4Available m av then
        let cost := srcs.foldl (fun s (src, nb) => s + costOfAll (i4ResidualOf src nb m av))
          (if m == pm then 1 else 4)
        if first || cost < bestCost then
          best := m
          bestCost := cost
          first := false
    chosen := chosen.set! blk best
  return chosen

/-- The `Intra_16x16` mode with the least estimated cost among the allowed modes that have their
neighbours, or none. -/
def chooseIntra16 (p : Picture) (mbx mby : Nat) (allowed : List Nat) : Option Nat := Id.run do
  let mut best : Option (Nat × Nat) := none
  for m in allowed do
    if i16Available m (mbx > 0) (mby > 0) then
      let cost := (List.range 3).foldl (fun s c =>
        s + costOfAll (i16Residual p c (16 * mbx) (16 * mby) m)) 0
      match best with
      | some (_, bc) => if cost < bc then best := some (m, cost)
      | none => best := some (m, cost)
  return best.map (·.1)

/-- The sum of absolute differences of the luma plane of the macroblock at `(x0, y0)` and the
reference at a displacement of `(dx, dy)` whole samples, stopping once it passes `limit`. -/
def sad (p ref : Picture) (x0 y0 : Nat) (dx dy : Int) (limit : Nat) : Nat := Id.run do
  let mut s := 0
  for y in [0:16] do
    for x in [0:16] do
      let a := p.at 0 (x0 + x) (y0 + y)
      let b := ref.clamped 0 ((x0 + x : Nat) + dx) ((y0 + y : Nat) + dy)
      s := s + (if a ≥ b then a - b else b - a)
    if s > limit then return s
  return s

/-- True if the macroblock at `(x0, y0)` equals, in all three planes, the reference at a
displacement of `(dx, dy)` whole samples. -/
def sameAs (p ref : Picture) (x0 y0 : Nat) (dx dy : Int) : Bool := Id.run do
  for c in [0:3] do
    for y in [0:16] do
      for x in [0:16] do
        if p.at c (x0 + x) (y0 + y) != ref.clamped c ((x0 + x : Nat) + dx) ((y0 + y : Nat) + dy)
        then return false
  return true

/-- The motion vector, in whole samples, with the least cost (the sum of absolute differences of
the luma plane and the bits of the vector's difference to `mvp`), from the candidates and a
pattern search around the best of them with steps from `range` down to 1. Vectors stay within
`range` samples of the best candidate and within the ranges that every level permits (Table A-1:
horizontal −2048 to 2047.75 samples, vertical −64 to 63.75 at level 1), so the vectors of skipped
macroblocks, medians of these, do too. -/
def searchMv (p ref : Picture) (x0 y0 : Nat) (mvp : Int × Int) (cands : List (Int × Int))
    (range : Nat) : Int × Int := Id.run do
  let cost := fun (v : Int × Int) (limit : Nat) =>
    sad p ref x0 y0 v.1 v.2 limit + 2 * (seBits (4 * v.1 - mvp.1) + seBits (4 * v.2 - mvp.2))
  let ok := fun (v : Int × Int) => -2048 ≤ v.1 && v.1 ≤ 2047 && -64 ≤ v.2 && v.2 ≤ 63
  let mut best : Int × Int := (0, 0)
  let mut bestCost := cost (0, 0) (1 <<< 40)
  for v in cands do
    if ok v then
      let c := cost v bestCost
      if c < bestCost then
        best := v
        bestCost := c
  let mut step := 1
  for _ in [0:12] do
    if 2 * step ≤ range then step := 2 * step
  let start := best
  for _ in [0:13] do
    if step == 0 then break
    let mut moved := true
    for _ in [0:8] do
      if !moved then break
      moved := false
      let center := best
      for (ax, ay) in [((1 : Int), (0 : Int)), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1),
          (-1, 1), (-1, -1)] do
        let v := (center.1 + ax * step, center.2 + ay * step)
        if ok v && (v.1 - start.1).natAbs ≤ range && (v.2 - start.2).natAbs ≤ range then
          let c := cost v bestCost
          if c < bestCost then
            best := v
            bestCost := c
            moved := true
    step := step / 2
  return best

/-! ### The encoder -/

/-- An encoder of a sequence of pictures of one size. -/
structure Encoder where
  /-- The width of the pictures in samples (before padding). -/
  width : Nat
  /-- The height of the pictures in samples (before padding). -/
  height : Nat
  /-- The settings. -/
  opts : EncodeOptions
  /-- The picture before (the reference picture), none before the first. -/
  ref : Option Picture := none
  /-- The motion vectors of the picture before, in quarter samples, for each macroblock. -/
  lastMv : Array (Int × Int) := #[]
  /-- `frame_num` of the picture before. -/
  frameNum : Nat := 0
  /-- The number of IDR pictures so far. -/
  idrCount : Nat := 0
  /-- The number of pictures after the last IDR picture. -/
  sinceKey : Nat := 0

/-- The width in macroblocks. -/
def Encoder.mbw (e : Encoder) : Nat := roundUp16 e.width / 16

/-- The height in macroblocks. -/
def Encoder.mbh (e : Encoder) : Nat := roundUp16 e.height / 16

/-- The slice header (7.3.3) of a picture: one slice from macroblock 0, type I (7) or P (5),
`frame_num`, `idr_pic_id` for an IDR picture, the reference marking, QP 0, deblocking off. -/
def sliceHeader (w : BitWriter) (idr pslice : Bool) (frameNum idrId : Nat) : BitWriter :=
  let w := w.ue 0 |>.ue (if pslice then 5 else 7) |>.ue 0 |>.bits frameNum log2MaxFrameNum
  let w := if idr then w.ue idrId else w
  let w := if pslice then w.flag false |>.flag false else w
  let w := if idr then w.flag false |>.flag false else w.flag false
  w.se 0 |>.ue 1

/-- One coded picture: its NAL unit (without a length), whether it is an IDR picture, and the
encoder for the next picture. `p` must have the encoder's size padded to whole macroblocks. -/
def Encoder.encode (e : Encoder) (p : Picture) : ByteArray × Bool × Encoder := Id.run do
  let (mbw, mbh) := (e.mbw, e.mbh)
  let key := e.ref.isNone || e.sinceKey + 1 ≥ e.opts.keyInterval
  let ref := e.ref.getD p
  let pslice := !key
  let frameNum := if key then 0 else (e.frameNum + 1) % (1 <<< log2MaxFrameNum)
  let tools := e.opts.tools
  let typeBase := if pslice then 5 else 0
  let mut w : BitWriter := sliceHeader {} key pslice frameNum (e.idrCount % 65536)
  let g0 := Grids.new mbw mbh
  let mut tc := g0.tc
  let mut modes := g0.modes
  let mut inter := g0.inter
  let mut mvx := g0.mvx
  let mut mvy := g0.mvy
  let mut skipRun := 0
  for mby in [0:mbh] do
    for mbx in [0:mbw] do
      let g : Grids := { gw := 4 * mbw, gh := 4 * mbh, tc, modes, inter, mvx, mvy }
      let i := mby * mbw + mbx
      let (x0, y0) := (16 * mbx, 16 * mby)
      let (mvp, skipMv) := if pslice then mvPredictors g mbw mbx mby else ((0, 0), (0, 0))
      if pslice && tools.skip && sameAs p ref x0 y0 (skipMv.1 / 4) (skipMv.2 / 4) then
        skipRun := skipRun + 1
        inter := inter.set! i 1
        mvx := mvx.set! i skipMv.1
        mvy := mvy.set! i skipMv.2
        continue
      -- The candidates, each with its residual.
      let mut cands : Array (MbChoice × Array Int) := #[]
      if let some m := chooseIntra16 p mbx mby tools.intra16 then
        let ch := MbChoice.intra16 m
        cands := cands.push (ch, residualOf p ref mbw mbx mby ch)
      if !tools.intra4.isEmpty then
        let ch := MbChoice.intra4 (chooseIntra4 g p mbw mbx mby tools.intra4)
        cands := cands.push (ch, residualOf p ref mbw mbx mby ch)
      if pslice && tools.inter then
        let last := e.lastMv.getD i (0, 0)
        let quarter := fun (v : Int × Int) => (v.1 / 4, v.2 / 4)
        let near := ((if mbx > 0 then [i - 1] else []) ++ (if mby > 0 then [i - mbw] else []) ++
          (if mby > 0 && mbx + 1 < mbw then [i - mbw + 1] else [])).filter (inter[·]! == 1)
          |>.map fun (j : Nat) => ((mvx[j]! : Int) / 4, (mvy[j]! : Int) / 4)
        let v := searchMv p ref x0 y0 mvp ([quarter mvp, quarter skipMv, quarter last] ++ near)
          tools.searchRange
        let ch := MbChoice.inter (4 * v.1) (4 * v.2)
        cands := cands.push (ch, residualOf p ref mbw mbx mby ch)
      if tools.pcm || cands.isEmpty then cands := cands.push (.pcm, #[])
      let mut best := 0
      let mut bestBits := 0
      for h : k in [0:cands.size] do
        let (ch, res) := cands[k]
        let bits := (writeMb { counting := true, n := w.n } g p mbx mby typeBase ch res mvp).1.n
        if k == 0 || bits < bestBits then
          best := k
          bestBits := bits
      let (ch, res) := cands[best]!
      if pslice then
        w := w.ue skipRun
        skipRun := 0
      let (w', loc) := writeMb w g p mbx mby typeBase ch res mvp
      w := w'
      for c in [0:3] do
        for blk in [0:16] do
          let gx := 4 * mbx + blockX[blk]! / 4
          let gy := 4 * mby + blockY[blk]! / 4
          tc := tc.set! (c * (16 * mbw * mbh) + gy * (4 * mbw) + gx) loc[16 * c + blk]!.toUInt8
      match ch with
      | .intra4 ms =>
        for blk in [0:16] do
          let gx := 4 * mbx + blockX[blk]! / 4
          let gy := 4 * mby + blockY[blk]! / 4
          modes := modes.set! (gy * (4 * mbw) + gx) ms[blk]!.toUInt8
      | .inter vx vy =>
        inter := inter.set! i 1
        mvx := mvx.set! i vx
        mvy := mvy.set! i vy
      | _ => pure ()
  if pslice && skipRun > 0 then w := w.ue skipRun
  let nal := nalUnit (if key then 3 else 2) (if key then 5 else 1) w.trailing
  let lastMv := (mvx.zip mvy)
  return (nal, key,
    { e with ref := some p, lastMv, frameNum
             idrCount := if key then e.idrCount + 1 else e.idrCount
             sinceKey := if key then 0 else e.sinceKey + 1 })

end PILean.Video.H264
