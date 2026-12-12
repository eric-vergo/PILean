/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/
import PILean.Anim.Frames
import PILean.Video.H264.Tables

/-!
# The H.264 decoder

A decoder of the lossless H.264 streams that the player copy holds, written from the
standard: the High 4:4:4 Predictive profile with `qpprime_y_zero_transform_bypass_flag` 1 at QP
0, 4:4:4 at 8 bits, CAVLC, frames. It shares no code with the encoder
(`PILean.Video.H264.Encode`), only the constant tables of the standard
(`PILean.Video.H264.Tables`).

## Main definitions

* `Video.H264.Sps`, `Pps`, `parseSps`, `parsePps`: the parameter sets.
* `Video.H264.Decoder`, `Decoder.new`, `Decoder.decode`: the decoder of one NAL unit at a time;
  a slice gives a decoded picture.
* `Video.H264.Stats`: the counts of macroblock types and prediction modes met.
* `Video.H264.readCodeOf`: the entry of a code table that bits begin with.

## Implementation notes

* Supported: I and P slices, one slice for each picture; macroblocks `I_PCM`, `Intra_16x16`,
  `Intra_4x4` (`I_NxN` without the 8 × 8 transform), `P_L0_16x16` and `P_Skip`; whole-sample
  motion vectors; one active reference picture, the picture decoded before. Refused with
  `unsupported`: CABAC, other profiles and chroma formats, bit depths above 8, streams that are
  not lossless (a QP other than 0 or no transform bypass), scaling matrices, the 8 × 8
  transform, fields, more than one slice in a picture or slice groups, other partitions,
  quarter-sample motion vectors, weighted prediction, reordering and marking commands of
  reference pictures, constrained intra prediction, redundant pictures.
* Decoding follows the processes of the standard as written: the residual of a lossless block is
  its coefficients in scan order (8.5.12 with `TransformBypassModeFlag`), and for vertical and
  horizontal intra prediction the residual is summed down the columns or along the lines
  (8.5.15) before the prediction is added.
* The input is untrusted: each read beyond the payload is `truncated`, each value outside its
  range is `malformed`, each loop is bounded by the size of the picture or of the payload, and a
  failure is an `AnimError`, never a panic. The caller bounds the size of the picture
  (`Decoder.new`).

## References

* ITU-T H.264 (08/2021): 7.3 and 7.4 (syntax and semantics), 6.4 (neighbours), 8.3 (intra
  prediction), 8.4.1 (motion vectors), 8.4.2.2 (sample interpolation, whole samples only), 8.5
  (residuals with the transform bypass), 9.1 and 9.2 (Exp-Golomb codes and CAVLC).
-/

namespace PILean.Video.H264

open Anim

/-- The counts of macroblock types and modes that the decoder met. -/
structure Stats where
  /-- `I_PCM` macroblocks. -/
  pcm : Nat := 0
  /-- `Intra_16x16` macroblocks by mode. -/
  intra16 : Array Nat := Array.replicate 4 0
  /-- `Intra_4x4` blocks by mode. -/
  intra4 : Array Nat := Array.replicate 9 0
  /-- `P_L0_16x16` macroblocks. -/
  inter : Nat := 0
  /-- `P_Skip` macroblocks. -/
  skip : Nat := 0
  /-- The largest horizontal motion vector, in quarter samples, without its sign. -/
  maxMvx : Nat := 0
  /-- The largest vertical motion vector, in quarter samples, without its sign. -/
  maxMvy : Nat := 0
deriving BEq, Repr, Inhabited

/-! ### Bits -/

/-- The raw byte sequence payload of a NAL unit (7.3.1, 7.4.1): the bytes after the header byte
without the emulation prevention bytes (a 3 after two zero bytes). -/
def payloadOf (nal : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity nal.size
  let mut zeros := 0
  for i in [1:nal.size] do
    let b := nal[i]!
    if zeros ≥ 2 && b == 3 then
      zeros := 0
    else
      out := out.push b
      zeros := if b == 0 then zeros + 1 else 0
  return out

/-- A position in a payload, in bits, and the position of the stop bit (the last bit that is
1), which ends the syntax. -/
structure Bits where
  /-- The payload. -/
  data : ByteArray
  /-- The next bit. -/
  pos : Nat := 0
  /-- The position of the last bit that is 1, or 0 if there is none. -/
  stop : Nat

/-- The bits of a payload. -/
def Bits.ofPayload (d : ByteArray) : Bits := Id.run do
  for k in [0:d.size] do
    let i := d.size - 1 - k
    let v := d[i]!.toNat
    if v != 0 then
      let mut low := 0
      for j in [0:8] do
        if (v >>> j) % 2 == 1 then
          low := j
          break
      return { data := d, stop := 8 * i + 7 - low }
  return { data := d, stop := 0 }

/-- The reader of the syntax: a position in a payload, and failure as an `AnimError`. -/
abbrev ReadM := StateT Bits (Except AnimError)

/-- The next `n` bits (at most 32) as a number, the first the most significant. -/
def readBits (n : Nat) : ReadM Nat := do
  let s ← get
  if s.pos + n > 8 * s.data.size then throw .truncated
  let mut v := 0
  for k in [0:n] do
    let p := s.pos + k
    v := 2 * v + (s.data[p / 8]!.toNat >>> (7 - p % 8)) % 2
  set { s with pos := s.pos + n }
  return v

/-- One bit as a flag. -/
def readFlag : ReadM Bool := return (← readBits 1) == 1

/-- `ue(v)` (9.1): leading zero bits, a 1, and as many bits as zeros. More than 31 zeros is
`malformed`. -/
def readUe : ReadM Nat := do
  let mut zeros := 0
  for _ in [0:33] do
    if (← readBits 1) == 1 then break
    zeros := zeros + 1
    if zeros > 31 then throw (.malformed "an Exp-Golomb code with more than 31 leading zeros")
  return (1 <<< zeros) - 1 + (← readBits zeros)

/-- `se(v)` (9.1.1): the code number `k` is `(−1)^(k+1) · ⌈k / 2⌉`. -/
def readSe : ReadM Int := do
  let k ← readUe
  return if k % 2 == 1 then ((k + 1) / 2 : Nat) else -((k / 2 : Nat) : Int)

/-- `ue(v)` that must be at most `hi`. -/
def readUeTo (hi : Nat) (what : String) : ReadM Nat := do
  let v ← readUe
  if v > hi then throw (.malformed s!"{what} is {v}, more than {hi}")
  return v

/-- True while syntax remains before the trailing bits (`more_rbsp_data`, 7.2). -/
def moreData : ReadM Bool := return (← get).pos < (← get).stop

/-- The entry of a code table (lengths `lens`, codes `codes`) that the 32 bits `bits` begin
with, the first bit in the high bit: its index and its length. -/
def readCodeOf (lens codes : Array Nat) (bits : Nat) : Option (Nat × Nat) := Id.run do
  for h : i in [0:lens.size] do
    let len := lens[i]
    if len > 0 && len ≤ 32 && bits >>> (32 - len) == codes.getD i 0 then return some (i, len)
  return none

/-- The index of the entry of a code table that comes next. -/
def readCode (lens codes : Array Nat) (what : String) : ReadM Nat := do
  let s ← get
  let mut v := 0
  for k in [0:32] do
    let p := s.pos + k
    v := 2 * v + (if p < 8 * s.data.size then (s.data[p / 8]!.toNat >>> (7 - p % 8)) % 2 else 0)
  match readCodeOf lens codes v with
  | some (i, len) =>
    if s.pos + len > 8 * s.data.size then throw .truncated
    set { s with pos := s.pos + len }
    return i
  | none => throw (.malformed s!"no code of {what}")

/-! ### Parameter sets -/

/-- What the decoder uses of a sequence parameter set. -/
structure Sps where
  /-- `level_idc`. -/
  level : Nat
  /-- `log2_max_frame_num_minus4 + 4`. -/
  log2MaxFrameNum : Nat
  /-- `pic_order_cnt_type` (0 or 2). -/
  pocType : Nat
  /-- `log2_max_pic_order_cnt_lsb_minus4 + 4`. -/
  log2MaxPocLsb : Nat
  /-- The width in macroblocks. -/
  mbw : Nat
  /-- The height in macroblocks. -/
  mbh : Nat
  /-- The cropped width in samples. -/
  width : Nat
  /-- The cropped height in samples. -/
  height : Nat
  /-- The columns cropped on the left. -/
  cropLeft : Nat
  /-- The lines cropped at the top. -/
  cropTop : Nat
  /-- `video_full_range_flag` (0 when there is no VUI). -/
  fullRange : Bool
  /-- `matrix_coefficients` (2, unspecified, when there is none). -/
  matrix : Nat
deriving Repr, Inhabited

/-- The syntax of a sequence parameter set (7.3.2.1.1). Profiles, chroma formats, bit depths and
the other features that the decoder does not have are `unsupported`. -/
def readSps : ReadM Sps := do
  let profile ← readBits 8
  let _ ← readBits 8
  let level ← readBits 8
  let _ ← readUeTo 31 "seq_parameter_set_id"
  if ![100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 139, 134, 135].contains profile then
    throw (.unsupported s!"the profile {profile}: only 4:4:4 streams")
  let chroma ← readUeTo 3 "chroma_format_idc"
  if chroma != 3 then throw (.unsupported s!"chroma_format_idc {chroma}: only 4:4:4")
  if ← readFlag then throw (.unsupported "separate colour planes")
  let depthY ← readUeTo 6 "bit_depth_luma_minus8"
  let depthC ← readUeTo 6 "bit_depth_chroma_minus8"
  if depthY != 0 || depthC != 0 then throw (.unsupported "a bit depth above 8")
  if !(← readFlag) then throw (.unsupported "a stream that is not lossless (no transform bypass)")
  if ← readFlag then throw (.unsupported "scaling matrices")
  let log2MaxFrameNum := (← readUeTo 12 "log2_max_frame_num_minus4") + 4
  let pocType ← readUeTo 2 "pic_order_cnt_type"
  let mut log2MaxPocLsb := 0
  if pocType == 0 then log2MaxPocLsb := (← readUeTo 12 "log2_max_pic_order_cnt_lsb_minus4") + 4
  if pocType == 1 then throw (.unsupported "pic_order_cnt_type 1")
  let _ ← readUeTo 16 "max_num_ref_frames"
  let _ ← readFlag
  let mbw := (← readUeTo 65535 "pic_width_in_mbs_minus1") + 1
  let mbh := (← readUeTo 65535 "pic_height_in_map_units_minus1") + 1
  if !(← readFlag) then throw (.unsupported "fields (frame_mbs_only_flag 0)")
  let _ ← readFlag
  let mut crop := (0, 0, 0, 0)
  if ← readFlag then
    crop := (← readUe, ← readUe, ← readUe, ← readUe)
  let (cl, cr, ct, cb) := crop
  -- A writer crops less than a macroblock; more would let a small file cost the work of a
  -- picture far larger than its frames.
  if cl + cr ≥ 16 || ct + cb ≥ 16 then
    throw (.unsupported "a crop of 16 samples or more in a dimension")
  let mut fullRange := false
  let mut matrix := 2
  if ← readFlag then
    if ← readFlag then
      if (← readBits 8) == 255 then
        let _ ← readBits 16
        let _ ← readBits 16
    if ← readFlag then
      let _ ← readFlag
    if ← readFlag then
      let _ ← readBits 3
      fullRange ← readFlag
      if ← readFlag then
        let _ ← readBits 8
        let _ ← readBits 8
        matrix ← readBits 8
  return ({ level, log2MaxFrameNum, pocType, log2MaxPocLsb, mbw, mbh
            width := 16 * mbw - cl - cr, height := 16 * mbh - ct - cb, cropLeft := cl
            cropTop := ct, fullRange, matrix } : Sps)

/-- The sequence parameter set of a payload (`readSps`). -/
def parseSps (d : ByteArray) : Except AnimError Sps := Prod.fst <$> readSps.run (Bits.ofPayload d)

/-- What the decoder uses of a picture parameter set. -/
structure Pps where
  /-- `num_ref_idx_l0_default_active_minus1 + 1`. -/
  refDefault : Nat
  /-- `pic_init_qp_minus26 + 26`. -/
  initQp : Int
  /-- `deblocking_filter_control_present_flag`. -/
  deblockingControl : Bool
deriving Repr, Inhabited

/-- The syntax of a picture parameter set (7.3.2.2). CABAC, slice groups, weighted prediction,
constrained intra prediction, redundant pictures, the 8 × 8 transform and scaling matrices are
`unsupported`. -/
def readPps : ReadM Pps := do
  let _ ← readUeTo 255 "pic_parameter_set_id"
  let _ ← readUeTo 31 "seq_parameter_set_id"
  if ← readFlag then throw (.unsupported "CABAC")
  let _ ← readFlag
  if (← readUe) != 0 then throw (.unsupported "slice groups")
  let refDefault := (← readUeTo 31 "num_ref_idx_l0_default_active_minus1") + 1
  let _ ← readUeTo 31 "num_ref_idx_l1_default_active_minus1"
  if ← readFlag then throw (.unsupported "weighted prediction")
  let _ ← readBits 2
  let initQp := 26 + (← readSe)
  let _ ← readSe
  -- With chroma QP offsets of 0, the Cb and Cr planes have QP 0 too (8.5.8 with
  -- `ChromaArrayType` 3 uses QP′C), which the argument for the deblocking filter below needs.
  if (← readSe) != 0 then throw (.unsupported "a chroma QP offset other than 0")
  let deblockingControl ← readFlag
  if ← readFlag then throw (.unsupported "constrained intra prediction")
  if ← readFlag then throw (.unsupported "redundant pictures")
  if ← moreData then
    if ← readFlag then throw (.unsupported "the 8x8 transform")
    if ← readFlag then throw (.unsupported "scaling matrices")
    if (← readSe) != 0 then throw (.unsupported "a second chroma QP offset other than 0")
  return ({ refDefault, initQp, deblockingControl } : Pps)

/-- The picture parameter set of a payload (`readPps`). -/
def parsePps (d : ByteArray) : Except AnimError Pps := Prod.fst <$> readPps.run (Bits.ofPayload d)

/-! ### Macroblock syntax -/

/-- The position of the top-left sample of 4 × 4 block `blk` in its macroblock (6.4.3): the
8 × 8 blocks in raster order, and the 4 × 4 blocks in raster order inside each. -/
def blockPos (blk : Nat) : Nat × Nat :=
  ((blk / 4) % 2 * 8 + (blk % 4) % 2 * 4, (blk / 4) / 2 * 8 + (blk % 4) / 2 * 4)

/-- `luma4x4BlkIdx` of the block that holds sample `(x, y)` of a macroblock (6.4.13.1). -/
def blockIndexAt (x y : Nat) : Nat := 8 * (y / 8) + 4 * (x / 8) + 2 * ((y % 8) / 4) + (x % 8) / 4

/-- The state of the picture that parsing reads: the size in macroblocks, the number of the
macroblock being parsed, and `TotalCoeff` of each 4 × 4 block of each decoded macroblock
(`48 * mbAddr + 16 * plane + blkIdx`). -/
structure ParseCtx where
  /-- The width in macroblocks. -/
  mbw : Nat
  /-- The address of the macroblock. -/
  addr : Nat
  /-- `TotalCoeff` of the blocks of the macroblocks decoded so far. -/
  totals : ByteArray

/-- `nC` (9.2.1) of block `blk` of plane `c`: from `TotalCoeff` of the 4 × 4 blocks that hold
the samples to the left of and above its first sample; `own` holds those of the macroblock being
parsed. -/
def nCOf (ctx : ParseCtx) (own : Array Nat) (c blk : Nat) : Nat :=
  let (x, y) := blockPos blk
  let mbx := ctx.addr % ctx.mbw
  let get := fun (addr b : Nat) => (ctx.totals[48 * addr + 16 * c + b]!).toNat
  let a : Option Nat :=
    if x > 0 then some own[16 * c + blockIndexAt (x - 1) y]!
    else if mbx > 0 then some (get (ctx.addr - 1) (blockIndexAt 15 y)) else none
  let b : Option Nat :=
    if y > 0 then some own[16 * c + blockIndexAt x (y - 1)]!
    else if ctx.addr ≥ ctx.mbw then some (get (ctx.addr - ctx.mbw) (blockIndexAt x 15)) else none
  match a, b with
  | some na, some nb => (na + nb + 1) >>> 1
  | some na, none => na
  | none, some nb => nb
  | none, none => 0

/-- The coefficient levels of one block (7.3.5.3.2 with CAVLC, 9.2) of at most `maxNum`
coefficients under the context `nC`: the levels at scan positions `0 .. maxNum − 1`, and
`TotalCoeff`. -/
def readResidualBlock (nC maxNum : Nat) : ReadM (Array Int × Nat) := do
  let col := if 8 ≤ nC then 3 else if 4 ≤ nC then 2 else if 2 ≤ nC then 1 else 0
  let tok ← readCode coeffTokenLen[col]! coeffTokenCode[col]! "coeff_token"
  let total := tok / 4
  let ones := tok % 4
  if total > maxNum then throw (.malformed "more coefficients than the block has")
  let mut coef : Array Int := Array.replicate maxNum 0
  if total == 0 then return (coef, 0)
  let mut levels : Array Int := #[]
  let mut suffixLength := if total > 10 && ones < 3 then 1 else 0
  for i in [0:total] do
    if i < ones then
      levels := levels.push (if ← readFlag then -1 else 1)
    else
      let mut levelPrefix := 0
      for _ in [0:33] do
        if (← readBits 1) == 1 then break
        levelPrefix := levelPrefix + 1
      if levelPrefix > 28 then throw (.malformed "a level_prefix beyond the levels of 8 bits")
      let mut levelCode := (min 15 levelPrefix) <<< suffixLength
      if suffixLength > 0 || levelPrefix ≥ 14 then
        let size := if levelPrefix == 14 && suffixLength == 0 then 4
          else if levelPrefix ≥ 15 then levelPrefix - 3 else suffixLength
        levelCode := levelCode + (← readBits size)
      if levelPrefix ≥ 15 && suffixLength == 0 then levelCode := levelCode + 15
      if levelPrefix ≥ 16 then levelCode := levelCode + (1 <<< (levelPrefix - 3)) - 4096
      if i == ones && ones < 3 then levelCode := levelCode + 2
      let v : Int := if levelCode % 2 == 0 then ((levelCode + 2) >>> 1 : Nat)
        else -(((levelCode + 1) >>> 1 : Nat) : Int)
      levels := levels.push v
      if suffixLength == 0 then suffixLength := 1
      if v.natAbs > (3 <<< (suffixLength - 1)) && suffixLength < 6 then
        suffixLength := suffixLength + 1
  let mut zerosLeft := 0
  if total < maxNum then
    zerosLeft ← readCode totalZerosLen[total - 1]! totalZerosCode[total - 1]! "total_zeros"
    if total + zerosLeft > maxNum then throw (.malformed "total_zeros beyond the block")
  let mut runs : Array Nat := #[]
  for _ in [0:total - 1] do
    if zerosLeft > 0 then
      let run ← readCode runBeforeLen[min zerosLeft 7 - 1]! runBeforeCode[min zerosLeft 7 - 1]!
        "run_before"
      if run > zerosLeft then throw (.malformed "run_before beyond the zeros left")
      runs := runs.push run
      zerosLeft := zerosLeft - run
    else runs := runs.push 0
  runs := runs.push zerosLeft
  -- The levels are from the last coefficient to the first (7.4.5.3.2: coeffNum).
  let mut coeffNum := 0
  for k in [0:total] do
    let i := total - 1 - k
    coeffNum := coeffNum + (if k == 0 then 0 else 1) + runs[i]!
    coef := coef.set! coeffNum levels[i]!
  return (coef, total)

/-- The syntax of one macroblock. -/
structure MbSyntax where
  /-- 1 `Intra_4x4`, 2 `Intra_16x16`, 3 `I_PCM`, 4 `P_L0_16x16`. -/
  kind : Nat
  /-- `Intra16x16PredMode`. -/
  mode16 : Nat := 0
  /-- `prev_intra4x4_pred_mode_flag` of each block. -/
  prevFlags : Array Bool := #[]
  /-- `rem_intra4x4_pred_mode` of each block. -/
  remModes : Array Nat := #[]
  /-- `mvd_l0`. -/
  mvd : Int × Int := (0, 0)
  /-- The samples of `I_PCM`: 256 of each plane. -/
  pcm : ByteArray := .empty
  /-- `Intra16x16DCLevel` of each plane (16 each, in scan order). -/
  dc : Array Int := Array.replicate 48 0
  /-- The levels of each 4 × 4 block (`256 * plane + 16 * blkIdx + scan position`). -/
  levels : Array Int := Array.replicate 768 0
  /-- `TotalCoeff` of each 4 × 4 block (`16 * plane + blkIdx`); 16 for `I_PCM`. -/
  totals : Array Nat := Array.replicate 48 0

/-- `coded_block_pattern` for `ChromaArrayType` 3 (9.1.2): the luma part, which applies to all
three planes. -/
def readCbp (intra : Bool) : ReadM Nat := do
  let k ← readUeTo 15 "coded_block_pattern"
  return (if intra then cbpIntra else cbpInter)[k]!

/-- The residual of the three planes (7.3.5.3, `residual_luma` for Y′, Cb and Cr). -/
def readResidual (ctx : ParseCtx) (s : MbSyntax) (i16 : Bool) (cbp : Nat) : ReadM MbSyntax := do
  let mut s := s
  for c in [0:3] do
    if i16 then
      let (dc, _) ← readResidualBlock (nCOf ctx s.totals c 0) 16
      for k in [0:16] do s := { s with dc := s.dc.set! (16 * c + k) dc[k]! }
    for b8 in [0:4] do
      for b4 in [0:4] do
        let blk := 4 * b8 + b4
        if (cbp >>> b8) % 2 == 1 then
          let (lv, n) ← readResidualBlock (nCOf ctx s.totals c blk) (if i16 then 15 else 16)
          let first := if i16 then 1 else 0
          for k in [0:lv.size] do
            s := { s with levels := s.levels.set! (256 * c + 16 * blk + first + k) lv[k]! }
          s := { s with totals := s.totals.set! (16 * c + blk) n }
  return s

/-- The QP change of a macroblock, which must be 0: the stream is lossless only at QP 0. -/
def readQpDelta : ReadM Unit := do
  if (← readSe) != 0 then throw (.unsupported "a change of QP (the stream is not lossless)")

/-- The syntax of one macroblock (7.3.5) of a slice, after `mb_skip_run`. -/
def readMacroblock (ctx : ParseCtx) (pslice : Bool) : ReadM MbSyntax := do
  let mut t ← readUeTo 30 "mb_type"
  if pslice then
    if t == 0 then
      let mvd := (← readSe, ← readSe)
      let cbp ← readCbp false
      let s : MbSyntax := { kind := 4, mvd }
      if cbp == 0 then return s
      readQpDelta
      return ← readResidual ctx s false cbp
    if t < 5 then throw (.unsupported "partitions smaller than 16x16")
    t := t - 5
  if t == 25 then
    -- pcm_alignment_zero_bit, then the samples.
    let pad := (8 - (← get).pos % 8) % 8
    if (← readBits pad) != 0 then throw (.malformed "a PCM alignment bit that is not 0")
    let mut pcm := ByteArray.emptyWithCapacity 768
    for _ in [0:768] do pcm := pcm.push (← readBits 8).toUInt8
    return { kind := 3, pcm, totals := Array.replicate 48 16 }
  if t > 25 then throw (.malformed s!"mb_type {t}")
  if t == 0 then
    let mut flags : Array Bool := #[]
    let mut rems : Array Nat := #[]
    for _ in [0:16] do
      let f ← readFlag
      flags := flags.push f
      let rem ← if f then pure 0 else readBits 3
      rems := rems.push rem
    let cbp ← readCbp true
    let s : MbSyntax := { kind := 1, prevFlags := flags, remModes := rems }
    if cbp == 0 then return s
    readQpDelta
    return ← readResidual ctx s false cbp
  let mode16 := (t - 1) % 4
  if (t - 1) / 4 % 3 != 0 then
    throw (.malformed "an Intra_16x16 type with chroma coefficients in 4:4:4")
  let cbp := if t ≥ 13 then 15 else 0
  readQpDelta
  readResidual ctx { kind := 2, mode16 } true cbp

/-! ### Reconstruction -/

/-- A picture being decoded: three planes of `width × height` samples. -/
structure Frame where
  /-- The width in samples. -/
  width : Nat
  /-- The height in samples. -/
  height : Nat
  /-- The samples, plane after plane. -/
  data : ByteArray

/-- The sample of plane `c` at `(x, y)`. -/
@[inline] def Frame.get (f : Frame) (c x y : Nat) : Int :=
  (f.data[(c * f.height + y) * f.width + x]!).toNat

/-- `Clip1` (5.7) for 8 bits. -/
@[inline] def clip255 (v : Int) : UInt8 :=
  if v < 0 then 0 else if v > 255 then 255 else v.toNat.toUInt8

/-- The 4 × 4 residual of a block from its levels in scan order (8.5.6 with the zig-zag scan;
8.5.12 with the transform bypass: the residual is the coefficients), line by line. -/
def blockResidual (lv : Array Int) : Array Int := Id.run do
  let mut r : Array Int := Array.replicate 16 0
  for k in [0:16] do r := r.set! zigzag[k]! lv[k]!
  return r

/-- The residual of an `n × n` array, line by line, summed down each column (`horizontal`
false) or along each line (8.5.15). -/
def bypassSum (r : Array Int) (n : Nat) (horizontal : Bool) : Array Int := Id.run do
  let mut r := r
  for i in [1:n] do
    for j in [0:n] do
      if horizontal then r := r.set! (j * n + i) (r[j * n + i]! + r[j * n + i - 1]!)
      else r := r.set! (i * n + j) (r[i * n + j]! + r[(i - 1) * n + j]!)
  return r

/-- Availability of the neighbouring macroblocks of the macroblock at `addr` (6.4.10.1 with one
slice): A to the left, B above, C above to the right, D above to the left. -/
def neighbours (mbw addr : Nat) : Bool × Bool × Bool × Bool :=
  let (x, y) := (addr % mbw, addr / mbw)
  (x > 0, y > 0, y > 0 && x + 1 < mbw, x > 0 && y > 0)

/-- The neighbouring sample `(xN, yN)` of the macroblock at `addr`, relative to its top-left
sample, or none if it is not available (6.4.12): outside the picture, in a macroblock to the
right on or below the current line (not yet decoded), or in a 4 × 4 block of this macroblock
that comes at or after `blk`. -/
def neighbourSample (f : Frame) (mbw addr blk : Nat) (c : Nat) (xN yN : Int) : Option Int :=
  let (mx, my) := (addr % mbw, addr / mbw)
  let (px, py) := ((16 * mx : Int) + xN, (16 * my : Int) + yN)
  if px < 0 || py < 0 || px ≥ f.width || py ≥ f.height then none
  else if xN > 15 && yN ≥ 0 then none
  else if 0 ≤ xN && xN ≤ 15 && 0 ≤ yN && yN ≤ 15 then
    if blockIndexAt xN.toNat yN.toNat < blk then some (f.get c px.toNat py.toNat) else none
  else some (f.get c px.toNat py.toNat)

/-- The prediction of `Intra_4x4` mode `mode` for block `blk` of plane `c` (8.3.1.2), line by
line, from the decoded samples of `f`; an error if a sample that the mode needs is missing. -/
def predict4 (f : Frame) (mbw addr blk c mode : Nat) : Except AnimError (Array Int) := do
  let (bx, by_) := blockPos blk
  let n := fun (x y : Int) => neighbourSample f mbw addr blk c ((bx : Int) + x) ((by_ : Int) + y)
  -- p[x, −1] for x = 0..7, with p[3, −1] for x = 4..7 when those are missing (8.3.1.2).
  let above0 := (List.range 8).map fun (x : Nat) => n x (-1)
  let above := if above0[4]!.isNone && above0[3]!.isSome then
    above0.take 4 ++ List.replicate 4 above0[3]! else above0
  let left := (List.range 4).map fun (y : Nat) => n (-1) y
  let corner := n (-1) (-1)
  let P := fun (x y : Int) =>
    if y < 0 then (if x < 0 then corner else above[x.toNat]!) else left[y.toNat]!
  let need := fun (x y : Int) => match P x y with
    | some v => (pure v : Except AnimError Int)
    | none => throw (.malformed s!"Intra_4x4 mode {mode} without its neighbours")
  let mut out : Array Int := Array.emptyWithCapacity 16
  for y in [0:4] do
    for x in [0:4] do
      let (xi, yi) : Int × Int := (x, y)
      let v ← match mode with
        | 0 => need xi (-1)
        | 1 => need (-1) yi
        | 2 =>
          let ts := (List.range 4).map fun (i : Nat) => P i (-1)
          let ls := (List.range 4).map fun (i : Nat) => P (-1) i
          let sum := fun (l : List (Option Int)) => l.foldl (fun a o => a + o.getD 0) 0
          if ts.all (·.isSome) && ls.all (·.isSome) then pure ((sum ts + sum ls + 4) >>> 3)
          else if ls.all (·.isSome) then pure ((sum ls + 2) >>> 2)
          else if ts.all (·.isSome) then pure ((sum ts + 2) >>> 2)
          else pure 128
        | 3 =>
          if x == 3 && y == 3 then return' ((← need 6 (-1)) + 3 * (← need 7 (-1)) + 2) 2
          else return' ((← need (xi + yi) (-1)) + 2 * (← need (xi + yi + 1) (-1)) +
            (← need (xi + yi + 2) (-1)) + 2) 2
        | 4 =>
          if x > y then return' ((← need (xi - yi - 2) (-1)) + 2 * (← need (xi - yi - 1) (-1)) +
            (← need (xi - yi) (-1)) + 2) 2
          else if x < y then return' ((← need (-1) (yi - xi - 2)) +
            2 * (← need (-1) (yi - xi - 1)) + (← need (-1) (yi - xi)) + 2) 2
          else return' ((← need 0 (-1)) + 2 * (← need (-1) (-1)) + (← need (-1) 0) + 2) 2
        | 5 =>
          let z := 2 * xi - yi
          let k := xi - (yi >>> 1)
          if z ≥ 0 && z % 2 == 0 then return' ((← need (k - 1) (-1)) + (← need k (-1)) + 1) 1
          else if z ≥ 0 then
            return' ((← need (k - 2) (-1)) + 2 * (← need (k - 1) (-1)) + (← need k (-1)) + 2) 2
          else if z == -1 then
            return' ((← need (-1) 0) + 2 * (← need (-1) (-1)) + (← need 0 (-1)) + 2) 2
          else return' ((← need (-1) (yi - 1)) + 2 * (← need (-1) (yi - 2)) +
            (← need (-1) (yi - 3)) + 2) 2
        | 6 =>
          let z := 2 * yi - xi
          let k := yi - (xi >>> 1)
          if z ≥ 0 && z % 2 == 0 then return' ((← need (-1) (k - 1)) + (← need (-1) k) + 1) 1
          else if z ≥ 0 then
            return' ((← need (-1) (k - 2)) + 2 * (← need (-1) (k - 1)) + (← need (-1) k) + 2) 2
          else if z == -1 then
            return' ((← need (-1) 0) + 2 * (← need (-1) (-1)) + (← need 0 (-1)) + 2) 2
          else return' ((← need (xi - 1) (-1)) + 2 * (← need (xi - 2) (-1)) +
            (← need (xi - 3) (-1)) + 2) 2
        | 7 =>
          let k := xi + (yi >>> 1)
          if y % 2 == 0 then return' ((← need k (-1)) + (← need (k + 1) (-1)) + 1) 1
          else return' ((← need k (-1)) + 2 * (← need (k + 1) (-1)) + (← need (k + 2) (-1)) + 2) 2
        | _ =>
          let z := xi + 2 * yi
          let k := yi + (xi >>> 1)
          if z > 5 then need (-1) 3
          else if z == 5 then return' ((← need (-1) 2) + 3 * (← need (-1) 3) + 2) 2
          else if z % 2 == 0 then return' ((← need (-1) k) + (← need (-1) (k + 1)) + 1) 1
          else return' ((← need (-1) k) + 2 * (← need (-1) (k + 1)) + (← need (-1) (k + 2)) + 2) 2
      out := out.push v
  return out
where
  /-- `v >> s`, the shift of the standard (rounded down). -/
  return' (v : Int) (s : Nat) : Except AnimError Int := pure (v >>> s)

/-- The prediction of `Intra_16x16` mode `mode` for plane `c` of the macroblock at `addr`
(8.3.3), line by line; an error if a sample that the mode needs is missing. -/
def predict16 (f : Frame) (mbw addr c mode : Nat) : Except AnimError (Array Int) := do
  let n := fun (x y : Int) => neighbourSample f mbw addr 16 c x y
  let top := (List.range 16).map fun (x : Nat) => n x (-1)
  let left := (List.range 16).map fun (y : Nat) => n (-1) y
  let corner := n (-1) (-1)
  let missing : AnimError := .malformed s!"Intra_16x16 mode {mode} without its neighbours"
  let sum := fun (l : List (Option Int)) => l.foldl (fun a o => a + o.getD 0) 0
  let hasTop := top.all (·.isSome)
  let hasLeft := left.all (·.isSome)
  match mode with
  | 0 =>
    if !hasTop then throw missing
    return (List.range 256).toArray.map fun i => top[i % 16]!.getD 0
  | 1 =>
    if !hasLeft then throw missing
    return (List.range 256).toArray.map fun i => left[i / 16]!.getD 0
  | 2 =>
    let v : Int := if hasTop && hasLeft then (sum top + sum left + 16) >>> 5
      else if hasLeft then (sum left + 8) >>> 4
      else if hasTop then (sum top + 8) >>> 4 else 128
    return Array.replicate 256 v
  | _ =>
    if !hasTop || !hasLeft || corner.isNone then throw missing
    let pt := fun (x : Int) => if x < 0 then corner.getD 0 else top[x.toNat]!.getD 0
    let pl := fun (y : Int) => if y < 0 then corner.getD 0 else left[y.toNat]!.getD 0
    let h := (List.range 8).foldl (fun (a : Int) (i : Nat) =>
      a + ((i : Int) + 1) * (pt (8 + (i : Int)) - pt (6 - (i : Int)))) 0
    let v := (List.range 8).foldl (fun (a : Int) (i : Nat) =>
      a + ((i : Int) + 1) * (pl (8 + (i : Int)) - pl (6 - (i : Int)))) 0
    let a := 16 * (pl 15 + pt 15)
    let b := (5 * h + 32) >>> 6
    let cc := (5 * v + 32) >>> 6
    return (List.range 256).toArray.map fun i =>
      let (x, y) : Int × Int := ((i % 16 : Nat), (i / 16 : Nat))
      ((clip255 ((a + b * (x - 7) + cc * (y - 7) + 16) >>> 5)).toNat : Int)

/-! ### The decoder -/

/-- A decoder: the parameter sets, the reference picture (the picture decoded before) and the
counts so far. -/
structure Decoder where
  /-- The sequence parameter set. -/
  sps : Sps
  /-- The picture parameter set. -/
  pps : Pps
  /-- The payload of the sequence parameter set, to compare with sets in the stream. -/
  spsPayload : ByteArray
  /-- The payload of the picture parameter set. -/
  ppsPayload : ByteArray
  /-- The picture decoded before, none before the first. -/
  ref : Option Frame := none
  /-- The counts of macroblock types and modes. -/
  stats : Stats := {}
  /-- `frame_num` of the picture decoded before. -/
  frameNum : Nat := 0

/-- A decoder for the parameter sets `sps` and `pps` (NAL units). The result is `tooLarge` if the
coded picture has more than `maxSamples` samples in a plane. -/
def Decoder.new (sps pps : ByteArray) (maxSamples : Nat) : Except AnimError Decoder := do
  if sps.size < 2 || sps[0]! &&& 31 != 7 then throw (.malformed "not a sequence parameter set")
  if pps.size < 2 || pps[0]! &&& 31 != 8 then throw (.malformed "not a picture parameter set")
  let s ← parseSps (payloadOf sps)
  if 256 * s.mbw * s.mbh > maxSamples then throw (.tooLarge "the coded picture")
  let p ← parsePps (payloadOf pps)
  return { sps := s, pps := p, spsPayload := payloadOf sps, ppsPayload := payloadOf pps }

/-- Motion data of a decoded macroblock: whether it is predicted from reference index 0, and its
vector. -/
structure Motion where
  /-- Predicted from reference index 0. -/
  inter : Bool := false
  /-- The horizontal vector in quarter samples. -/
  x : Int := 0
  /-- The vertical vector in quarter samples. -/
  y : Int := 0
deriving Inhabited

/-- The median of three numbers. -/
def median3 (a b c : Int) : Int := a + b + c - min a (min b c) - max a (max b c)

/-- The motion vector predictor of a 16 × 16 partition (8.4.1.3) and the vector of `P_Skip`
(8.4.1.1) at `addr`, from the motion of the decoded macroblocks. -/
def predictMotion (mo : Array Motion) (mbw addr : Nat) : (Int × Int) × (Int × Int) :=
  let (hasA, hasB, hasC, hasD) := neighbours mbw addr
  -- (available, refIdx, vector) of a neighbour.
  let info := fun (ok : Bool) (a : Nat) =>
    if !ok then (false, (-1 : Int), ((0 : Int), (0 : Int)))
    else
      let m := mo[a]!
      if m.inter then (true, 0, (m.x, m.y)) else (true, -1, (0, 0))
  let na := info hasA (addr - 1)
  let nb := info hasB (addr - mbw)
  let nc := if hasC then info true (addr - mbw + 1) else info hasD (addr - mbw - 1)
  let (nb, nc) := if !nb.1 && !nc.1 && na.1 then (na, na) else (nb, nc)
  let same := [na, nb, nc].filter (·.2.1 == 0)
  let mvp := match same with
    | [one] => one.2.2
    | _ => (median3 na.2.2.1 nb.2.2.1 nc.2.2.1, median3 na.2.2.2 nb.2.2.2 nc.2.2.2)
  let skip :=
    if !hasA || !hasB then (0, 0)
    else if na.2.1 == 0 && na.2.2 == (0, 0) then (0, 0)
    else if nb.2.1 == 0 && nb.2.2 == (0, 0) then (0, 0)
    else mvp
  (mvp, skip)

/-- The slice header (7.3.3) up to the slice data: true for a P slice, and `frame_num`. -/
def readSliceHeader (d : Decoder) (refIdc : Nat) (idr : Bool) : ReadM (Bool × Nat) := do
  let sps := d.sps
  if (← readUe) != 0 then throw (.unsupported "more than one slice in a picture")
  let st ← readUeTo 9 "slice_type"
  let pslice := st % 5 == 0
  if !pslice && st % 5 != 2 then throw (.unsupported s!"slice_type {st}")
  if idr && pslice then throw (.malformed "a P slice in an IDR picture")
  let _ ← readUeTo 255 "pic_parameter_set_id"
  let frameNum ← readBits sps.log2MaxFrameNum
  if idr then let _ ← readUeTo 65535 "idr_pic_id"
  if sps.pocType == 0 then let _ ← readBits sps.log2MaxPocLsb
  if pslice then
    let mut refs := d.pps.refDefault
    if ← readFlag then refs := (← readUeTo 31 "num_ref_idx_l0_active_minus1") + 1
    if refs != 1 then throw (.unsupported "more than one active reference picture")
    if ← readFlag then throw (.unsupported "reordering of the reference list")
  if refIdc != 0 then
    if idr then
      let _ ← readFlag
      if ← readFlag then throw (.unsupported "long-term reference pictures")
    else if ← readFlag then throw (.unsupported "marking commands of reference pictures")
  let qp := d.pps.initQp + (← readSe)
  if qp != 0 then throw (.unsupported "a QP other than 0 (the stream is not lossless)")
  if d.pps.deblockingControl then
    let idc ← readUeTo 2 "disable_deblocking_filter_idc"
    -- The filter changes no sample here: every macroblock has QP 0 in all three planes (the
    -- chroma offsets are 0, and I_PCM counts as QP 0), so `indexA` is `FilterOffsetA`, at most
    -- 12, and alpha′ is 0 for `indexA` below 16 (Table 8-16): no edge is filtered (8.7.2.2).
    if idc != 1 then
      let a ← readSe
      let b ← readSe
      if a.natAbs > 6 || b.natAbs > 6 then throw (.malformed "a deblocking offset beyond 6")
  return (pslice, frameNum)

/-- The sample at `(x, y)` of a reference picture displaced by a whole-sample vector, with the
coordinates clamped into the picture (8.4.2.2.1). -/
@[inline] def Frame.refAt (f : Frame) (c : Nat) (x y : Int) : Int :=
  f.get c (if x < 0 then 0 else min x.toNat (f.width - 1))
    (if y < 0 then 0 else min y.toNat (f.height - 1))

/-- The decoded picture of one slice NAL unit (the payload after the header byte), with the
counts updated. -/
def Decoder.decodeSlice (d : Decoder) (refIdc : Nat) (idr : Bool) (payload : ByteArray) :
    Except AnimError (Frame × Decoder) := do
  let sps := d.sps
  let (mbw, mbh) := (sps.mbw, sps.mbh)
  let total := mbw * mbh
  let ((pslice, frameNum), bits0) ← (readSliceHeader d refIdc idr).run (Bits.ofPayload payload)
  -- Every picture is a reference picture and gaps are not allowed (7.4.3): `frame_num` is 0 at
  -- an IDR picture and one more than before (modulo its range) at the others.
  if idr && frameNum != 0 then throw (.malformed "an IDR picture with frame_num other than 0")
  if !idr && frameNum != (d.frameNum + 1) % (1 <<< sps.log2MaxFrameNum) then
    throw (.unsupported "a gap in frame_num or a picture that is not a reference")
  let (fw, fh) := (16 * mbw, 16 * mbh)
  let ref : Frame := d.ref.getD { width := fw, height := fh, data := .empty }
  if pslice && d.ref.isNone then throw (.malformed "a P slice with no picture before it")
  let mut data := Png.filledBytes (3 * fw * fh)
  let mut bits := bits0
  let mut totals := Png.filledBytes (48 * total)
  let mut kinds := Png.filledBytes total
  let mut modes := Png.filledBytes (16 * total) 2
  let mut motion : Array Motion := Array.replicate total {}
  let mut stats := d.stats
  let mut addr := 0
  for _ in [0:total + 1] do
    let mut more := true
    if pslice then
      let (run, b') ← readUe.run bits
      bits := b'
      if addr + run > total then throw (.malformed "mb_skip_run beyond the picture")
      for _ in [0:run] do
        -- P_Skip: the predicted vector, no residual.
        let (_, mv) := predictMotion motion mbw addr
        if mv.1 % 4 != 0 || mv.2 % 4 != 0 then
          throw (.unsupported "a motion vector of a fraction of a sample")
        let (mx, my) := (16 * (addr % mbw), 16 * (addr / mbw))
        for c in [0:3] do
          for y in [0:16] do
            for x in [0:16] do
              let v := ref.refAt c ((mx + x : Nat) + mv.1 / 4) ((my + y : Nat) + mv.2 / 4)
              data := data.set! ((c * fh + my + y) * fw + mx + x) v.toNat.toUInt8
        motion := motion.set! addr { inter := true, x := mv.1, y := mv.2 }
        kinds := kinds.set! addr 5
        stats := { stats with skip := stats.skip + 1, maxMvx := max stats.maxMvx mv.1.natAbs
                              maxMvy := max stats.maxMvy mv.2.natAbs }
        addr := addr + 1
      if run > 0 then
        more := (← moreData.run bits).1
    if more then
      if addr ≥ total then throw (.malformed "more macroblocks than the picture has")
      let (s, b') ← (readMacroblock { mbw, addr, totals } pslice).run bits
      bits := b'
      let (mx, my) := (16 * (addr % mbw), 16 * (addr / mbw))
      let at_ := fun (c x y : Nat) => (c * fh + my + y) * fw + mx + x
      match s.kind with
      | 3 =>
        for c in [0:3] do
          for k in [0:256] do data := data.set! (at_ c (k % 16) (k / 16)) s.pcm[256 * c + k]!
        stats := { stats with pcm := stats.pcm + 1 }
      | 2 =>
        for c in [0:3] do
          let pred ← predict16 { width := fw, height := fh, data } mbw addr c s.mode16
          -- Each block's DC from the DC levels (8.5.10), the rest from its own levels.
          let dcm := blockResidual ((List.range 16).toArray.map fun k => s.dc[16 * c + k]!)
          let mut r : Array Int := Array.replicate 256 0
          for blk in [0:16] do
            let (bx, by_) := blockPos blk
            let lv := (List.range 16).toArray.map fun k =>
              if k == 0 then dcm[(by_ / 4) * 4 + bx / 4]! else s.levels[256 * c + 16 * blk + k]!
            let rb := blockResidual lv
            for k in [0:16] do r := r.set! ((by_ + k / 4) * 16 + bx + k % 4) rb[k]!
          if s.mode16 < 2 then r := bypassSum r 16 (s.mode16 == 1)
          for k in [0:256] do data := data.set! (at_ c (k % 16) (k / 16)) (clip255 (pred[k]! + r[k]!))
        stats := { stats with intra16 := stats.intra16.modify s.mode16 (· + 1) }
      | 1 =>
        let mut own : Array Nat := Array.replicate 16 2
        let (hasA, hasB, _, _) := neighbours mbw addr
        for blk in [0:16] do
          let (bx, by_) := blockPos blk
          -- The predicted mode (8.3.1.1) of the blocks that hold the samples to the left and
          -- above: 2 for a macroblock that is not Intra_4x4, and when one is missing.
          let modeOf := fun (inMb : Bool) (a b : Nat) =>
            if inMb then own[b]! else if kinds[a]! == 1 then (modes[16 * a + b]!).toNat else 2
          let dcPred := (bx == 0 && !hasA) || (by_ == 0 && !hasB)
          let pm := if dcPred then 2 else
            min (modeOf (bx > 0) (addr - 1) (blockIndexAt ((bx + 15) % 16) by_))
              (modeOf (by_ > 0) (addr - mbw) (blockIndexAt bx ((by_ + 15) % 16)))
          let m := if s.prevFlags[blk]! then pm
            else if s.remModes[blk]! < pm then s.remModes[blk]! else s.remModes[blk]! + 1
          own := own.set! blk m
          for c in [0:3] do
            let pred ← predict4 { width := fw, height := fh, data } mbw addr blk c m
            let mut r := blockResidual ((List.range 16).toArray.map fun k =>
              s.levels[256 * c + 16 * blk + k]!)
            if m < 2 then r := bypassSum r 4 (m == 1)
            for k in [0:16] do
              data := data.set! (at_ c (bx + k % 4) (by_ + k / 4)) (clip255 (pred[k]! + r[k]!))
          stats := { stats with intra4 := stats.intra4.modify m (· + 1) }
        for blk in [0:16] do modes := modes.set! (16 * addr + blk) own[blk]!.toUInt8
      | _ =>
        let (mvp, _) := predictMotion motion mbw addr
        let mv := (mvp.1 + s.mvd.1, mvp.2 + s.mvd.2)
        if mv.1 % 4 != 0 || mv.2 % 4 != 0 then
          throw (.unsupported "a motion vector of a fraction of a sample")
        for c in [0:3] do
          for blk in [0:16] do
            let (bx, by_) := blockPos blk
            let r := blockResidual ((List.range 16).toArray.map fun k =>
              s.levels[256 * c + 16 * blk + k]!)
            for k in [0:16] do
              let (x, y) := (bx + k % 4, by_ + k / 4)
              let p := ref.refAt c ((mx + x : Nat) + mv.1 / 4) ((my + y : Nat) + mv.2 / 4)
              data := data.set! (at_ c x y) (clip255 (p + r[k]!))
        motion := motion.set! addr { inter := true, x := mv.1, y := mv.2 }
        stats := { stats with inter := stats.inter + 1, maxMvx := max stats.maxMvx mv.1.natAbs
                              maxMvy := max stats.maxMvy mv.2.natAbs }
      kinds := kinds.set! addr s.kind.toUInt8
      for k in [0:48] do totals := totals.set! (48 * addr + k) s.totals[k]!.toUInt8
      addr := addr + 1
      more := (← moreData.run bits).1
    if !more then break
  if addr != total then throw (.malformed "a slice that does not cover the picture")
  let f : Frame := { width := fw, height := fh, data }
  return (f, { d with ref := some f, stats, frameNum })

/-- Decodes one NAL unit: a slice gives its picture. Parameter sets must be those of the
decoder; supplemental information, access unit delimiters and filler data are skipped; other
units are `unsupported`. -/
def Decoder.decode (d : Decoder) (nal : ByteArray) :
    Except AnimError (Option Frame × Decoder) := do
  if nal.isEmpty then throw (.malformed "an empty NAL unit")
  let head := nal[0]!.toNat
  if head ≥ 128 then throw (.malformed "forbidden_zero_bit is 1")
  let (refIdc, kind) := ((head >>> 5) % 4, head % 32)
  match kind with
  | 1 | 5 =>
    let (f, d) ← d.decodeSlice refIdc (kind == 5) (payloadOf nal)
    return (some f, d)
  | 7 =>
    if payloadOf nal != d.spsPayload then throw (.unsupported "a second sequence parameter set")
    return (none, d)
  | 8 =>
    if payloadOf nal != d.ppsPayload then throw (.unsupported "a second picture parameter set")
    return (none, d)
  | 6 | 9 | 12 => return (none, d)
  | k => throw (.unsupported s!"NAL unit type {k}")

/-- The samples of a decoded picture inside the cropping window, plane after plane. -/
def Decoder.crop (d : Decoder) (f : Frame) : ByteArray := Id.run do
  let s := d.sps
  let mut out := ByteArray.emptyWithCapacity (3 * s.width * s.height)
  for c in [0:3] do
    for y in [0:s.height] do
      let o := (c * f.height + s.cropTop + y) * f.width + s.cropLeft
      out := out ++ f.data.extract o (o + s.width)
  return out

end PILean.Video.H264
