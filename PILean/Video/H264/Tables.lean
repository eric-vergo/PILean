/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/

/-!
# Constant tables of H.264

The constant tables of the standard that the encoder (`PILean.Video.H264.Encode`) and the
decoder (`PILean.Video.H264.Read`) both use: the variable-length codes of CAVLC, the mapping of
`coded_block_pattern`, the zig-zag scan, and the positions of the 4 × 4 blocks of a macroblock.
They are transcribed from the standard. The tests check that each code table is a prefix code
that the decoder's search reads back for every entry, and ffmpeg's decoder (outside the tests)
decoded the test streams of every table to the encoder's input.

## Main definitions

* `Video.H264.coeffTokenLen`, `coeffTokenCode`: `coeff_token` (Table 9-5) for `0 ≤ nC < 2`,
  `2 ≤ nC < 4`, `4 ≤ nC < 8` and `8 ≤ nC`.
* `Video.H264.totalZerosLen`, `totalZerosCode`: `total_zeros` for 4 × 4 blocks (Tables 9-7 and
  9-8).
* `Video.H264.runBeforeLen`, `runBeforeCode`: `run_before` (Table 9-10).
* `Video.H264.cbpIntra`, `cbpInter`: `coded_block_pattern` of each code number when
  `ChromaArrayType` is 0 or 3 (Table 9-4).
* `Video.H264.zigzag`: the position of each coefficient of the zig-zag scan (Table 8-13).
* `Video.H264.blockX`, `blockY`: the position of each 4 × 4 luma block (6.4.3).

## References

* ITU-T H.264 (08/2021), Tables 8-13, 9-4, 9-5, 9-7, 9-8 and 9-10, and 6.4.3.
-/

namespace PILean.Video.H264

/-- The column of Table 9-5 for `nC`: 0 for `0 ≤ nC < 2`, 1 for `2 ≤ nC < 4`, 2 for
`4 ≤ nC < 8`, 3 for `8 ≤ nC`. -/
def tokenTable (nC : Nat) : Nat :=
  if nC < 2 then 0 else if nC < 4 then 1 else if nC < 8 then 2 else 3

/-- The lengths of `coeff_token` (Table 9-5): for each column of `tokenTable`, the entry
`4 * TotalCoeff + TrailingOnes` (0 where the pair cannot occur). -/
def coeffTokenLen : Array (Array Nat) := #[
  #[1, 0, 0, 0,
    6, 2, 0, 0,     8, 6, 3, 0,     9, 8, 7, 5,    10, 9, 8, 6,
    11, 10, 9, 7,   13, 11, 10, 8,  13, 13, 11, 9,  13, 13, 13, 10,
    14, 14, 13, 11, 14, 14, 14, 13, 15, 15, 14, 14, 15, 15, 15, 14,
    16, 15, 15, 15, 16, 16, 16, 15, 16, 16, 16, 16, 16, 16, 16, 16],
  #[2, 0, 0, 0,
    6, 2, 0, 0,     6, 5, 3, 0,     7, 6, 6, 4,     8, 6, 6, 4,
    8, 7, 7, 5,     9, 8, 8, 6,     11, 9, 9, 6,    11, 11, 11, 7,
    12, 11, 11, 9,  12, 12, 12, 11, 12, 12, 12, 11, 13, 13, 13, 12,
    13, 13, 13, 13, 13, 14, 13, 13, 14, 14, 14, 13, 14, 14, 14, 14],
  #[4, 0, 0, 0,
    6, 4, 0, 0,     6, 5, 4, 0,     6, 5, 5, 4,     7, 5, 5, 4,
    7, 5, 5, 4,     7, 6, 6, 4,     7, 6, 6, 4,     8, 7, 7, 5,
    8, 8, 7, 6,     9, 8, 8, 7,     9, 9, 8, 8,     9, 9, 9, 8,
    10, 9, 9, 9,    10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
  #[6, 0, 0, 0,
    6, 6, 0, 0,     6, 6, 6, 0,     6, 6, 6, 6,     6, 6, 6, 6,
    6, 6, 6, 6,     6, 6, 6, 6,     6, 6, 6, 6,     6, 6, 6, 6,
    6, 6, 6, 6,     6, 6, 6, 6,     6, 6, 6, 6,     6, 6, 6, 6,
    6, 6, 6, 6,     6, 6, 6, 6,     6, 6, 6, 6,     6, 6, 6, 6]]

/-- The codes of `coeff_token` (Table 9-5), as numbers of `coeffTokenLen` bits, in the same
order. The last column is the 6-bit code `4 * (TotalCoeff − 1) + TrailingOnes`, and 3 for no
coefficient. -/
def coeffTokenCode : Array (Array Nat) := #[
  #[1, 0, 0, 0,
    5, 1, 0, 0,     7, 4, 1, 0,     7, 6, 5, 3,     7, 6, 5, 3,
    7, 6, 5, 4,     15, 6, 5, 4,    11, 14, 5, 4,   8, 10, 13, 4,
    15, 14, 9, 4,   11, 10, 13, 12, 15, 14, 9, 12,  11, 10, 13, 8,
    15, 1, 9, 12,   11, 14, 13, 8,  7, 10, 9, 12,   4, 6, 5, 8],
  #[3, 0, 0, 0,
    11, 2, 0, 0,    7, 7, 3, 0,     7, 10, 9, 5,    7, 6, 5, 4,
    4, 6, 5, 6,     7, 6, 5, 8,     15, 6, 5, 4,    11, 14, 13, 4,
    15, 10, 9, 4,   11, 14, 13, 12, 8, 10, 9, 8,    15, 14, 13, 12,
    11, 10, 9, 12,  7, 11, 6, 8,    9, 8, 10, 1,    7, 6, 5, 4],
  #[15, 0, 0, 0,
    15, 14, 0, 0,   11, 15, 13, 0,  8, 12, 14, 12,  15, 10, 11, 11,
    11, 8, 9, 10,   9, 14, 13, 9,   8, 10, 9, 8,    15, 14, 13, 13,
    11, 14, 10, 12, 15, 10, 13, 12, 11, 14, 9, 12,  8, 10, 13, 8,
    13, 7, 9, 12,   9, 12, 11, 10,  5, 8, 7, 6,     1, 4, 3, 2],
  #[3, 0, 0, 0,
    0, 1, 0, 0,     4, 5, 6, 0,     8, 9, 10, 11,   12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]]

/-- The lengths of `total_zeros` for 4 × 4 blocks (Tables 9-7 and 9-8): entry `TotalCoeff − 1`,
then `total_zeros`. -/
def totalZerosLen : Array (Array Nat) := #[
  #[1, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9],
  #[3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6],
  #[4, 3, 3, 3, 4, 4, 3, 3, 4, 5, 5, 6, 5, 6],
  #[5, 3, 4, 4, 3, 3, 3, 4, 3, 4, 5, 5, 5],
  #[4, 4, 4, 3, 3, 3, 3, 3, 4, 5, 4, 5],
  #[6, 5, 3, 3, 3, 3, 3, 3, 4, 3, 6],
  #[6, 5, 3, 3, 3, 2, 3, 4, 3, 6],
  #[6, 4, 5, 3, 2, 2, 3, 3, 6],
  #[6, 6, 4, 2, 2, 3, 2, 5],
  #[5, 5, 3, 2, 2, 2, 4],
  #[4, 4, 3, 3, 1, 3],
  #[4, 4, 2, 1, 3],
  #[3, 3, 1, 2],
  #[2, 2, 1],
  #[1, 1]]

/-- The codes of `total_zeros` for 4 × 4 blocks, in the order of `totalZerosLen`. -/
def totalZerosCode : Array (Array Nat) := #[
  #[1, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1],
  #[7, 6, 5, 4, 3, 5, 4, 3, 2, 3, 2, 3, 2, 1, 0],
  #[5, 7, 6, 5, 4, 3, 4, 3, 2, 3, 2, 1, 1, 0],
  #[3, 7, 5, 4, 6, 5, 4, 3, 3, 2, 2, 1, 0],
  #[5, 4, 3, 7, 6, 5, 4, 3, 2, 1, 1, 0],
  #[1, 1, 7, 6, 5, 4, 3, 2, 1, 1, 0],
  #[1, 1, 5, 4, 3, 3, 2, 1, 1, 0],
  #[1, 1, 1, 3, 3, 2, 2, 1, 0],
  #[1, 0, 1, 3, 2, 1, 1, 1],
  #[1, 0, 1, 3, 2, 1, 1],
  #[0, 1, 1, 2, 1, 3],
  #[0, 1, 1, 1, 1],
  #[0, 1, 1, 1],
  #[0, 1, 1],
  #[0, 1]]

/-- The lengths of `run_before` (Table 9-10): entry `min zerosLeft 7 − 1`, then `run_before`. -/
def runBeforeLen : Array (Array Nat) := #[
  #[1, 1],
  #[1, 2, 2],
  #[2, 2, 2, 2],
  #[2, 2, 2, 3, 3],
  #[2, 2, 3, 3, 3, 3],
  #[2, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

/-- The codes of `run_before`, in the order of `runBeforeLen`. -/
def runBeforeCode : Array (Array Nat) := #[
  #[1, 0],
  #[1, 1, 0],
  #[3, 2, 1, 0],
  #[3, 2, 1, 1, 0],
  #[3, 2, 3, 2, 1, 0],
  #[3, 0, 1, 3, 2, 5, 4],
  #[7, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- `coded_block_pattern` of each code number `me(v)` for an intra macroblock (`Intra_4x4`)
when `ChromaArrayType` is 0 or 3 (Table 9-4). -/
def cbpIntra : Array Nat := #[15, 0, 7, 11, 13, 14, 3, 5, 10, 12, 1, 2, 4, 8, 6, 9]

/-- `coded_block_pattern` of each code number for an inter macroblock when `ChromaArrayType` is
0 or 3 (Table 9-4). -/
def cbpInter : Array Nat := #[0, 1, 2, 4, 8, 3, 5, 10, 12, 15, 7, 11, 13, 14, 6, 9]

/-- The position in raster order (`4 * row + column`) of the coefficient at each index of the
zig-zag scan of a 4 × 4 block (Table 8-13, frame macroblocks). -/
def zigzag : Array Nat := #[0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15]

/-- The column, in samples, of the top-left sample of each 4 × 4 luma block of a macroblock, by
`luma4x4BlkIdx` (6.4.3: `x = InverseRasterScan(idx / 4, 8, 8, 16, 0) +
InverseRasterScan(idx % 4, 4, 4, 8, 0)`). -/
def blockX : Array Nat := #[0, 4, 0, 4, 8, 12, 8, 12, 0, 4, 0, 4, 8, 12, 8, 12]

/-- The row, in samples, of the top-left sample of each 4 × 4 luma block of a macroblock, by
`luma4x4BlkIdx` (6.4.3). -/
def blockY : Array Nat := #[0, 0, 4, 4, 0, 0, 4, 4, 8, 8, 12, 12, 8, 8, 12, 12]

end PILean.Video.H264
