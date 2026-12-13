/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/

/-!
# RGB and Y′CbCr of ITU-R BT.709

The conversion of 8-bit R′G′B′ samples to 8-bit Y′CbCr samples with the matrix of ITU-R BT.709,
and the inverse, in integer arithmetic. The H.264 writer stores Y′CbCr (`PILean.Video.H264`);
the conversion is the only step of the player copy that loses information.

## Main definitions

* `Video.H264.Range`: full range (0 to 255 for each component) or the limited range of
  ITU-R BT.709 (16 to 235 for Y′, 16 to 240 for Cb and Cr).
* `Video.H264.toYcc`: one pixel from R′G′B′ to Y′CbCr.
* `Video.H264.toRgb`: one pixel from Y′CbCr to R′G′B′, the documented inverse.
* `Video.H264.roundTripError`: the largest difference of a component after `toYcc` and `toRgb`.

## Implementation notes

The matrix has `K_R = 0.2126` and `K_B = 0.0722` (ITU-R BT.709-6, item 3.2):

* `Y′ = K_R R′ + (1 − K_R − K_B) G′ + K_B B′`,
* `Cb = (B′ − Y′) / (2 (1 − K_B))`, `Cr = (R′ − Y′) / (2 (1 − K_R))`.

Each coefficient is the exact rational value times `2 ^ 16`, rounded to the nearest whole number
(`fixed`); the green coefficient is the remainder of its row, so that a gray pixel has
`Cb = Cr = 128` exactly and white has `Y′ = 255` (full range) or `235` (limited range). The limited
range scales `Y′` by `219 / 255` and adds 16, and scales `Cb` and `Cr` by `224 / 255`. A component
is the sum of the products, plus `2 ^ 15`, divided by `2 ^ 16` with the quotient rounded down
(so to the nearest whole number, halves up), then clamped to 0..255.

The inverse uses the inverse matrix in the same way: coefficients times `2 ^ 16` rounded to the
nearest, the sum plus `2 ^ 15` divided by `2 ^ 16` rounded down, clamped to 0..255.

All arithmetic is on integers, so the result is the same on every machine.

## References

* ITU-R BT.709-6 (06/2015), part 2, items 3.2 to 3.5.
* ITU-T H.264 (08/2021), Table E-5 (`matrix_coefficients` 1) and E.2.1 (`video_full_range_flag`).
-/

namespace PILean.Video.H264

/-- The range of the Y′CbCr samples. -/
inductive Range where
  /-- 0 to 255 for each component (`video_full_range_flag` 1). -/
  | full
  /-- 16 to 235 for Y′ and 16 to 240 for Cb and Cr (`video_full_range_flag` 0). -/
  | limited
deriving BEq, Repr, Inhabited, DecidableEq

/-- `n / d` times `2 ^ 16`, rounded to the nearest whole number (halves up). -/
def fixed (n d : Nat) : Int := ((2 * n * 65536 + d) / (2 * d) : Nat)

/-- The forward coefficients of a range: for `Y′`, `Cb` and `Cr` in turn, the coefficients of
`R′`, `G′`, `B′`, then the offset times `2 ^ 16`. -/
def forwardMatrix : Range → Array Int
  | .full =>
    let yr := fixed 2126 10000
    let yb := fixed 722 10000
    let cbr := fixed 2126 18556
    let crb := fixed 722 15748
    #[yr, 65536 - yr - yb, yb, 0,
      -cbr, -(32768 - cbr), 32768, 128 * 65536,
      32768, -(32768 - crb), -crb, 128 * 65536]
  | .limited =>
    let yr := fixed (2126 * 219) (10000 * 255)
    let yb := fixed (722 * 219) (10000 * 255)
    let half := fixed 112 255
    let cbr := fixed (2126 * 224) (18556 * 255)
    let crb := fixed (722 * 224) (15748 * 255)
    #[yr, fixed 219 255 - yr - yb, yb, 16 * 65536,
      -cbr, -(half - cbr), half, 128 * 65536,
      half, -(half - crb), -crb, 128 * 65536]

/-- The inverse coefficients of a range: the factor of `Y′ − y0`, then of `Cr − 128` in `R′`, of
`Cb − 128` and `Cr − 128` in `G′` (to subtract), and of `Cb − 128` in `B′`. -/
def inverseMatrix : Range → Array Int
  | .full =>
    #[65536, fixed 15748 10000, fixed (722 * 18556) (7152 * 10000),
      fixed (2126 * 15748) (7152 * 10000), fixed 18556 10000]
  | .limited =>
    #[fixed 255 219, fixed (15748 * 255) (10000 * 224),
      fixed (722 * 18556 * 255) (7152 * 10000 * 224),
      fixed (2126 * 15748 * 255) (7152 * 10000 * 224), fixed (18556 * 255) (10000 * 224)]

/-- A sum of products in units of `2 ^ -16`, rounded to the nearest whole number and clamped to
0..255. -/
@[inline] def toByte (s : Int) : UInt8 :=
  let v := (s + 32768) / 65536
  if v < 0 then 0 else if v > 255 then 255 else v.toNat.toUInt8

/-- The Y′CbCr samples of one R′G′B′ pixel. -/
def toYcc (m : Array Int) (r g b : UInt8) : UInt8 × UInt8 × UInt8 :=
  let (r, g, b) : Int × Int × Int := (r.toNat, g.toNat, b.toNat)
  let row := fun (i : Nat) => m[i]! * r + m[i + 1]! * g + m[i + 2]! * b + m[i + 3]!
  (toByte (row 0), toByte (row 4), toByte (row 8))

/-- The R′G′B′ samples of one Y′CbCr pixel, by the documented inverse of `range`. -/
def toRgb (range : Range) (m : Array Int) (y cb cr : UInt8) : UInt8 × UInt8 × UInt8 :=
  let y0 : Int := if range == .full then 0 else 16
  let yy := m[0]! * ((y.toNat : Int) - y0)
  let u : Int := (cb.toNat : Int) - 128
  let v : Int := (cr.toNat : Int) - 128
  (toByte (yy + m[1]! * v), toByte (yy - m[2]! * u - m[3]! * v), toByte (yy + m[4]! * u))

/-- The largest difference of one component between each R′G′B′ pixel with red `r` from
`rs` and the pixel after `toYcc` and `toRgb`, over all green and blue values. -/
def roundTripError (range : Range) (rs : List Nat) : Nat := Id.run do
  let fw := forwardMatrix range
  let iv := inverseMatrix range
  let mut worst := 0
  for r in rs do
    for g in [0:256] do
      for b in [0:256] do
        let (y, cb, cr) := toYcc fw r.toUInt8 g.toUInt8 b.toUInt8
        let (r', g', b') := toRgb range iv y cb cr
        let dist := fun (a c : Nat) => if a ≥ c then a - c else c - a
        let d := max (max (dist r r'.toNat) (dist g g'.toNat)) (dist b b'.toNat)
        if d > worst then worst := d
  return worst

end PILean.Video.H264
