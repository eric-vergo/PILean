/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude Opus 5.5 (Anthropic)
-/

/-!
# Bits of an H.264 stream: the writer

The bit writer of the H.264 encoder: fixed-length fields, the Exp-Golomb codes `ue(v)` and
`se(v)`, the trailing bits of a raw byte sequence payload, and the network abstraction layer
units that wrap a payload.

## Main definitions

* `Video.H264.BitWriter`: bits written from the most significant bit of each byte.
* `Video.H264.BitWriter.bits`, `ue`, `se`, `trailing`: the fields of the syntax.
* `Video.H264.ueBits`, `seBits`: the length of an Exp-Golomb code.
* `Video.H264.nalUnit`: a payload with its header byte and the emulation prevention bytes.

## References

* ITU-T H.264 (08/2021), 7.2 (the functions of the syntax), 7.3.1 (the NAL unit), 7.3.2.11
  (the trailing bits), 9.1 (Exp-Golomb codes).
-/

namespace PILean.Video.H264

/-- A bit writer. The bits fill each byte from its most significant bit. `acc` holds the last
`n` bits that do not fill a byte yet (`n < 8` between calls). A writer that is `counting` keeps
no bits: `n` counts them, so that the encoder can compare the sizes of choices. -/
structure BitWriter where
  /-- The bytes that are complete. -/
  out : ByteArray := ByteArray.emptyWithCapacity 1024
  /-- The bits that do not fill a byte yet, in the low `n` bits. -/
  acc : UInt64 := 0
  /-- The number of bits in `acc`; for a counting writer, the number of bits written. -/
  n : Nat := 0
  /-- True for a writer that only counts bits. -/
  counting : Bool := false

namespace BitWriter

/-- The writer with the low `len` bits of `v` after its bits, the most significant first;
`len` is at most 32. -/
@[inline] def bits32 (w : BitWriter) (v : Nat) (len : Nat) : BitWriter := Id.run do
  if w.counting then return { w with n := w.n + len }
  let mask : UInt64 := ((1 : UInt64) <<< len.toUInt64) - 1
  let mut acc := (w.acc <<< len.toUInt64) ||| (v.toUInt64 &&& mask)
  let mut n := w.n + len
  let mut out := w.out
  while n ≥ 8 do
    out := out.push (acc >>> (n - 8).toUInt64).toUInt8
    n := n - 8
  acc := acc &&& (((1 : UInt64) <<< n.toUInt64) - 1)
  return { out, acc, n, counting := false }

/-- The writer with the low `len` bits of `v` after its bits, the most significant first. -/
def bits (w : BitWriter) (v : Nat) (len : Nat) : BitWriter := Id.run do
  let mut w := w
  let mut left := len
  for _ in [0:len / 32 + 1] do
    if left > 32 then
      w := w.bits32 (v >>> (left - 32)) 32
      left := left - 32
  return w.bits32 v left

/-- The writer with one bit: 1 if `b`. -/
@[inline] def flag (w : BitWriter) (b : Bool) : BitWriter := w.bits32 (if b then 1 else 0) 1

/-- The writer with the unsigned Exp-Golomb code of `v` (`ue(v)`, 9.1): as many zeros as the
bits of `v + 1` after its first bit, then the bits of `v + 1`. -/
def ue (w : BitWriter) (v : Nat) : BitWriter :=
  let m := v + 1
  let k := Nat.log2 m
  (w.bits 0 k).bits m (k + 1)

/-- The code number of a signed value (`se(v)`, 9.1.1): `k > 0` is `2k - 1` and `k ≤ 0` is
`-2k`. -/
def seCode (v : Int) : Nat := if v > 0 then 2 * v.toNat - 1 else 2 * (-v).toNat

/-- The writer with the signed Exp-Golomb code of `v` (`se(v)`). -/
def se (w : BitWriter) (v : Int) : BitWriter := w.ue (seCode v)

/-- True when the bits written so far fill whole bytes. -/
def aligned (w : BitWriter) : Bool := w.n % 8 == 0

/-- The writer with zero bits up to the end of a byte. -/
def align (w : BitWriter) : BitWriter := if w.n % 8 == 0 then w else w.bits32 0 (8 - w.n % 8)

/-- The number of bits written. -/
def length (w : BitWriter) : Nat := 8 * w.out.size + w.n

/-- The bytes of a raw byte sequence payload: the bits, then the trailing bits (7.3.2.11): a 1
and zeros to the end of the byte. -/
def trailing (w : BitWriter) : ByteArray := ((w.bits32 1 1).align).out

end BitWriter

/-- The number of bits of the code `ue(v)` of `v`. -/
def ueBits (v : Nat) : Nat := 2 * Nat.log2 (v + 1) + 1

/-- The number of bits of the code `se(v)` of `v`. -/
def seBits (v : Int) : Nat := ueBits (BitWriter.seCode v)

/-- A NAL unit (7.3.1): the header byte (`forbidden_zero_bit` 0, `nal_ref_idc`,
`nal_unit_type`), then the payload with an emulation prevention byte 3 after each two zero bytes
that a byte of 0 to 3 follows, so that no start code appears inside the unit. -/
def nalUnit (refIdc kind : Nat) (rbsp : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (rbsp.size + rbsp.size / 64 + 8)
  out := out.push ((refIdc % 4) * 32 + kind % 32).toUInt8
  let mut zeros := 0
  for b in rbsp do
    if zeros ≥ 2 && b ≤ 3 then
      out := out.push 3
      zeros := 0
    out := out.push b
    zeros := if b == 0 then zeros + 1 else 0
  return out

end PILean.Video.H264
