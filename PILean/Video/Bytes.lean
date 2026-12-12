/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Png

/-!
# Bytes of QuickTime files

The numbers and atoms that the video writer and readers share. This module is internal to
`PILean.Video`: its names are in the namespace `PILean.Video.Bytes`, and other code does not need
them.

## Main definitions

* `Video.Bytes.be16`, `be32`, `be64`, `getBe16`, `getBe64`: numbers with the most significant
  byte first.
* `Video.Bytes.atom`, `fullAtom`, `counted`, `table`, `unitMatrix`: the parts of an atom.
-/

namespace PILean.Video.Bytes

/-- Two bytes, most significant first. -/
def be16 (n : Nat) : ByteArray :=
  ((ByteArray.emptyWithCapacity 2).push (n >>> 8).toUInt8).push n.toUInt8

/-- Four bytes, most significant first. -/
def be32 (n : Nat) : ByteArray := Png.be32 n.toUInt32

/-- Eight bytes, most significant first. -/
def be64 (n : Nat) : ByteArray := be32 (n >>> 32) ++ be32 n

/-- The 16-bit number at `i`, most significant byte first. -/
def getBe16 (d : ByteArray) (i : Nat) : Nat :=
  (Png.byteAt d i).toNat * 256 + (Png.byteAt d (i + 1)).toNat

/-- The 64-bit number at `i`, most significant byte first. -/
def getBe64 (b : ByteArray) (i : Nat) : Nat := Png.getBe32 b i * 2 ^ 32 + Png.getBe32 b (i + 4)

/-- An atom: its size, its type of four characters, and its body. -/
def atom (kind : String) (body : ByteArray) : ByteArray :=
  be32 (body.size + 8) ++ kind.toUTF8 ++ body

/-- An atom whose body starts with a version of 0 and 24 bits of flags. -/
def fullAtom (kind : String) (flags : Nat) (body : ByteArray) : ByteArray :=
  atom kind (be32 flags ++ body)

/-- A counted string: one byte with the length, then the characters, filled with zero bytes to
`size` bytes. A string that is too long is cut. -/
def counted (s : String) (size : Nat) : ByteArray :=
  let t := s.toUTF8.extract 0 (size - 1)
  (ByteArray.empty.push t.size.toUInt8 ++ t) ++ Png.filledBytes (size - 1 - t.size)

/-- The matrix of a movie or a track that changes nothing: nine fixed-point numbers. -/
def unitMatrix : ByteArray :=
  be32 0x10000 ++ Png.filledBytes 12 ++ be32 0x10000 ++ Png.filledBytes 12 ++ be32 0x40000000

/-- A table of 32-bit numbers (or of 64-bit numbers when `wide`): their count, then the
numbers. -/
def table (xs : Array Nat) (wide : Bool := false) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 + xs.size * (if wide then 8 else 4))
  out := out ++ be32 xs.size
  for x in xs do
    if wide then out := out ++ be32 (x >>> 32)
    out := (((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push
      x.toUInt8
  return out

end PILean.Video.Bytes
