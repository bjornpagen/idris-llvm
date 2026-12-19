-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Native RFC 9861 KangarooTwelve (KT128, 32-byte XOF prefix) build-identity
||| hashing over borrowed byte slices and scoped incremental streams.
|||
||| All hashing operations in this module apply the TTC build-input customization
||| string `idris-llvm/ttc-input/v1` via `k12::CustomRefKt128::new_customized`.
||| For raw uncustomized KT128 (RFC 9861 test vectors) or arbitrary customization
||| strings, import `Hash.KT128.Raw`.
module Hash.KT128

import Data.Bits
import Data.Buffer
import Data.Fin
import Hash.KT128.Internal

%default total

------------------------------------------------------------------------------
-- Fixed-Width 32-Byte Digest (Exact Little-Endian Wire Representation)
------------------------------------------------------------------------------

||| Opaque 32-octet RFC 9861 KT128 digest stored as four exact little-endian
||| 64-bit words covering XOF output octets `[0..7]`, `[8..15]`, `[16..23]`,
||| and `[24..31]`.
export
data Digest : Type where
  MkDigest : (w0, w1, w2, w3 : Bits64) -> Digest

export
Eq Digest where
  MkDigest a0 a1 a2 a3 == MkDigest b0 b1 b2 b3 =
    a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3

export
Ord Digest where
  compare (MkDigest a0 a1 a2 a3) (MkDigest b0 b1 b2 b3) =
    case compare a0 b0 of
      EQ => case compare a1 b1 of
              EQ => case compare a2 b2 of
                      EQ => compare a3 b3
                      o  => o
              o  => o
      o  => o

export
digestBytes : Int
digestBytes = 32

||| Extract the four exact little-endian 64-bit words in XOF byte order.
export
toWordsLE : Digest -> (Bits64, Bits64, Bits64, Bits64)
toWordsLE (MkDigest w0 w1 w2 w3) = (w0, w1, w2, w3)

||| Reconstruct a digest from four exact little-endian 64-bit words.
export
fromWordsLE : Bits64 -> Bits64 -> Bits64 -> Bits64 -> Digest
fromWordsLE = MkDigest

||| Store the 32 digest octets in exact XOF byte order at `off`.
||| Returns `False` if `[off, off + 32)` falls outside `buf`.
export
writeDigest : HasIO io => Buffer -> (off : Int) -> Digest -> io Bool
writeDigest buf off (MkDigest w0 w1 w2 w3) = do
  cap <- rawSize buf
  if off >= 0 && off <= cap && Hash.KT128.digestBytes <= cap - off
    then do
      writeU64LE buf off w0
      writeU64LE buf (off + 8) w1
      writeU64LE buf (off + 16) w2
      writeU64LE buf (off + 24) w3
      pure True
    else pure False

||| Load 32 digest octets in exact XOF byte order from `off`.
||| Returns `Nothing` if `[off, off + 32)` falls outside `buf`.
export
readDigest : HasIO io => Buffer -> (off : Int) -> io (Maybe Digest)
readDigest buf off = do
  cap <- rawSize buf
  if off >= 0 && off <= cap && Hash.KT128.digestBytes <= cap - off
    then do
      w0 <- readU64LE buf off
      w1 <- readU64LE buf (off + 8)
      w2 <- readU64LE buf (off + 16)
      w3 <- readU64LE buf (off + 24)
      pure (Just (MkDigest w0 w1 w2 w3))
    else pure Nothing

hexDigit : Bits64 -> Char
hexDigit n =
  let d = n .&. 0xF in
  if d < 10 then chr (cast d + ord '0') else chr (cast d - 10 + ord 'a')

wordHexLE : Bits64 -> List Char -> List Char
wordHexLE w rest =
  let byteAt : Fin 64 -> List Char -> List Char
      byteAt sh acc =
        let b = shiftR w sh in
        hexDigit (shiftR b 4) :: hexDigit b :: acc
  in byteAt 0 (byteAt 8 (byteAt 16 (byteAt 24 (byteAt 32 (byteAt 40 (byteAt 48 (byteAt 56 rest)))))))

||| Render the 32 digest octets as 64 lowercase hexadecimal digits in XOF order.
||| Diagnostic fixtures only; avoid on hot paths.
export
toHex : Digest -> String
toHex (MkDigest w0 w1 w2 w3) =
  pack (wordHexLE w0 (wordHexLE w1 (wordHexLE w2 (wordHexLE w3 []))))

------------------------------------------------------------------------------
-- Validated Borrowed Byte Slices
------------------------------------------------------------------------------

||| A validated half-open byte range `[off, off + len)` inside a `Buffer`.
||| Constructing a `ByteSlice` checks `0 <= off <= cap` and `0 <= len <= cap - off`
||| without signed-integer overflow, excluding trailing sentinels or capacity.
export
data ByteSlice : Type where
  MkByteSlice : (buf : Buffer) -> (off : Int) -> (len : Int) -> ByteSlice

||| Validate and construct a borrowed byte range `[off, off + len)`.
export
slice : HasIO io => Buffer -> (off : Int) -> (len : Int) -> io (Maybe ByteSlice)
slice buf off len = do
  cap <- rawSize buf
  if off >= 0 && len >= 0 && off <= cap && len <= cap - off
    then pure (Just (MkByteSlice buf off len))
    else pure Nothing

||| Borrow the entire allocated capacity `[0, rawSize buf)` of `buf`.
export
wholeBuffer : HasIO io => Buffer -> io ByteSlice
wholeBuffer buf = do
  cap <- rawSize buf
  pure (MkByteSlice buf 0 cap)

export
sliceBuffer : ByteSlice -> Buffer
sliceBuffer (MkByteSlice buf _ _) = buf

export
sliceOffset : ByteSlice -> Int
sliceOffset (MkByteSlice _ off _) = off

export
sliceLength : ByteSlice -> Int
sliceLength (MkByteSlice _ _ len) = len

------------------------------------------------------------------------------
-- Scoped Incremental Hasher (Rank-2 Non-Escaping Owner)
------------------------------------------------------------------------------

||| Incremental KT128 streaming state bound to erased scope `s`.
||| A `Hasher s` cannot escape `withTtcInput`, is finalized at most once on normal
||| scope exit, and releases its storage automatically if the computation aborts.
export
data Hasher : (0 s : Type) -> Type where
  MkHasher : RawHasher s -> Hasher s

||| Feed a validated borrowed byte range into the stream without copying.
export
update : HasIO io => Hasher s -> ByteSlice -> io ()
update (MkHasher h) (MkByteSlice src off len) = updateBuf h src off len

||| Feed a single octet into the stream using the hasher's private scratch cell.
export
updateU8 : HasIO io => Hasher s -> Bits8 -> io ()
updateU8 (MkHasher h) = updateByte h

||| Feed a 32-bit unsigned word in exact little-endian byte order.
export
updateU32LE : HasIO io => Hasher s -> Bits32 -> io ()
updateU32LE (MkHasher h) = updateWord32LE h

||| Feed a 64-bit unsigned word in exact little-endian byte order.
export
updateU64LE : HasIO io => Hasher s -> Bits64 -> io ()
updateU64LE (MkHasher h) = updateWord64LE h

||| Exact ASCII customization string for TTC build-input identities (no NUL).
public export
ttcInputCustomization : String
ttcInputCustomization = "idris-llvm/ttc-input/v1"

||| Feed an ordered sequence of validated borrowed byte slices without copying.
export
updateSlices : HasIO io => Hasher s -> List ByteSlice -> io ()
updateSlices _ [] = pure ()
updateSlices h (x :: xs) = do
  update h x
  updateSlices h xs

||| Run a scoped incremental KT128 stream customized with `idris-llvm/ttc-input/v1`.
||| The `Hasher s` cannot escape `body`, finalizes once on normal exit, and
||| drops cleanly with zero leaks if `body` aborts early.
export
withTtcInput : HasIO io => ((0 s : Type) -> Hasher s -> io a) -> io (a, Digest)
withTtcInput body = do
  (res, w0, w1, w2, w3) <- withDomainWords DomainTtcInputV1 (\s, rh => body s (MkHasher rh))
  pure (res, MkDigest w0 w1 w2 w3)

||| Hash an ordered sequence of validated borrowed byte slices under the
||| `idris-llvm/ttc-input/v1` customization without concatenating or copying.
export
hashTtcSlices : HasIO io => List ByteSlice -> io Digest
hashTtcSlices xs = snd <$> withTtcInput (\_, h => updateSlices h xs)
