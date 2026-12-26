-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Immutable bytes behind a quantity-1 handle: a linear byte array frozen
||| in place (`LArray.withFrozen`), read while nothing writes it, and thawed
||| back in place when the handle is given back.
|||
||| A read of the handle orders with nothing: the bytes do not change while
||| the handle lives, so a read is a value of the handle and an offset, two
||| reads at one offset are one, and a read nothing uses is no read. Only
||| giving the handle back, which ends the bytes' immutable life, is ordered.
|||
||| A view of the bytes is a `Span`: two offsets, holding no reference, so a
||| frame may keep one past its last use. Every span carries the region of
||| the handle it was taken from, a type fresh for each `withFrozen`, so no
||| span leaves the continuation that holds the handle, and the buffer is
||| thawed only after every view of it has ended.
module Linear.Bytes

import Array
import Data.Bits
import Data.Buffer
import Data.Nat
import Linear.Notation
import System.File
import System.File.Buffer

%default total

------------------------------------------------------------------------------
-- The handle
------------------------------------------------------------------------------

||| A quantity-1 handle to `n` bytes that nothing writes while it lives, in
||| the region `r`: a linear byte array frozen in place, whose own extents
||| hold how many there are. A read gives the same handle back; the handle
||| itself is used once, and the one way to end it is to give it back to
||| the `withFrozen` that made it.
public export
Bytes : (0 r : Type) -> (0 n : Nat) -> Type
Bytes r n = Frozen r [<n] Bits8

||| The first `n` bytes of a buffer, read once from the world, so that what
||| parses them after is pure; thawed, they are the linear array
||| `withFrozen` freezes.
export
bufferBytes : Buffer -> (n : Nat) -> IO (Array [<n] Bits8)
bufferBytes buf n = tabulateIntIO n (getBits8 buf)

------------------------------------------------------------------------------
-- Immutable UTF-8 source bytes
------------------------------------------------------------------------------

||| Immutable source bytes paired with their read-only backing `Buffer`: pure
||| scanning reads `bytes` via `index1`, and UTF-8 slices materialize in
||| O(sliceLen) via `Data.Buffer.getString` without `List Char`.
public export
record SourceBytes where
  constructor MkSourceBytes
  len   : Nat
  bytes : Vector len Bits8
  buf   : Buffer

||| Convert a `String`'s UTF-8 bytes once into `SourceBytes`.
export
stringBytes : HasIO io => String -> io SourceBytes
stringBytes str = do
  let nInt = stringByteLength str
  let n : Nat = if nInt > 0 then cast nInt else 0
  buf <- case !(newBuffer nInt) of
           Just b  => do setString b 0 str; pure b
           Nothing => emptyBuffer
  arr <- liftIO (bufferBytes buf n)
  pure (MkSourceBytes n arr buf)

||| A short read can leave spare capacity beyond the vector's logical end.
export
sourceLenInt : SourceBytes -> Int
sourceLenInt sb = min (cast sb.len) (unsafePerformIO (rawSize sb.buf))

||| Materialize up to `len` bytes from `off`, stopping at the logical end.
export
sliceString : HasIO io => SourceBytes -> (off, len : Int) -> io String
sliceString sb off len =
  if len <= 0 || off < 0 then pure "" else
  let end = sourceLenInt sb in
  if off >= end then pure "" else getString sb.buf off (min len (end - off))

||| Pure view of a `String`'s UTF-8 bytes: allocates one private immutable
||| `Buffer` and `Vector`, never mutated after return.
export
utf8Bytes : String -> SourceBytes
utf8Bytes str = unsafePerformIO (stringBytes str)

||| Pure UTF-8 slice `[off, off + len)` from immutable `SourceBytes`.
export
sliceUtf8 : SourceBytes -> (off, len : Int) -> String
sliceUtf8 sb off len = unsafePerformIO (sliceString sb off len)

||| Immutable flat byte buffer loaded directly from disk with zero secondary
||| `Vector` copy. Supports O(1) machine-`Int` reads of bytes and LE scalars.
public export
record RawBytes where
  constructor MkRawBytes
  len : Int
  buf : Buffer

||| Byte length of `RawBytes` as a machine `Int`.
export
rawLen : RawBytes -> Int
rawLen rb = rb.len

||| View an existing `SourceBytes` as `RawBytes` in O(1) with zero copy.
export
sourceAsRaw : SourceBytes -> RawBytes
sourceAsRaw sb = MkRawBytes (sourceLenInt sb) sb.buf

||| Read a file directly into `RawBytes` in a single `readBufferData` syscall
||| with zero byte-by-byte copying.
export
fileRawBytes : HasIO io => String -> io (Either FileError RawBytes)
fileRawBytes path = do
  Right fh <- openFile path Read
    | Left err => pure (Left err)
  Right sz <- fileSize fh
    | Left err => do closeFile fh; pure (Left err)
  let cap = if sz > 0 then sz else 0
  Just buf <- newBuffer cap
    | Nothing => do closeFile fh; pure (Left FileReadError)
  res <- if cap == 0
           then pure {f = io} (Right {a = FileError} (the Int 0))
           else readBufferData {io} fh buf 0 cap
  closeFile fh
  case res of
    Left err => pure (Left err)
    Right got => pure (Right (MkRawBytes (if got > 0 then got else 0) buf))

||| Materialize exactly the bytes read into a vector after closing the file.
export
fileBytes : HasIO io => String -> io (Either FileError SourceBytes)
fileBytes path = do
  Right (MkRawBytes got buf) <- fileRawBytes path
    | Left err => pure (Left err)
  let n : Nat = cast got
  arr <- liftIO (bufferBytes buf n)
  pure (Right (MkSourceBytes n arr buf))

-- Pass the logical end separately so a single read needs no temporary view.
-- Integer tails retain the position of every byte, with zeros outside the input.
byteAt : Buffer -> (end, i : Int) -> Bits8
byteAt buf end i = if i >= 0 && i < end then unsafePerformIO (getBits8 buf i) else 0

u16At : Buffer -> (end, i : Int) -> Bits32
u16At buf end i =
  if i >= end then 0
  else if i >= 0 && end - i >= 2 then cast (unsafePerformIO (getBits16 buf i))
  else cast (byteAt buf end i) .|. (cast (byteAt buf end (i + 1)) `shiftL` 8)

u32At : Buffer -> (end, i : Int) -> Bits32
u32At buf end i =
  if i >= end then 0
  else if i >= 0 && end - i >= 4 then unsafePerformIO (getBits32 buf i)
  else u16At buf end i .|. (u16At buf end (i + 2) `shiftL` 16)

u64At : Buffer -> (end, i : Int) -> Bits64
u64At buf end i =
  if i >= end then 0
  else if i >= 0 && end - i >= 8 then unsafePerformIO (getBits64 buf i)
  else cast (u32At buf end i) .|. (cast (u32At buf end (i + 4)) `shiftL` 32)

f64At : Buffer -> (end, i : Int) -> Double
f64At buf end i =
  if i >= 0 && i < end && end - i >= 8 then unsafePerformIO (getDouble buf i) else 0.0

||| Direct byte read, returning zero outside the buffer.
export
bufByteAt : Buffer -> Int -> Bits8
bufByteAt buf i = byteAt buf (unsafePerformIO (rawSize buf)) i

||| Byte reads return zero outside the logical input.
export
readByteInt : SourceBytes -> Int -> Bits8
readByteInt sb i = byteAt sb.buf (sourceLenInt sb) i

export
rawByteAt : RawBytes -> Int -> Bits8
rawByteAt rb i = byteAt rb.buf rb.len i

||| Little-endian 16-bit read with zero extension.
export
readU16LEInt : SourceBytes -> Int -> Bits32
readU16LEInt sb i = u16At sb.buf (sourceLenInt sb) i

export
rawU16LE : RawBytes -> Int -> Bits32
rawU16LE rb i = u16At rb.buf rb.len i

||| Little-endian 32-bit read with zero extension.
export
readU32LEInt : SourceBytes -> Int -> Bits32
readU32LEInt sb i = u32At sb.buf (sourceLenInt sb) i

export
rawU32LE : RawBytes -> Int -> Bits32
rawU32LE rb i = u32At rb.buf rb.len i

||| Little-endian 64-bit read with zero extension.
export
readU64LEInt : SourceBytes -> Int -> Bits64
readU64LEInt sb i = u64At sb.buf (sourceLenInt sb) i

export
rawU64LE : RawBytes -> Int -> Bits64
rawU64LE rb i = u64At rb.buf rb.len i

||| A partial binary64 has no value and reads as 0.0.
export
readF64LEInt : SourceBytes -> Int -> Double
readF64LEInt sb i = f64At sb.buf (sourceLenInt sb) i

export
rawF64LE : RawBytes -> Int -> Double
rawF64LE rb i = f64At rb.buf rb.len i

writeBytesLoop : Buffer -> Vector n Bits8 -> (slot : Int) -> (i, left : Nat) -> (0 _ : i + left = n) -> IO ()
writeBytesLoop _ _ _ _ Z _ = pure ()
writeBytesLoop buf v slot i (S left) prf = do
  let 0 next = trans (plusSuccRightSucc i left) prf
  setBits8 buf slot (index1 v (natToFinLT i {prf = replace {p = LTE (S i)} next (lteAddRight (S i))}))
  writeBytesLoop buf v (slot + 1) (S i) left next

packBytesIO : Vector n Bits8 -> Extents [<n] -> IO String
packBytesIO v [<Z] = pure ""
packBytesIO v [<S m] = do
  let nInt : Int = cast (S m)
  Just buf <- newBuffer nInt
    | Nothing => pure ""
  writeBytesLoop buf v 0 0 (S m) Refl
  getString buf 0 nInt

||| Materialize a `Vector n Bits8` of well-formed UTF-8 bytes into a `String`
||| in one `Buffer` copy without `List Char`.
export
bytesToString : Vector n Bits8 -> String
bytesToString v = unsafePerformIO (packBytesIO v (shape v))

------------------------------------------------------------------------------
-- Views
------------------------------------------------------------------------------

||| A view of a handle's bytes, from `start` up to `end`, the half-open
||| range: two offsets and nothing they reach. The end is never before the
||| start, so an empty view is one whose ends are equal.
public export
record Span (0 r : Type) (0 n : Nat) where
  constructor MkSpan
  start : Nat
  end : Nat
  0 ordered : LTE start end
  0 within : LTE end n

||| The `k` bytes from `s`, onto `acc`, the last read first; the handle
||| given back.
collect : (1 _ : Bytes r n) -> (s, k : Nat) -> (0 _ : LTE (s + k) n) -> List Bits8 ->
          Res (List Bits8) (const (Bytes r n))
collect bytes s Z _ acc = acc # bytes
collect bytes s (S k) fits acc =
  let 0 last = replace {p = \m => LTE m n} (sym (plusSuccRightSucc s k)) fits in
  let b # bytes = Frozen.read1 bytes (natToFinLT (s + k) {prf = last}) in
  collect bytes s k (lteSuccLeft last) (b :: acc)

||| A span's bytes, copied out of the handle, for a value that must outlive
||| it; the handle given back.
export
copy : (1 _ : Bytes r n) -> Span r n -> Res (List Bits8) (const (Bytes r n))
copy bytes (MkSpan start end ordered within) =
  collect bytes start (minus end start)
    (replace {p = \m => LTE m n} (sym (trans (plusCommutative start (minus end start)) (plusMinusLte start end ordered))) within)
    []
