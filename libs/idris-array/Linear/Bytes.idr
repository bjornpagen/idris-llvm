-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Immutable bytes behind a quantity-1 handle (`Bytes r n`), `SourceBytes`, and `RawBytes`.
module Linear.Bytes

import Array
import Data.Bits
import Data.Buffer
import Data.Nat
import Data.Singleton
import Linear.Notation
import System.File
import System.File.Buffer

%default total

public export Bytes : (0 r : Type) -> (0 n : Nat) -> Type; Bytes r n = Frozen r [<n] Bits8

export bufferBytes : Buffer -> (n : Nat) -> IO (Array [<n] Bits8)
bufferBytes buf n = tabulateIntIO n (getBits8 buf)

public export
record SourceBytes where
  constructor MkSourceBytes
  len : Nat
  bytes : Vector len Bits8
  buf : Buffer
public export
record RawBytes where
  constructor MkRawBytes
  len : Int
  buf : Buffer

export stringBytes : HasIO io => String -> io SourceBytes
stringBytes str = do
  let nInt = stringByteLength str; n : Nat = if nInt > 0 then cast nInt else 0
  buf <- maybe emptyBuffer (\b => setString b 0 str $> b) !(newBuffer nInt)
  pure (MkSourceBytes n !(liftIO (bufferBytes buf n)) buf)

export sourceLenInt : SourceBytes -> Int; sourceLenInt sb = min (cast sb.len) (unsafePerformIO (rawSize sb.buf))
export rawLen : RawBytes -> Int; rawLen = (.len)
export sourceAsRaw : SourceBytes -> RawBytes; sourceAsRaw sb = MkRawBytes (sourceLenInt sb) sb.buf

export sliceString : HasIO io => SourceBytes -> (off, len : Int) -> io String
sliceString sb off len =
  let end = sourceLenInt sb in
  if len <= 0 || off < 0 || off >= end then pure "" else getString sb.buf off (min len (end - off))

export utf8Bytes : String -> SourceBytes; utf8Bytes = unsafePerformIO . stringBytes
export sliceUtf8 : SourceBytes -> (off, len : Int) -> String; sliceUtf8 sb off len = unsafePerformIO (sliceString sb off len)

export fileRawBytes : HasIO io => String -> io (Either FileError RawBytes)
fileRawBytes path = openFile path Read >>= either (pure . Left) (\fh => do
  Right sz <- fileSize fh | Left err => closeFile fh $> Left err
  let cap = max 0 sz
  Just buf <- newBuffer cap | Nothing => closeFile fh $> Left FileReadError
  res <- if cap == 0 then pure {f = io} (Right {a = FileError} (the Int 0)) else readBufferData {io} fh buf 0 cap
  closeFile fh
  pure (map (\got => MkRawBytes (max 0 got) buf) res))

export fileBytes : HasIO io => String -> io (Either FileError SourceBytes)
fileBytes path = fileRawBytes path >>= either (pure . Left) (\(MkRawBytes got buf) =>
  let n : Nat = cast got in Right . (\arr => MkSourceBytes n arr buf) <$> liftIO (bufferBytes buf n))

byteAt : Buffer -> (end, i : Int) -> Bits8
byteAt buf end i = if i >= 0 && i < end then unsafePerformIO (getBits8 buf i) else 0

u16At : Buffer -> (end, i : Int) -> Bits32
u16At buf end i = if i >= end then 0 else if i >= 0 && end - i >= 2 then cast (unsafePerformIO (getBits16 buf i))
  else cast (byteAt buf end i) .|. (cast (byteAt buf end (i + 1)) `shiftL` 8)

u32At : Buffer -> (end, i : Int) -> Bits32
u32At buf end i = if i >= end then 0 else if i >= 0 && end - i >= 4 then unsafePerformIO (getBits32 buf i)
  else u16At buf end i .|. (u16At buf end (i + 2) `shiftL` 16)

u64At : Buffer -> (end, i : Int) -> Bits64
u64At buf end i = if i >= end then 0 else if i >= 0 && end - i >= 8 then unsafePerformIO (getBits64 buf i)
  else cast (u32At buf end i) .|. (cast (u32At buf end (i + 4)) `shiftL` 32)

f64At : Buffer -> (end, i : Int) -> Double
f64At buf end i = if i >= 0 && i < end && end - i >= 8 then unsafePerformIO (getDouble buf i) else 0.0

export bufByteAt : Buffer -> Int -> Bits8; bufByteAt buf = byteAt buf (unsafePerformIO (rawSize buf))
export rawByteAt : RawBytes -> Int -> Bits8; rawByteAt rb = byteAt rb.buf rb.len
export rawU16LE : RawBytes -> Int -> Bits32; rawU16LE rb = u16At rb.buf rb.len
export rawU32LE : RawBytes -> Int -> Bits32; rawU32LE rb = u32At rb.buf rb.len
export rawU64LE : RawBytes -> Int -> Bits64; rawU64LE rb = u64At rb.buf rb.len
export rawF64LE : RawBytes -> Int -> Double; rawF64LE rb = f64At rb.buf rb.len
export readByteInt : SourceBytes -> Int -> Bits8; readByteInt = rawByteAt . sourceAsRaw
export readU16LEInt : SourceBytes -> Int -> Bits32; readU16LEInt = rawU16LE . sourceAsRaw
export readU32LEInt : SourceBytes -> Int -> Bits32; readU32LEInt = rawU32LE . sourceAsRaw
export readU64LEInt : SourceBytes -> Int -> Bits64; readU64LEInt = rawU64LE . sourceAsRaw
export readF64LEInt : SourceBytes -> Int -> Double; readF64LEInt = rawF64LE . sourceAsRaw

export
bytesToString : {n : Nat} -> Vector n Bits8 -> String
bytesToString v = unsafePerformIO (packBytes (shape v) v)
  where
    loop : {k : Nat} -> Buffer -> Vector k Bits8 -> (slot : Int) -> (i, left : Nat) -> (0 _ : i + left = k) -> IO ()
    loop _ _ _ _ Z _ = pure ()
    loop buf xs slot i (S left) prf =
      let 0 next = trans (plusSuccRightSucc i left) prf in
      setBits8 buf slot (index1 xs (natToFinLT i {prf = replace {p = LTE (S i)} next (lteAddRight (S i))})) *> loop buf xs (slot + 1) (S i) left next
    packBytes : {k : Nat} -> Extents [<k] -> Vector k Bits8 -> IO String
    packBytes ex xs = case extLenS ex of
      Val Z => pure ""
      Val (S m) => let nInt : Int = cast (S m) in
        newBuffer nInt >>= maybe (pure "") (\b => loop b xs 0 0 (S m) Refl *> getString b 0 nInt)

public export
record Span (0 r : Type) (0 n : Nat) where
  constructor MkSpan
  start, end : Nat
  0 ordered : LTE start end
  0 within  : LTE end n

collect : (1 _ : Bytes r n) -> (s, k : Nat) -> (0 _ : LTE (s + k) n) -> List Bits8 -> Res (List Bits8) (const (Bytes r n))
collect bytes s Z _ acc = acc # bytes
collect bytes s (S k) fits acc =
  let 0 last = replace {p = \m => LTE m n} (sym (plusSuccRightSucc s k)) fits
      b # bytes = Frozen.read1 bytes (natToFinLT (s + k) {prf = last})
  in collect bytes s k (lteSuccLeft last) (b :: acc)

export
copy : (1 _ : Bytes r n) -> Span r n -> Res (List Bits8) (const (Bytes r n))
copy bytes (MkSpan start end ordered within) =
  collect bytes start (minus end start)
    (replace {p = \m => LTE m n} (sym (trans (plusCommutative start (minus end start)) (plusMinusLte start end ordered))) within) []
