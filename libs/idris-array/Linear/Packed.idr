-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Immutable byte input and first-class unboxed 24B zero-copy `ByteSlice`
||| (`buf + off + len` + erased bounds proof). The only constructor that copies
||| from Idris values allocates a private buffer. No caller can retain a
||| mutable reference or forge an out-of-bounds slice.
module Linear.Packed

import Data.Buffer
import Data.Bits
import Data.Nat
import Data.So

%default total

export
Packed : Type
Packed = Buffer

public export
data ReadError = ShortInput | BadEncoding

nonNegNat : Int -> Nat
nonNegNat x = if x < 0 then 0 else cast x

||| Erased proof that `[off, off + len)` fits within a buffer of `cap` bytes.
public export
data SliceBounds : (off, len : Int) -> (cap : Nat) -> Type where
  MkSliceBounds : (0 nonNegOff : So (off >= 0)) ->
                  (0 nonNegLen : So (len >= 0)) ->
                  (0 fits : LTE (nonNegNat off + nonNegNat len) cap) ->
                  SliceBounds off len cap

||| Unboxed 24-byte zero-copy byte slice (`buf: ptr`, `off: i64`, `len: i64`)
||| carrying an erased bounds proof against its backing buffer capacity.
||| Its constructor is private so slices can only be built or narrowed through
||| bounds-checked boundaries.
export
data ByteSlice : Type where
  MkByteSlice : (buf : Buffer) -> (off : Int) -> (len : Int) ->
                {0 cap : Nat} -> (0 bounds : SliceBounds off len cap) ->
                ByteSlice

||| Backwards-compatible alias: `Cursor` IS the 24B zero-copy `ByteSlice`.
public export
Cursor : Type
Cursor = ByteSlice

mkCheckedSlice : Buffer -> (off, len : Int) -> (0 cap : Nat) -> (capVal : Nat) -> Maybe ByteSlice
mkCheckedSlice buf off len _ capVal =
  case (choose (off >= 0), choose (len >= 0)) of
    (Left okOff, Left okLen) =>
      case isLTE (nonNegNat off + nonNegNat len) capVal of
        Yes fits => Just (MkByteSlice buf off len (MkSliceBounds okOff okLen fits))
        No _     => Nothing
    _ => Nothing

------------------------------------------------------------------------------
-- Slice Construction and Geometry
------------------------------------------------------------------------------

||| Wrap a `Buffer` as a full-extent zero-copy `ByteSlice`.
export
fromBuffer : Buffer -> IO ByteSlice
fromBuffer b = do
  sz <- rawSize b
  let len = if sz < 0 then 0 else sz
  case mkCheckedSlice b 0 len (nonNegNat len) (nonNegNat len) of
    Just s  => pure s
    Nothing => pure (MkByteSlice b 0 0 {cap = 0} (MkSliceBounds Oh Oh LTEZero))

||| View an immutable `Packed` input as a full-extent `ByteSlice`.
export
cursor : Packed -> ByteSlice
cursor b = unsafePerformIO (fromBuffer b)

export
sliceOffset : ByteSlice -> Int
sliceOffset (MkByteSlice _ off _ _) = off

export
sliceLen : ByteSlice -> Int
sliceLen (MkByteSlice _ _ len _) = len

export
isEmptySlice : ByteSlice -> Bool
isEmptySlice (MkByteSlice _ _ len _) = len <= 0

export
remaining : Cursor -> Int
remaining = sliceLen

export
position : Cursor -> Int
position = sliceOffset

||| Copy a list of bytes into a fresh private `Packed` buffer.
export
fromBytes : List Bits8 -> IO (Either ReadError Packed)
fromBytes bytes = do
  Just buf <- newBuffer (cast (length bytes)) | Nothing => pure (Left ShortInput)
  fill buf 0 bytes
  pure (Right buf)
  where
    fill : Buffer -> Int -> List Bits8 -> IO ()
    fill _ _ [] = pure ()
    fill b i (x :: xs) = do setBits8 b i x
                            fill b (i + 1) xs

------------------------------------------------------------------------------
-- Zero-Copy Sub-Slicing and Navigation
------------------------------------------------------------------------------

||| Zero-copy sub-slice `[relOff, relOff + subLen)` relative to `s`.
export
subSlice : ByteSlice -> (relOff, subLen : Int) -> Maybe ByteSlice
subSlice (MkByteSlice b off len {cap} _) relOff subLen =
  if relOff < 0 || subLen < 0 || relOff > len || subLen > len - relOff
    then Nothing
    else mkCheckedSlice b (off + relOff) subLen (nonNegNat off + nonNegNat len) (nonNegNat off + nonNegNat len)

||| Zero-copy prefix of at most `n` bytes (clamped to `[0, len]`).
export
takeSlice : Int -> ByteSlice -> ByteSlice
takeSlice n s@(MkByteSlice _ _ len _) =
  let k = if n <= 0 then 0 else if n >= len then len else n
  in case subSlice s 0 k of
       Just r  => r
       Nothing => s

||| Zero-copy suffix starting after `n` bytes (clamped to `[0, len]`).
export
dropSlice : Int -> ByteSlice -> ByteSlice
dropSlice n s@(MkByteSlice _ _ len _) =
  let k = if n <= 0 then 0 else if n >= len then len else n
  in case subSlice s k (len - k) of
       Just r  => r
       Nothing => s

||| Split a slice at relative offset `n` in O(1) with zero allocation.
export
splitAtSlice : Int -> ByteSlice -> Maybe (ByteSlice, ByteSlice)
splitAtSlice n s@(MkByteSlice _ _ len _) =
  if n < 0 || n > len then Nothing
  else do
    lo <- subSlice s 0 n
    hi <- subSlice s n (len - n)
    pure (lo, hi)

||| Seek to an absolute position within the same input, including its end.
export
seek : Int -> Cursor -> Either ReadError Cursor
seek i (MkByteSlice b pos left _) =
  let end = pos + left in
  if i < 0 || i > end then Left ShortInput
  else case mkCheckedSlice b i (end - i) (nonNegNat end) (nonNegNat end) of
         Just c  => Right c
         Nothing => Left ShortInput

next : Cursor -> Int -> Cursor
next s@(MkByteSlice _ _ len _) k = dropSlice k s

------------------------------------------------------------------------------
-- Direct Typed Reads and Byte Equality
------------------------------------------------------------------------------

||| Bounds-checked single byte read relative to `s`.
export
getByte : ByteSlice -> (i : Int) -> Maybe Bits8
getByte (MkByteSlice b off len _) i =
  if i < 0 || i >= len then Nothing else Just (unsafePerformIO (getBits8 b (off + i)))

||| Bounds-checked little-endian `Bits16` read relative to `s`.
export
readU16LE : ByteSlice -> (i : Int) -> Maybe Bits16
readU16LE (MkByteSlice b off len _) i =
  if i < 0 || len - i < 2 then Nothing else Just (unsafePerformIO (getBits16 b (off + i)))

||| Bounds-checked little-endian `Bits32` read relative to `s`.
export
readU32LE : ByteSlice -> (i : Int) -> Maybe Bits32
readU32LE (MkByteSlice b off len _) i =
  if i < 0 || len - i < 4 then Nothing else Just (unsafePerformIO (getBits32 b (off + i)))

||| Bounds-checked little-endian `Bits64` read relative to `s`.
export
readU64LE : ByteSlice -> (i : Int) -> Maybe Bits64
readU64LE (MkByteSlice b off len _) i =
  if i < 0 || len - i < 8 then Nothing else Just (unsafePerformIO (getBits64 b (off + i)))

||| Bounds-checked little-endian IEEE-754 `Double` read relative to `s`.
export
readF64LE : ByteSlice -> (i : Int) -> Maybe Double
readF64LE (MkByteSlice b off len _) i =
  if i < 0 || len - i < 8 then Nothing else Just (unsafePerformIO (getDouble b (off + i)))

eqLoop : Buffer -> Int -> Buffer -> Int -> (i : Int) -> (left : Nat) -> Bool
eqLoop _ _ _ _ _ Z = True
eqLoop a ao b bo i (S left) =
  let remBytes = left in
  if unsafePerformIO (getBits8 a (ao + i)) == unsafePerformIO (getBits8 b (bo + i))
    then eqLoop a ao b bo (i + 1) remBytes
    else False

eqWordLoop : Buffer -> Int -> Buffer -> Int -> (i : Int) -> (left : Nat) -> Bool
eqWordLoop _ _ _ _ _ Z = True
eqWordLoop a ao b bo i (S left) =
  if unsafePerformIO (getBits64 a (ao + i)) == unsafePerformIO (getBits64 b (bo + i))
    then eqWordLoop a ao b bo (i + 8) left
    else False

||| Zero-allocation bytewise equality between two `ByteSlice`s (64-bit word scan).
export
sliceEq : ByteSlice -> ByteSlice -> Bool
sliceEq (MkByteSlice a ao al _) (MkByteSlice b bo bl _) =
  if al /= bl then False
  else if al <= 0 then True
  else let words = divNatNZ (nonNegNat al) 8 ItIsSucc
           tailOff : Int = cast (words * 8)
           tailLen = minus (nonNegNat al) (words * 8)
       in eqWordLoop a ao b bo 0 words && eqLoop a ao b bo tailOff tailLen

export
byte : Cursor -> Either ReadError (Bits8, Cursor)
byte c@(MkByteSlice b off len _) =
  if len < 1 then Left ShortInput
  else Right (unsafePerformIO (getBits8 b off), next c 1)

export
little32 : Cursor -> Either ReadError (Bits32, Cursor)
little32 c@(MkByteSlice b off len _) =
  if len < 4 then Left ShortInput
  else Right (unsafePerformIO (getBits32 b off), next c 4)

-- The range of the first continuation excludes overlong sequences,
-- surrogates and code points above U+10FFFF. Check the bytes before
-- getString, which can replace a malformed sequence.
valid : Buffer -> Int -> Int -> Nat -> Bool
valid b i end Z = i == end
valid b i end (S fuel) =
  if i == end then True else
  let left = end - i in
  if left >= 4 && (unsafePerformIO (getBits32 b i) .&. 0x80808080) == 0
     then valid b (i + 4) end fuel
     else let x = at 0 in
       if x < 128 then valid b (i + 1) end fuel
       else if x < 194 then False
       else if x < 224 then left >= 2 && cont 1 && valid b (i + 2) end fuel
       else if x < 240 then left >= 3 && cont 1 && cont 2 &&
         (x /= 224 || at 1 >= 160) && (x /= 237 || at 1 < 160) && valid b (i + 3) end fuel
       else x < 245 && left >= 4 && cont 1 && cont 2 && cont 3 &&
         (x /= 240 || at 1 >= 144) && (x /= 244 || at 1 < 144) && valid b (i + 4) end fuel
  where
    at : Int -> Bits8
    at j = unsafePerformIO (getBits8 b (i + j))
    cont : Int -> Bool
    cont j = let x = at j in x >= 128 && x < 192

||| Indexing a document should not allocate a string for every field.
export
skipUtf8 : Bits32 -> Cursor -> Either ReadError Cursor
skipUtf8 size c@(MkByteSlice b off len _) =
  let n : Int = cast size in
  if n > len then Left ShortInput
  else if valid b off (off + n) (cast size)
    then Right (next c n)
    else Left BadEncoding

export
utf8 : Bits32 -> Cursor -> Either ReadError (String, Cursor)
utf8 size c@(MkByteSlice b off _ _) = do
  rest <- skipUtf8 size c
  let text = if size == 0 then "" else unsafePerformIO (getString b off (cast size))
  pure (text, rest)

||| Validate and decode an entire `ByteSlice` as UTF-8.
export
sliceToString : ByteSlice -> Either ReadError String
sliceToString (MkByteSlice b off len _) =
  if len == 0 then Right ""
  else if valid b off (off + len) (nonNegNat len)
    then Right (unsafePerformIO (getString b off len))
    else Left BadEncoding
