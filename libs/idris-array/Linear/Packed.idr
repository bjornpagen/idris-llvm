-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Immutable input with a bounded cursor. The only constructor that copies
||| from Idris values allocates a private buffer. No caller can retain a
||| mutable reference or turn an arbitrary Buffer into a Packed value.
module Linear.Packed

import Data.Buffer
import Data.Bits

%default total

export
Packed : Type
Packed = Buffer

public export
data ReadError = ShortInput | BadEncoding

export
record Cursor where
  constructor At
  buf : Buffer
  offset : Int
  left : Int

export
remaining : Cursor -> Int
remaining = left

export
position : Cursor -> Int
position = offset

||| Seek to an absolute position in the same input, including its end.
export
seek : Int -> Cursor -> Either ReadError Cursor
seek i (At b pos left) =
  let end = pos + left in
  if i < 0 || i > end then Left ShortInput else Right (At b i (end - i))

export
cursor : Packed -> Cursor
cursor b = At b 0 (unsafePerformIO (rawSize b))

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

next : Cursor -> Int -> Cursor
next (At b i n) k = At b (i + k) (n - k)

export
byte : Cursor -> Either ReadError (Bits8, Cursor)
byte c = if c.left < 1 then Left ShortInput
            else Right (unsafePerformIO (getBits8 c.buf c.offset), next c 1)

export
little32 : Cursor -> Either ReadError (Bits32, Cursor)
little32 c = if c.left < 4 then Left ShortInput
               else Right (unsafePerformIO (getBits32 c.buf c.offset), next c 4)

-- The range of the first continuation excludes overlong sequences,
-- surrogates and code points above U+10FFFF. Check the bytes before
-- getString, which can replace a malformed sequence.
valid : Buffer -> Int -> Int -> Nat -> Bool
valid b i end Z = i == end
valid b i end (S fuel) =
  if i == end then True else
  let left = end - i in
  if left >= 4 && (unsafePerformIO (getBits32 b i) .&. 0x80808080) == 0
     then valid b (i+4) end fuel
     else let x = at 0 in
       if x < 128 then valid b (i+1) end fuel
       else if x < 194 then False
       else if x < 224 then left >= 2 && cont 1 && valid b (i+2) end fuel
       else if x < 240 then left >= 3 && cont 1 && cont 2 &&
         (x /= 224 || at 1 >= 160) && (x /= 237 || at 1 < 160) && valid b (i+3) end fuel
       else x < 245 && left >= 4 && cont 1 && cont 2 && cont 3 &&
         (x /= 240 || at 1 >= 144) && (x /= 244 || at 1 < 144) && valid b (i+4) end fuel
  where
    at : Int -> Bits8
    at j = unsafePerformIO (getBits8 b (i + j))
    cont : Int -> Bool
    cont j = let x = at j in x >= 128 && x < 192

||| Indexing a document should not allocate a string for every field.
export
skipUtf8 : Bits32 -> Cursor -> Either ReadError Cursor
skipUtf8 size c =
  let n : Int = cast size in
  if n > c.left then Left ShortInput
  else if valid c.buf c.offset (c.offset + n) (cast size)
    then Right (next c n)
    else Left BadEncoding

export
utf8 : Bits32 -> Cursor -> Either ReadError (String, Cursor)
utf8 size c = do
  rest <- skipUtf8 size c
  let text = if size == 0 then "" else unsafePerformIO (getString c.buf c.offset (cast size))
  pure (text, rest)
