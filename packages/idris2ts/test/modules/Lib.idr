-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Lib
import Linear.Packed
%default total

||| Keep NUL and non-BMP scalars.
export
echo : String -> String
echo text = text

export
measure : Int8 -> Bits16 -> Bits32 -> Int -> Int
measure a b c d = cast a + cast b + cast c + d

export
tick : (counter : Bits64) -> Bits64
tick x = x + 1

export
back : (counter : Bits64) -> Either Bits32 Bits64
back 0 = Left 42
back x = Right (x - 1)

export
twice : (counter : Bits64) -> Bits64
twice x = tick (tick x)

export
label : (input : String) -> String
label x = x ++ "!"

export
firstWord : (bytes : Packed) -> Either String Bits32
firstWord bytes = case little32 (cursor bytes) of
  Left _ => Left "truncated"
  Right (value, _) => Right value
