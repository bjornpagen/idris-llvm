-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bytes

import Linear.Packed

%default total

export
sample : (bytes : Packed) -> Either Bits32 String
sample bytes =
  case little32 (cursor bytes) of
    Left _ => Left 1
    Right (n, rest) => case utf8 n rest of
      Left BadEncoding => Left 2
      Left ShortInput => Left 3
      Right (s, end) => if remaining end == 0 then Right s else Left 4

export
echo : (bytes : Packed) -> Packed
echo bytes = bytes

-- The shorter string is read again after the longer one's last use, so
-- each round drops its two strings in the reverse of the order it made them.
export
settle : (text : String) -> Bits32
settle text = go 1000000 0
  where
    go : Nat -> Bits32 -> Bits32
    go Z n = n
    go (S k) n =
      let a = text ++ (if n > 1000 then "x" else "y")
          extra = if a ++ "z" == a then 0 else cast (length a)
      in go k (n + extra)
