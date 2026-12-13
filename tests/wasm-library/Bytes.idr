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
