-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bytes

import Linear.Packed

%default total

export
firstWord : (bytes : Packed) -> Either String Bits32
firstWord bytes = case little32 (cursor bytes) of
  Left _ => Left "truncated"
  Right (value, _) => Right value
