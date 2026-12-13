-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Integers

%default total

grow : Nat -> Integer -> Integer
grow Z x = x
grow (S k) x = grow k (x + x)

export
render : (power : Bits16) -> (start : Int64) -> (offset : Bits64) -> String
render power start offset = show (grow (cast power) (cast start) - cast offset)

export
count : (start : Bits64) -> Bits64
count start = case the Nat (cast start) of
  Z => 0
  S n => cast n
