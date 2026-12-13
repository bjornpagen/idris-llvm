-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Counters

%default total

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
