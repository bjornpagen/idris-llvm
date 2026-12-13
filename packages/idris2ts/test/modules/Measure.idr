-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Measure

%default total

||| Signed and unsigned inputs have independent widths on the wire.
export
measure : Int8 -> Bits16 -> Bits32 -> Int -> Int
measure a b c d = cast a + cast b + cast c + d
