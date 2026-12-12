-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Signal

import Array

%default total

power : Vector n Int -> Int
power raw = foldlArray (+) 3 (mapArray (\x => x * x) raw)

main : IO ()
main = printLn (power (tabulate [<17] (\[<i] => cast (finToNat i))))
