-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Audio

import Array
import Array.Core

%default total

energy : Vector n Int -> Int
energy input = foldlArray (+) 0 (mapArray (\x => x * x) input)

main : IO ()
main = do
  sample <- getLine
  let n = length sample
      ramp = tabulate [<n] (\idx => the Int (cast (finToNat (toFin1 idx))) - 5)
  printLn (energy ramp)
