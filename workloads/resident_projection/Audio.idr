-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Audio

import Array

%default total

energy : Vector n Int -> Int
energy input = foldlArray (+) 0 (mapArray (\x => x * x) input)

main : IO ()
main = do
  sample <- getLine
  let n = length sample
      ramp = tabulate [<n] (\[<i] => the Int (cast (finToNat i)) - 5)
  printLn (energy ramp)
