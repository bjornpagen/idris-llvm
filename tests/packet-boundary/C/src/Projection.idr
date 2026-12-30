-- SPDX-License-Identifier: 0BSD
module Projection

import DirectPair

%default total

projectSecond : Int -> Int
projectSecond x = snd (directPair x)

main : IO ()
main = traverse_ (printLn . projectSecond) [0, 1, 2, 42, -9]
