-- SPDX-License-Identifier: 0BSD
module Main

import Witness

%default total

main : IO ()
main = traverse_ (\xs => putStrLn (trace xs (remember xs))) examples
