-- expect: escape hatch, line 7 of Data/Evil.idr
-- A totality assertion in a user module named like a module of base: it is
-- the user's escape hatch, not a trusted library's.
module Main

import Prelude
import Data.Evil

main : IO ()
main = do
  line <- getLine
  printLn (count (cast line))
