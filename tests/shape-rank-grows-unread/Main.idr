-- case: three	3\n	6\n
-- case: zero	0\n	6\n
module Main

import Prelude
import Array

-- Extents grown by one axis of length one at each of the rounds the input
-- asks for: the rank grows without bound, but nothing `grown` builds or
-- matches reads it, so its instances are not keyed by the rank and the
-- program compiles. The volume stays the one it starts at.

grown : Extents s -> Nat -> Nat
grown e Z = volume e
grown e (S k) = grown (e :< 1) k

main : IO ()
main = do
  line <- getLine
  printLn (grown [<2, 3] (cast line))
