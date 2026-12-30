-- case: 0	0\n	4\n10\n
-- case: 1	1\n	6\n12\n
-- case: 100000	100000\n	200004\n200010\n
-- case: 3	3\n	10\n16\n
module Main

import Prelude

-- Res looks at two constructors of its argument: an Integer from two up,
-- a String below. count steps from zero to one to two, and then builds
-- its argument one constructor deeper at each call, below what Res looks
-- at, so every call from two up shares one instance: count has three,
-- however many rounds the input asks for. Each round adds one to the
-- Integer and one to m, so k rounds from r make r + 2k.

Res : Nat -> Type
Res (S (S _)) = Integer
Res _ = String

count : (n : Nat) -> Res n -> Int -> Integer
count Z s k = count (S Z) s k
count (S Z) s k = count (S (S Z)) (cast (length s)) k
count (S (S m)) r 0 = r + cast m
count (S (S m)) r k = count (S (S (S m))) (r + 1) (k - 1)

main : IO ()
main = do
  line <- getLine
  let k = the Int (cast line)
  printLn (count Z "four" k)
  printLn (count (S (S Z)) 10 k)
