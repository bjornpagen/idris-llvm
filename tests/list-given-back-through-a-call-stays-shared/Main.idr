-- case: 0	0\n	(0, 0)\n
-- case: 3	3\n	(9, 3)\n
module Main

-- The near miss of a result that claims what its body proves: a recursion
-- that is no tail call gives back the list it was given, which its caller
-- still reads after. Its body proves nothing of the list's sharing, so its
-- result claims nothing: the caller's map over what it gives back may not
-- rebuild those cells in place, and the list the caller holds is unchanged.

import Prelude
import Data.List
import Linear.Notation

-- The list as given, with the depth the recursion went to.
keep : List Int -> Nat -> Res Nat (const (List Int))
keep xs Z = Z # xs
keep xs (S j) = let k # ys = keep xs j in S k # ys

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

-- The depth plus the sum of the list given back, each element one more;
-- and the sum of the list the caller kept, which is its own.
compute : Nat -> (Int, Int)
compute n =
  let xs = replicate n (the Int 1)
      k # ys = keep xs n
  in (cast k + sum (map (+ 1) ys), sum xs)

main : IO ()
main = do
  n <- readInt
  printLn (compute (cast n))
