-- case: 0	0	6\n9\n
-- case: 4	4	10\n9\n
module Main

-- A constructor's binder that only a closure field's type names: `MkBox`
-- holds a function giving a vector of a length `n` nothing else of the box
-- states, and `summed` reads that vector at whatever length it has. The
-- two boxes hold closures of two lengths, one family indexed by the
-- length, which the box's field holds at `n`.

import Prelude
import Data.Vect

data Box : Nat -> Type where
  MkBox : (Int -> Vect n Int) -> Box 0

summed : Box 0 -> Int
summed (MkBox f) = sum (f 3)

main : IO ()
main = do
  c <- getChar
  let k = the Int (cast (ord c - 48))
  printLn (summed (MkBox (\x => [x, x + k])))
  printLn (summed (MkBox (\x => replicate 3 x)))
