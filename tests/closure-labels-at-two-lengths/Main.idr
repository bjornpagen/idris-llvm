-- case: 0	0	6\n9\n
-- case: 4	4	10\n21\n
module Main

-- A closure family indexed by a length its closures state: `MkBox` holds a
-- function giving a vector of the length its box is indexed by, and the
-- two boxes hold closures of lengths 2 and 3, one family of two labels,
-- each built at its own length. `summed`, called at each length, applies
-- the box's closure at whatever index the box's field holds it.

import Prelude
import Data.Vect

data Box : Nat -> Type where
  MkBox : (Int -> Vect n Int) -> Box n

summed : Box n -> Int
summed (MkBox f) = sum (f 3)

main : IO ()
main = do
  c <- getChar
  let k = the Int (cast (ord c - 48))
  printLn (summed (MkBox (\x => [x, x + k])))
  printLn (summed (MkBox (\x => replicate 3 (x + k))))
