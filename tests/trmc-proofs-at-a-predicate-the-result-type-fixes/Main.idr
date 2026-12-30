-- case: empty		0\n
-- case: three	abc\n	3\n
module Main

-- A list of proofs built a cell a level, each cell's tail the self call's
-- value. The cell's field states an index the function's result type
-- leaves open as the module holds it (the Z of LTE Z), so the self call's
-- result is refined on its way into the field, and the clone that fills
-- each cell through a destination writes what the function gives refined
-- the same way.

import Prelude
import Data.List.Quantifiers
import Data.Nat

atLeastZero : (xs : List Nat) -> All (LTE Z) xs
atLeastZero [] = []
atLeastZero (x :: xs) = LTEZero :: atLeastZero xs

proofs : All p xs -> Nat
proofs [] = 0
proofs (_ :: ps) = S (proofs ps)

main : IO ()
main = do
  x <- getLine
  printLn (proofs (atLeastZero (map (cast . ord) (unpack x))))
