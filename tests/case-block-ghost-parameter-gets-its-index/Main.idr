-- stdin: 3\n
-- expect-stdout: [7, 1, 1, 1]\n
module Main

-- A case block takes its function's whole environment and then its
-- scrutinee. Here the natural `n` is in that environment, and no case
-- reads it at run time: the block reads it only as an index, the length
-- of `xs`'s type and of the vector it returns. So a call of the block
-- passes no value for `n` but gives the block's ghost of it the caller's
-- `n`, which the types of what the block takes and returns read, never a
-- position no term fixes.

import Prelude
import Data.Vect

grow : (n : Nat) -> Vect n Int -> Int -> Vect (S n) Int
grow n xs k = case k of
  0 => 0 :: xs
  _ => k :: xs

main : IO ()
main = do
  line <- getLine
  let n = integerToNat (cast line)
  printLn (toList (grow n (replicate n 1) 7))
