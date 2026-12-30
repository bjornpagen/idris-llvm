-- case: 0	0\n	1\n
-- case: 4	4\n	15\n
module Main

-- An array as a type's index: `Below xs` is indexed by the vector `xs`
-- itself, through a field whose type reads it (`volume (shape xs)`), so
-- `after`'s type keeps `xs` as an erased value and each call passes the
-- array's own term as a ghost, while `measured` also reads each array at
-- run time. The ghost names the array as a value, which it stops being
-- once the program's arrays are buffers, and the program compiles and
-- runs as written. `after` calls itself and is called twice, so it stays a
-- function whose calls pass the ghost.

import Prelude
import Array
import Data.Fin

data Below : Vector n Nat -> Type where
  MkBelow : Fin (S (volume (shape xs))) -> Below xs

below : (xs : Vector n Nat) -> Below xs
below xs = MkBelow FZ

after : Nat -> Below xs -> Nat
after Z (MkBelow i) = finToNat i
after (S k) w = S (after k w)

measured : Nat -> Nat
measured n =
  let xs = tabulate [<n] (\[<i] => finToNat i)
      ys = tabulate [<1] (\_ => n)
  in after n (below xs) + sum xs + after 1 (below ys) + sum ys

main : IO ()
main = do
  line <- getLine
  printLn (measured (cast line))
