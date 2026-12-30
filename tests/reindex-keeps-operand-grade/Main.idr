-- expect-stdout: 6\n0\n
module Main

import Prelude

-- A vector of words built at a length the program knows holds no
-- reference, and is held in place. `weigh` takes its length at run time,
-- so its signature states the vector's length as no term it can write,
-- and there the vector is in a cell. Each call casts the vector it gives
-- once from the one to the other. The cast keeps the vector's own grade
-- (the frontend states none), and building the cell is the dialect's
-- decision, made where it lays the two types out.
data Vec : Nat -> Type -> Type where
  Nil : Vec Z a
  (::) : a -> Vec n a -> Vec (S n) a

weigh : (n : Nat) -> (1 _ : Vec n Int) -> Int
weigh Z [] = 0
weigh (S k) (x :: xs) = x + weigh k xs

main : IO ()
main = do
  printLn (weigh 3 [1, 2, 3])
  printLn (weigh 0 [])
