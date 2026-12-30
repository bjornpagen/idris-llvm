-- case: 0	0\n	0\n3\n0\n3\n
-- case: 4	4\n	0\n3\n0\n3\n
module Main

-- A linear array's cell is read off its type's arguments by the position
-- each is the parameter of: `Writing` binds the element type before the
-- shape, the reverse of `LArray`'s order, so the cell `withArray [<3] x`
-- makes at `N 5` holds elements of index 5, never the shape's extent 3
-- (which `N 3` elements would be, and the module would not verify), and
-- at `N n`, a runtime `n`, elements of index `n`.

import Prelude
import Array
import Linear.Notation
import Data.Fin

data N : Nat -> Type where
  L : N n
  P : Fin n -> N n

leaves : Vector k (N n) -> Nat
leaves = foldr (\x, acc => case x of L => S acc; P _ => acc) 0

five : N 5 -> Nat
five x = leaves (unrestricted (withArray [<3] x (\arr => freeze arr)))

three : {n : Nat} -> N n -> Nat
three x = leaves (unrestricted (withArray [<3] x (\arr => freeze arr)))

main : IO ()
main = do
  line <- getLine
  let n = the Nat (cast line)
  printLn (five (P FZ))
  printLn (five L)
  printLn (three {n = S n} (P FZ))
  printLn (three {n} L)
