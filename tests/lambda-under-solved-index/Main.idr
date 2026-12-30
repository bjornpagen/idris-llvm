-- expect-stdout: 13\n26\n9\n15\n163\n316\n
module Main

-- A lambda written in a case whose constructor solves the scrutinee's
-- index (`PairOp : Op 2` of `Op n`), capturing a value at the general
-- index (`xs : Vect n Int`) and reading it at the solved one (`sum2`
-- takes `Vect 2 Int`). The lambda escapes as the case's value, so it is
-- lifted to a function of its own, which stands in no such case: the
-- lifted function must take the capture at the solved index, never
-- reindex the general one to it inside its body.

import Prelude
import Data.Vect

data Op : Nat -> Type where
  PairOp : Op 2
  TripleOp : Op 3

sum2 : Vect 2 Int -> Int
sum2 [x, y] = x + y

sum3 : Vect 3 Int -> Int
sum3 [x, y, z] = x + y + z

choose : Op n -> Vect n Int -> (Int -> Int)
choose PairOp xs = \z => sum2 xs + z
choose TripleOp xs = \z => sum3 xs + z

-- The lambda's own parameter is typed at the solved index: its lifted
-- function takes `Vect 2 Int`, never a binder for the solved level
-- with the parameter read at it and cast inside.
chooseP : Op n -> (Vect n Int -> Int)
chooseP PairOp = \ys => sum2 ys
chooseP TripleOp = \ys => sum3 ys

sumV : Vect m Int -> Int
sumV = foldl (+) 0

-- A level no case solves (`m`) stands after the solved one (`n`): the
-- lifted function binds `m` alone, at the first level, and the closure
-- gives that binder this scope's second level.
chooseR : Op n -> Vect n Int -> Vect m Int -> (Vect m Int -> Int)
chooseR PairOp xs ys = \zs => sum2 xs + sumV ys + sumV zs
chooseR TripleOp xs ys = \zs => sum3 xs + sumV ys + sumV zs

main : IO ()
main = do
  printLn (choose PairOp [1, 2] 10)
  printLn (choose TripleOp [1, 2, 3] 20)
  printLn (chooseP PairOp [4, 5])
  printLn (chooseP TripleOp [4, 5, 6])
  printLn (chooseR PairOp [1, 2] (the (Vect 3 Int) [10, 20, 30]) [100, 0, 0])
  printLn (chooseR TripleOp [1, 2, 3] (the (Vect 1 Int) [10]) [300])
