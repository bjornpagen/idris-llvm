-- expect-stdout: 3\n6\n4\n5\n
module Main

-- A function's instances are told apart exactly where their types are. At
-- vectors of two lengths, an index the instance's types hold, `pass` has
-- two instances, each typed at its own length: were they one, the call at
-- the other length would not fit its parameter, and the module would not
-- verify. At subsets of two predicates, which only an erased proof's type
-- names and no type holds, the two are one instance, typed alike.

import Prelude
import Data.Vect
import Data.DPair

pass : a -> a
pass x = x

main : IO ()
main = do
  printLn (sum (pass (the (Vect 2 Int) [1, 2])))
  printLn (sum (pass (the (Vect 3 Int) [1, 2, 3])))
  printLn (fst (pass (the (Subset Nat (\n => n = 4)) (Element 4 Refl))))
  printLn (fst (pass (the (Subset Nat (\n => n = 5)) (Element 5 Refl))))
