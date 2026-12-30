-- stdin:
-- expect-stdout: 1\n
module Main

-- Subset's predicate, a named definition over a listing of 2^64 cells,
-- in the type a function returns and the one another takes: the subset is
-- built in one and taken apart in the other, and the predicate, a position
-- that chooses nothing, is unfolded by no reader of either signature.

import Prelude
import Data.DPair
import Data.List.Elem
import Listed

0 Inside : Tag -> Type
Inside x = Elem x (doubled 64)

mk : Tag -> Subset Tag Inside
mk x = Element x (complete x)

one : Subset Tag Inside -> Nat
one (Element _ _) = 1

main : IO ()
main = printLn (one (mk Tagged))
