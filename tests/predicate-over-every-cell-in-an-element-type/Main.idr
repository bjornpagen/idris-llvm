-- stdin:
-- expect-stdout: 0\n
module Main

-- Subset's predicate, a named definition over a listing of 2^64 cells,
-- only in the element type of a list a function takes: no subset is
-- built, and the predicate, a position that chooses nothing, is unfolded
-- by no reader of the call's type.

import Prelude
import Data.DPair
import Data.List.Elem
import Listed

0 Inside : Tag -> Type
Inside x = Elem x (doubled 64)

count : List (Subset Tag Inside) -> Nat
count xs = length xs

main : IO ()
main = printLn (count [])
