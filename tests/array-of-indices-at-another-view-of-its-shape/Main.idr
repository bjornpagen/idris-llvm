-- case: empty		(0, ([0, 0], []))\n
-- case: three	abc\n	(3, ([3, 0], []))\n
module Main

-- Arrays of positions built by a function that knows nothing of their
-- shape (`fromList`, whose element is any type) and read where the
-- positions are into a vector: at another view of their elements' index
-- (`firstPlace`'s array), and at another view of its extents only
-- (`toList`'s array, its length static where it is built from no
-- element). Each array holds the same elements at each view.

import Prelude
import Data.Fin
import Array

-- The place the first of an array of positions names.
firstPlace : Array [<S k] (Index [<n]) -> Nat
firstPlace arr = case arr !! [<FZ] of
  (_ :< i) => finToNat i

-- The places an array of positions names, read back as numbers.
places : (n : Nat) -> List (Index [<n]) -> List Nat
places n owners = map (\(_ :< i) => finToNat i) (toList (Array.fromList owners))

-- Both views of arrays of positions into a vector of `S k`.
both : (k : Nat) -> (Nat, List Nat, List Nat)
both k = (firstPlace (Array.fromList [the (Index [<S k]) [<last], [<FZ]]), places (S k) [[<last], [<FZ]], places (S k) [])

main : IO ()
main = do
  x <- getLine
  printLn (both (length x))
