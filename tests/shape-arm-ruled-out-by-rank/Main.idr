-- expect-stdout: 2\n0\n7\n
module Main

import Prelude
import Array

-- A function keyed by the rank of its shape matches on its extents: at
-- rank one the empty extents cannot be, so that arm does not exist in the
-- instance, though its code, typed at a scalar, would not fit a vector.
-- At rank zero the arm of the empty extents is the one that exists.

corner : Extents s -> Array s Int -> Int
corner [<] a = a !! [<]
corner (e :< Z) a = 0
corner (e :< S n) a = 1 + cast n

main : IO ()
main = do
  printLn (corner [<2] (tabulate [<2] (\_ => 7)))
  printLn (corner [<0] (tabulate [<0] (\_ => 7)))
  printLn (corner [<] (tabulate [<] (\_ => 7)))
