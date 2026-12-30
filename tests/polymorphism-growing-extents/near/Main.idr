-- case: 0	0\n	2\n
-- case: 1	1\n	4\n
-- case: 3	3\n	16\n
module Main
import Prelude
import Array

-- The refused program with the rank kept: each round rebuilds the array at
-- the same extents, doubled, and the result is its sum.
deeper : Extents s -> Array s Int -> Nat -> Int
deeper e a Z = sum a
deeper e a (S k) = deeper e (tabulate e (\i => (a !! i) * 2)) k

main : IO ()
main = do
  line <- getLine
  printLn (deeper [<2] (tabulate [<2] (\_ => 1)) (cast line))
