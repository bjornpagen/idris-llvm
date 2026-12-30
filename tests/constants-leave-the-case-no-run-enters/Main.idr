-- case: seven	7\n	70,71,72,73,74,75,76,77\n8\n\n0\n
-- case: two	2\n	20,21,22\n3\n\n0\n
-- case: zero	0\n	0\n1\n\n0\n
module Main

-- `seeded k n` is `range {len = n}` mapped, once at a length the input
-- gives and once at 0. Where the call at 0 is inlined, idr-constants'
-- solve proves the length 0, so `range`'s match on it takes its zero case
-- and no run enters the successor's case, whose cons takes the length as
-- the bound of its `Fin` head: given that constant there, the cons would
-- hold a `Fin 0`, which no value is. A case no run enters goes before any
-- constant is given, so each vector prints, then its length.
--
-- prop-programs found it: the optimized compile of a seed's union refused
-- the cons at its field's type.

import Prelude
import Data.Vect
import Data.String

seeded : Int -> (n : Nat) -> Vect n Int
seeded k n = map (\j => k * 10 + cast (finToNat j)) (range {len = n})

chain : {n : Nat} -> Vect n Int -> List String
chain s0 = [joinBy "," (map show (toList s0)), show n]

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  traverse_ putStrLn (chain (seeded k (cast {to = Nat} k + 1)))
  traverse_ putStrLn (chain (seeded k 0))
