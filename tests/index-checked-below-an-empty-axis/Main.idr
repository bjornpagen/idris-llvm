-- case: seven	7\n	none\nnone\n
-- case: two	2\n	none\n2\n
module Main

-- An index checked against an axis whose length is the constant 0 is
-- never found, and the case that would give one, `Just` of a `Fin 0`, is
-- one no run enters. Once the length is inlined it is still built, at a
-- constant binder, of a field whose type leaves its bound `?`: it fills its
-- slot, as every field does, and no type is compared at the binder's
-- constant, where no `Fin 0` exists to compare it with. The same index
-- checked below 3 is found where it is below it.
--
-- prop-programs found it as its kit's `locate Skip 0 i` (seeds 9, 24, 25,
-- 34, small-1 and small-2).

import Prelude
import Array
import Data.Fin

shown : Maybe (Fin n) -> String
shown Nothing = "none"
shown (Just p) = show (finToNat p)

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  let i : Nat = cast k
  putStrLn (shown (checkIndex 0 i))
  putStrLn (shown (checkIndex 3 i))
