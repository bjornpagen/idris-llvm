-- case: a	a	[5, 0, 7, 2]\n
-- case: star	*	[6, 5, 0, 7]\n
-- A value used many times that a call's result, used once, is cast to: a
-- remainder's guard, inlined, uses it inside a match on its divisor, and
-- the loop's next step uses it after that match. The cast is made once,
-- where both uses see it, so the call's result is used once on every path.
module Main
import Prelude

gen : Int -> Int -> List Int -> List Int
gen s 0 acc = acc
gen s k acc = let s' = (s * 3877 + 29573) `mod` 139968
              in gen s' (k - 1) ((s' `mod` 8) :: acc)

-- the seed is the byte read
main : IO ()
main = do
  c <- getChar
  printLn (gen (cast (ord c)) 4 [])
