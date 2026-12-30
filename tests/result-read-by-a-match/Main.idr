-- case: 0	0	even\nodd\n
-- case: 3	3	odd\neven\n
module Main

-- A result read where a match decides on it, though no case reads what the
-- match binds: `even`'s Bool reaches `main` only as what a case matches on,
-- the case run is all it is used for, and it is still read, so `even` still
-- returns it and nothing stands in for it. `even` and `odd` recurse, so
-- each stays a function `main` calls. The digit read at run time decides
-- the parity, so no compile-time fold can stand in for the calls either.

import Prelude

mutual
  even : Nat -> Bool
  even Z = True
  even (S k) = odd k

  odd : Nat -> Bool
  odd Z = False
  odd (S k) = even k

name : Bool -> String
name b = case b of
  True => "even"
  False => "odd"

main : IO ()
main = do
  c <- getChar
  let n = the Nat (cast (the Int (cast (ord c) - 48)))
  putStrLn (case even n of { True => "even"; False => "odd" })
  putStrLn (name (even (S n)))
