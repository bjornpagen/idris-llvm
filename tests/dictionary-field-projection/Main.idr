-- case: equal	3\n3\n	Int: 3 = 3\nString: "3" = "3"\n
-- case: leading-zero	3\n03\n	Int: 3 = 3\nString: "3" /= "03"\n
-- case: negative	-1\n-2\n	Int: -1 /= -2\nString: "-1" /= "-2"\n
-- case: unequal	3\n4\n	Int: 3 /= 4\nString: "3" /= "4"\n
module Main

import Prelude

-- A record of two dictionary fields and a runtime field, read by its
-- projections from a parameter: each dictionary field holds the one
-- implementation its construction sites give it at the record's type, so
-- reading it from a runtime record is that implementation, as a match on
-- the record would bind it, whether the read or the construction site is
-- translated first.

record Ops a where
  constructor MkOps
  eqOf : Eq a
  showOf : Show a
  tag : String

describe : Ops a -> a -> a -> String
describe d x y =
  tag d ++ ": " ++ show @{showOf d} x ++
  (if (==) @{eqOf d} x y then " = " else " /= ") ++ show @{showOf d} y

mkOps : Eq a => Show a => String -> Ops a
mkOps @{e} @{s} t = MkOps e s t

main : IO ()
main = do
  x <- getLine
  y <- getLine
  putStrLn (describe (mkOps "Int") (the Int (cast x)) (cast y))
  putStrLn (describe (mkOps "String") x y)
