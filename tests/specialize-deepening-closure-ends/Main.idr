-- case: 12	12\n	1\n
-- case: 3	3\n	1\n
module Main

import Prelude

-- go passes itself two closures: a fresh one, which counts, and a
-- top-level function, static data. Its parameter takes the weaker hold,
-- counted, which the static closure enters already. Each level's closure
-- holds the one before it, so a copy keyed by it asks for a copy keyed
-- one closure deeper; the copy of a copy at another hold asks it too, and
-- is judged against what the copy it was made from asked, so the
-- deepening stops and the program compiles. go id n is 1 for every n.
go : (Integer -> Integer) -> Nat -> Integer
go f Z = f 1
go f (S k) = go (\x => f x + 1) k + go negate k

main : IO ()
main = do
  line <- getLine
  printLn (go id (cast line))
