-- case: first-arm	a	3\nafter\n
-- case: other-arm	b	7\nafter\n
module Main

-- A call whose one use is the dispatch on the closure it gives back, where
-- the dispatch's region goes on by a jump to a join point of the function
-- around it: each arm of the case applies `adder n` to its second
-- argument, and what follows the case, the output of "after", is the join
-- point both arms jump to. Raising moves a consumer into a copy of its
-- callee, another function, and a join point is reached only from its own
-- function, so this consumer is never raised: the call stays a call, the
-- jump stays where its join point is, and no call is given the join
-- point's token. The character on stdin chooses the arm: `a` writes 1 + 2,
-- any other 3 + 4, and both then write "after".

import Prelude

adder : Int -> Int -> IO ()
adder a = \b => putStrLn (prim__cast_IntString (prim__add_Int a b))

main : IO ()
main = do
  c <- getChar
  case c of
    'a' => adder 1 2
    _ => adder 3 4
  putStrLn "after"
