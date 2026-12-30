-- case: a	W	12\n
-- case: b	b	7\n
module Main

import Prelude

-- A string a conditional yields, each branch the concatenation of two
-- literals, is static data either way: the compiler computes each, and
-- the yield takes it as it stands where the conditional's counted string
-- is asked, with no op between. So choosing one acquires no memory, and
-- neither does reading its length, which no output takes apart. The
-- greeting counts down past 100 to be one function of its own, wherever
-- main's call goes.

greeting : Int -> String
greeting n =
  if n > 100
     then greeting (n - 1)
     else if n == 97 then "hello, " ++ "world" else "good" ++ "bye"

main : IO ()
main = do
  c <- getChar
  printLn (prim__strLength (greeting (cast (ord c) + 10)))
