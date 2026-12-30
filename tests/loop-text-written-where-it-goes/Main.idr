-- case: large	700000\n	4788897\n4088897\n5488895\n
-- case: small	5\n	[1,2,3,4,5,]\n<12345>\n[1, 2, 3, 4, 5]\n
module Main

-- A string a loop carries and only extends is built once, where it goes.
-- Contify makes each accumulator here a loop of main before idr-writers:
-- `go`, called once and from itself in tail position; `render`'s `loop`,
-- under a where; and the Prelude's show', show's own accumulator. Copied
-- at each step, each line of the n numbers costs about 3.5 * n^2 bytes,
-- some 1.7 * 10^12 at the n of the large case, which no run finishes
-- within its step limit; carried as a builder, each piece is written once,
-- into the line's own builder where the line is its piece. The count is
-- read, so no compile can fold the text away.

import Prelude

go : String -> List Int -> String
go acc [] = acc
go acc (x :: xs) = go (acc ++ show x ++ ",") xs

render : List Int -> String
render xs = "<" ++ loop "" xs ++ ">"
  where
    loop : String -> List Int -> String
    loop acc [] = acc
    loop acc (y :: ys) = loop (acc ++ show y) ys

main : IO ()
main = do
  line <- getLine
  let n = the Int (cast line)
      xs = [1 .. n]
  if n <= 10
     then do
       putStrLn ("[" ++ go "" xs ++ "]")
       putStrLn (render xs)
       putStrLn (show xs)
     else do
       printLn (length ("[" ++ go "" xs ++ "]"))
       printLn (length (render xs))
       printLn (length (show xs))
