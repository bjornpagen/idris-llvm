-- case: 0	0	(0, 0)\n(3, 7)\n
-- case: 10	10	(10, 27)\n(3, 87)\n
-- case: 1000000	1000000	(1000000, 2999998)\n(3, 8000007)\n
module Main

import Prelude

-- An action that gives back two numbers, under a bind a million levels
-- deep: each level waits for the pair the level under it gives, then
-- gives its own. A frame holds what a level needs after the call, however
-- many results the call gives back.

stats : Int -> IO (Int, Int)
stats 0 = pure (0, 0)
stats n = do
  (c, s) <- stats (n - 1)
  pure (c + 1, s + (n `mod` 7))

-- A field read before the call and spent after it is still a part of its
-- record until the record, alone or shared, gives up its list and dies.
record Work where
  constructor MkWork
  step, a, b, c : Integer
  rest : List Integer

walk : Int -> Work -> Work -> (Work, List Integer)
walk n w other = if n <= 0 then (w, other.rest) else
  let k = w.step
      (kept, out) = walk (n - 1) other w
  in (kept, reverseOnto (k :: out) w.rest)

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  n <- readInt
  r <- stats n
  printLn r
  let (kept, out) = walk n (MkWork 3 0 0 0 [1]) (MkWork 5 0 0 0 [7])
  printLn (kept.step, sum out)
