-- expect-stdout: below\nat\nabove\n
module Main

-- An if whose else is another if: each is a join point, and the second is
-- reached only from the first's else, so contification makes one group of
-- join points in which the first if's join region jumps to the second's,
-- a region numbered before it, and nothing repeats. Counting walks a
-- group's regions in the order its region graph has, each after every
-- region it jumps to, never by their numbers. The values are counted up at
-- run time, so the tests run.

import Prelude

describe : Int -> String
describe x = if x < 4 then "below" else if x == 4 then "at" else "above"

upTo : Nat -> Int -> Int
upTo Z acc = acc
upTo (S k) acc = upTo k (acc + 1)

main : IO ()
main = do
  putStrLn (describe (upTo 1 0))
  putStrLn (describe (upTo 4 0))
  putStrLn (describe (upTo 9 0))
