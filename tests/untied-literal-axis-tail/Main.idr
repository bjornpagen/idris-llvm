-- case: negative	-3\n	[-3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3]\n[-3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3]\n
-- case: seven	7\n	[7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]\n[7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]\n
-- case: zero	0\n	[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]\n[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]\n
module Main

-- A tail call whose result has two dynamic axes in its callee's type,
-- given a literal size at the call: the first is the natural the call is
-- given, 3, which the tie around the call states before the call; the
-- second is its successor, which the call's index terms fix at 4 and its
-- caller's type states, but which no argument of the call states. The tie
-- names the first axis alone and leaves the second untied, read off
-- nothing, so small's call of wide is a tail call, and so is later's.
-- small and later count down by calling each other, and main calls each
-- where its result is still to be printed, so each returns to a place of
-- its own and stays a function: a function that returns to one place,
-- which a function that only loops (its own tail calls a loop in its body)
-- does when one place calls it, is part of that place, which would leave
-- no small to end in a call of wide. wide is called by both, so it
-- returns where either does and stays a function too. The counts are the
-- input line's length, a natural the run gives, so no count is known
-- before the run. Each ends its count in a call of wide at a count of its
-- own, so the two are not one function.

import Prelude
import Array
import Linear.Notation

-- n rows of n + 1 columns, each element k, once d steps are counted down.
wide : (n : Nat) -> (d : Nat) -> Int -> Array [<n, S n] Int
wide n Z k = let MkBang x = withArray [<n, S n] k (\a => LArray.freeze a) in x
wide n (S d) k = wide n d k

-- Three rows of four, by a call of wide in tail position, once d steps
-- are counted down.
small : (d : Nat) -> (w : Nat) -> Int -> Array [<3, 4] Int
later : (d : Nat) -> (w : Nat) -> Int -> Array [<3, 4] Int

small Z w k = wide 3 w k
small (S d) w k = later d w k

later Z w k = wide 3 (S w) k
later (S d) w k = small d w k

main : IO ()
main = do
  line <- getLine
  let k = the Int (cast line)
  let d = length line
  printLn (toList (small d d k))
  printLn (toList (later d d k))
