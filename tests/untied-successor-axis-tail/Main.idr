-- case: negative	-3\n	[]\n[]\n
-- case: two	2\n	[2, 2, 2, 2, 2, 2]\n[2, 2, 2, 2, 2, 2]\n
-- case: zero	0\n	[]\n[]\n
module Main

-- A tail call whose result has two dynamic axes: the first is the
-- natural the call is given, which the tie around the call states before
-- the call; the second is that natural's successor, which no argument of
-- the call states. The tie names the first axis alone and leaves the
-- second untied, read off nothing, so nothing but the tie stands between
-- the call and the return, and grid's call of wide is a tail call, and so
-- is later's.
-- grid and later count down by calling each other, and main calls each
-- where its result is still to be printed, so each returns to a place of
-- its own and stays a function: a function that returns to one place,
-- which a function that only loops (its own tail calls a loop in its body)
-- does when one place calls it, is part of that place, which would leave
-- no grid to end in a call of wide. wide is called by both, so it returns
-- where either does and stays a function too. The counts are the input
-- line's length, a natural the run gives, so no count is known before the
-- run. Each ends its count in a call of wide at a count of its own, so the
-- two are not one function.

import Prelude
import Array
import Linear.Notation

-- n rows of n + 1 columns, each element k, once d steps are counted down.
wide : (n : Nat) -> (d : Nat) -> Int -> Array [<n, S n] Int
wide n Z k = let MkBang x = withArray [<n, S n] k (\a => LArray.freeze a) in x
wide n (S d) k = wide n d k

-- The same array, by a call of wide in tail position, once d steps are
-- counted down.
grid : (n : Nat) -> (d : Nat) -> (w : Nat) -> Int -> Array [<n, S n] Int
later : (n : Nat) -> (d : Nat) -> (w : Nat) -> Int -> Array [<n, S n] Int

grid n Z w k = wide n w k
grid n (S d) w k = later n d w k

later n Z w k = wide n (S w) k
later n (S d) w k = grid n d w k

main : IO ()
main = do
  line <- getLine
  let k = the Int (cast line)
  let d = length line
  printLn (toList (grid (cast k) d d k))
  printLn (toList (later (cast k) d d k))
