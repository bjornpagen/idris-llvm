-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Value

import Debug.Trace

-- What can never be: a function of the empty type's elements, whose one
-- case is `absurd`, a crash were it ever reached. A value that refers to it
-- is one the stock Idris counts as able to crash.
%noinline
never : List Void -> List Integer
never = map absurd

-- A top-level value that says on standard output each time it is
-- evaluated, and that refers to `never`.
%noinline
doubled : List Integer
doubled = trace "evaluated: doubled" (map (* 2) [1, 2, 3] ++ never [])

-- A reader of the value, its own function, so no two reads are one
-- expression the compiler could share.
%noinline
reading : Integer -> Integer
reading k = k + sum doubled

main : IO ()
main = do
  -- The value is evaluated once, however many times it is read.
  printLn (reading 1)
  printLn (reading 2)
  printLn (reading 3)
