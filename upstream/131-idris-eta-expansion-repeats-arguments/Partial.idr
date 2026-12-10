-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Partial

import Debug.Trace
import System

-- A function of two arguments the inliner leaves alone, given one: the
-- partial application is a closure, which the compiler saturates with a
-- lambda.
%noinline
add : Integer -> Integer -> Integer
add a b = a + b

-- An argument that says on standard error each time it is evaluated.
%noinline
expensive : String -> Integer -> Integer
expensive what n = trace ("evaluated: " ++ what) (n * 2)

main : IO ()
main = do
  n <- cast . length <$> getArgs
  -- Each argument is evaluated once, where the partial application is made,
  -- however many times the closure is called: a function's, and a
  -- constructor's.
  printLn (map (add (expensive "add's argument" n)) [1, 2, 3])
  printLn (map (MkPair (expensive "MkPair's argument" n)) [1, 2, 3])
