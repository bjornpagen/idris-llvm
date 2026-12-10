-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| `getLine` and `putStrLn` at IO, each given the `HasIO IO`
||| implementation. Upstream's inliner compiles `main` to the two primitives
||| and no match (its test `evaluator/spec001` pins that form); a binding
||| rule that shares the implementation must still project each method
||| from it, or `main` keeps a match on the implementation for each.
module Projected

main : IO ()
main = do
  n <- getLine
  putStrLn (n ++ n)
