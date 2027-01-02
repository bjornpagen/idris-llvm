-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
module Main

import Data.Bits

%default total

remaining : Nat -> Int -> Nat
remaining 0 _ = 4611686018427387903
remaining (S k) steps = if steps > 0 then remaining k (steps - 1)
                        else S k + 4611686018427387903

answer : Int -> Int -> String
answer x steps =
  let narrow = shiftR (shiftL x 1) 1
      lhs = remaining (cast narrow) steps
      rhs = remaining (cast x) steps
  in show x ++ " " ++ show narrow ++ " " ++ show lhs ++ " " ++ show rhs

main : IO ()
main = do
  x <- getLine
  budget <- getLine
  putStrLn (answer (cast x) (cast budget))
