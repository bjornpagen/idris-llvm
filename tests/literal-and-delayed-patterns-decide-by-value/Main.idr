-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- A literal matched at a type a value computes, and a pattern under a delay
-- followed by a default, are tested like any other pattern: the first clause
-- is taken only when the value fits it.
module Main

%default total

T : Bool -> Type
T True = Int
T False = String

made : (b : Bool) -> T b
made True = 5
made False = "ab"

literal : (b : Bool) -> T b -> Nat
literal True 5 = 1
literal True _ = 2
literal False "ab" = 3
literal False _ = 4

delayed : Nat -> Lazy Nat -> Nat
delayed (S x) (Delay (S y)) = y
delayed _ _ = 9

main : IO ()
main = do
  l <- getLine
  let n = length l
  printLn [literal True (cast n + 3), literal False l]
  printLn [literal (n == 2) (made (n == 2))]
  printLn [delayed n n, delayed 0 n, delayed n 0]
