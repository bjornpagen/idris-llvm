module Main

-- A chain of twenty-five lets, each value a constructor applied twice to
-- the one before: a tree of 2^25 nodes, shared, built by twenty-five
-- allocations. Building `grow`'s size-change graph, the checker
-- normalised its right-hand side with each let's value put in at every
-- use of its variable, so the term it read doubled with each let, past
-- the step limit here. Each let stays, its value normalised once, and
-- the graph reads a variable a let binds as its value where it needs to.
-- The stock Idris still doubles here.

import Prelude

%default total

data T = L | N T T

depth : T -> Nat
depth L = 0
depth (N l _) = S (depth l)

grow : T -> T
grow x0 =
  let x1 = N x0 x0
      x2 = N x1 x1
      x3 = N x2 x2
      x4 = N x3 x3
      x5 = N x4 x4
      x6 = N x5 x5
      x7 = N x6 x6
      x8 = N x7 x7
      x9 = N x8 x8
      x10 = N x9 x9
      x11 = N x10 x10
      x12 = N x11 x11
      x13 = N x12 x12
      x14 = N x13 x13
      x15 = N x14 x14
      x16 = N x15 x15
      x17 = N x16 x16
      x18 = N x17 x17
      x19 = N x18 x18
      x20 = N x19 x19
      x21 = N x20 x20
      x22 = N x21 x21
      x23 = N x22 x22
      x24 = N x23 x23
      x25 = N x24 x24
  in x25

-- Twenty-eight `let`s, each only its variable: a value read back at its `let`
-- and again as the scope doubles at each. On one line, as `in` must stand
-- right of every `let` it is in.
nested : Nat -> Nat
nested n = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = n in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a

main : IO ()
main = printLn (nested (depth (grow L)))
