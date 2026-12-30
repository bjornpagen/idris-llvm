-- expect-stdout: 25\n
module Main

-- A chain of twenty-five lets, each value a constructor applied twice to
-- the one before: a tree of 2^25 nodes, shared, built by twenty-five
-- allocations. With each let's value put in at every use of its variable,
-- the term the size-change graph is read off doubles with each let.

import Prelude

%default total

data T = L | N T T

depth : T -> Nat
depth L = 0
depth (N l _) = S (depth l)

grow : T -> T
grow x0 =
  let x1 = N x0 x0; x2 = N x1 x1; x3 = N x2 x2; x4 = N x3 x3; x5 = N x4 x4
      x6 = N x5 x5; x7 = N x6 x6; x8 = N x7 x7; x9 = N x8 x8; x10 = N x9 x9
      x11 = N x10 x10; x12 = N x11 x11; x13 = N x12 x12; x14 = N x13 x13; x15 = N x14 x14
      x16 = N x15 x15; x17 = N x16 x16; x18 = N x17 x17; x19 = N x18 x18; x20 = N x19 x19
      x21 = N x20 x20; x22 = N x21 x21; x23 = N x22 x22; x24 = N x23 x23; x25 = N x24 x24
  in x25

-- Each `if` is given every `let` before it: with their values put in as deep as
-- the pattern, the cost is a power of their number that grows with that depth.
chain : List Int -> List Int
chain (a :: b :: c :: d :: e :: f :: g :: h :: i :: y0 :: ys) =
  let y1 = if y0 == 1 then y0 else 1; y2 = if y1 == 2 then y1 else 2; y3 = if y2 == 3 then y2 else 3; y4 = if y3 == 4 then y3 else 4
      y5 = if y4 == 5 then y4 else 5; y6 = if y5 == 6 then y5 else 6; y7 = if y6 == 7 then y6 else 7; y8 = if y7 == 8 then y7 else 8
      y9 = if y8 == 9 then y8 else 9; y10 = if y9 == 10 then y9 else 10; y11 = if y10 == 11 then y10 else 11; y12 = if y11 == 12 then y11 else 12
      y13 = if y12 == 13 then y12 else 13; y14 = if y13 == 14 then y13 else 14; y15 = if y14 == 15 then y14 else 15; y16 = if y15 == 16 then y15 else 16
      y17 = if y16 == 17 then y16 else 17; y18 = if y17 == 18 then y17 else 18; y19 = if y18 == 19 then y18 else 19; y20 = if y19 == 20 then y19 else 20
      y21 = if y20 == 21 then y20 else 21; y22 = if y21 == 22 then y21 else 22; y23 = if y22 == 23 then y22 else 23; y24 = if y23 == 24 then y23 else 24
  in y24 :: chain ys
chain ys = ys

-- What a `let` holds is compared: this one is no smaller than the argument.
failing "possibly not terminating"
  again : List Int -> List Int
  again (x :: y :: ys) = let zs = y :: ys; all = x :: zs in again all
  again ys = ys

-- Twenty-eight `let`s, each only its variable: a value read back at its `let`
-- and again as the scope doubles at each. On one line, as `in` must stand
-- right of every `let` it is in.
nested : Nat -> Nat
nested n = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = let a = n in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a in a

-- 4,096 calls inside each other: each is compared without reading all inside it.
calls : Nat -> Nat
calls n = let f1 = \x : Nat => nested (nested x); f2 = \x : Nat => f1 (f1 x); f3 = \x : Nat => f2 (f2 x); f4 = \x : Nat => f3 (f3 x)
              f5 = \x : Nat => f4 (f4 x); f6 = \x : Nat => f5 (f5 x); f7 = \x : Nat => f6 (f6 x); f8 = \x : Nat => f7 (f7 x)
              f9 = \x : Nat => f8 (f8 x); f10 = \x : Nat => f9 (f9 x); f11 = \x : Nat => f10 (f10 x); f12 = \x : Nat => f11 (f11 x) in f12 n

main : IO ()
main = printLn (nested (depth (grow L)))
