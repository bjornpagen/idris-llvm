-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- upstream/172-idris-size-change-closure: one total function of twelve
-- Nats, each call decreasing one argument and passing every other on
-- whole (an as-pattern, the same size). A path of calls decreases the
-- set of arguments its calls did, so the closure from f to itself holds
-- a graph for each nonempty set, 4095, of which the twelve single
-- decreases are the weakest, and they decide it.
module Main

%default total

f : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat
f a0@(S x0) a1@(S x1) a2@(S x2) a3@(S x3) a4@(S x4) a5@(S x5) a6@(S x6) a7@(S x7) a8@(S x8) a9@(S x9) a10@(S x10) a11@(S x11) = f x0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 + f a0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 + f a0 a1 x2 a3 a4 a5 a6 a7 a8 a9 a10 a11 + f a0 a1 a2 x3 a4 a5 a6 a7 a8 a9 a10 a11 + f a0 a1 a2 a3 x4 a5 a6 a7 a8 a9 a10 a11 + f a0 a1 a2 a3 a4 x5 a6 a7 a8 a9 a10 a11 + f a0 a1 a2 a3 a4 a5 x6 a7 a8 a9 a10 a11 + f a0 a1 a2 a3 a4 a5 a6 x7 a8 a9 a10 a11 + f a0 a1 a2 a3 a4 a5 a6 a7 x8 a9 a10 a11 + f a0 a1 a2 a3 a4 a5 a6 a7 a8 x9 a10 a11 + f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x10 a11 + f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x11
f _ _ _ _ _ _ _ _ _ _ _ _ = 0

main : IO ()
main = pure ()
