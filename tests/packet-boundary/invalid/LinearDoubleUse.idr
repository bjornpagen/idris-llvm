-- SPDX-License-Identifier: 0BSD
module LinearDoubleUse

%default total

badDouble : (1 x : Nat) -> LPair Nat Nat
badDouble x = (x # x)

main : IO ()
main = case badDouble 1 of (a # b) => printLn (a + b)
