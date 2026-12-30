-- SPDX-License-Identifier: 0BSD
module LinearDroppedUse

%default total

badDrop : (1 x : Nat) -> Nat
badDrop x = 0

main : IO ()
main = printLn (badDrop 1)
