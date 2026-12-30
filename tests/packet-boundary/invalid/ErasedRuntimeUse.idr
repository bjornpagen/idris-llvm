-- SPDX-License-Identifier: 0BSD
module ErasedRuntimeUse

%default total

badErased : (0 x : Nat) -> Nat
badErased x = x

main : IO ()
main = printLn (badErased 1)
