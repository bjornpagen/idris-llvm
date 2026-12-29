-- SPDX-License-Identifier: 0BSD
module Main

%default total

-- Distinct Unicode identifiers that lossy ASCII mangling collapsed to `idr_Main_f_`.
fα : Nat -> Nat
fα n = n + 10

fβ : Nat -> Nat
fβ n = n + 20

main : IO ()
main = do
  printLn (fα 1)
  printLn (fβ 1)
