-- SPDX-License-Identifier: 0BSD
module UnicodeDistinct

%default total

-- The runtime input keeps the two recursive workers live through optimization.
fα : Nat -> Nat
fα Z = 10
fα (S n) = S (fα n)

fβ : Nat -> Nat
fβ Z = 20
fβ (S n) = S (fβ n)

main : IO ()
main = do
  n <- getLine
  let k = S (length (unpack n))
  printLn (fα k)
  printLn (fβ k)
