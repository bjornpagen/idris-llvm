-- expect-stdout: 48\n
module Main

-- Sixteen doublings of a variable, `2 * (2 * ... n)` (as `capacity (S d) =
-- 2 * capacity d` unfolds over a stuck d), checked against itself by Refl.
-- Each doubling's first operand is a closed natural and its second the
-- doubling below, stuck on n: the checker reads that one once, where
-- reading it again at each level, or reading past the operand a sum is
-- stuck on, would cost each level more than twice the one below.

import Prelude

copies : Nat -> Nat -> SnocList Nat
copies Z n = [<]
copies (S k) n = copies k n :< n

doubled : Nat -> SnocList Nat -> Nat
doubled b [<] = b
doubled b (s :< _) = 2 * doubled b s

0 same : (n : Nat) -> doubled n (copies 16 n) = doubled n (copies 16 n)
same n = Refl

main : IO ()
main = printLn (doubled 3 (copies 4 0))
