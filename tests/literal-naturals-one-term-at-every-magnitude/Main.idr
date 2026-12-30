-- expect-stdout: 48\n
module Main

-- Doublings of a variable, `2 * (2 * ... n)` over 99, 100, 200 and 400
-- copies, each checked against itself by Refl. A closed natural is one
-- term at every magnitude, its count, whether its type was known where it
-- was written or solved after (as each literal here is, written before
-- `copies` fixes it a Nat): so each side is the same term and Refl closes
-- at once. Two terms for one natural, its count on one side and its
-- conversion on the other, would send the check through evaluating both
-- sides, whose doublings cost twice the one below at each level.

import Prelude

copies : Nat -> Nat -> SnocList Nat
copies Z n = [<]
copies (S k) n = copies k n :< n

doubled : Nat -> SnocList Nat -> Nat
doubled b [<] = b
doubled b (s :< _) = 2 * doubled b s

0 same99 : (n : Nat) -> doubled n (copies 99 n) = doubled n (copies 99 n)
same99 n = Refl

0 same100 : (n : Nat) -> doubled n (copies 100 n) = doubled n (copies 100 n)
same100 n = Refl

0 same200 : (n : Nat) -> doubled n (copies 200 n) = doubled n (copies 200 n)
same200 n = Refl

0 same400 : (n : Nat) -> doubled n (copies 400 n) = doubled n (copies 400 n)
same400 n = Refl

main : IO ()
main = printLn (doubled 3 (copies 4 0))
