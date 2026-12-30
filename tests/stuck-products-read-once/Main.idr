-- expect-stdout: 8\n
module Main

-- A product of 32 factors each stuck on a variable (`count (copies 32 n)`,
-- the product below it times n), checked against itself by Refl. Each
-- product is `mult` applied to the one below, which the checker reads
-- once: read again where its walk matches on it, a stuck product would
-- run again, and each level would cost twice the one below.

import Prelude

copies : Nat -> Nat -> SnocList Nat
copies Z n = [<]
copies (S k) n = copies k n :< n

count : SnocList Nat -> Nat
count [<] = 1
count (s :< n) = count s * n

0 same : (n : Nat) -> count (copies 32 n) = count (copies 32 n)
same n = Refl

main : IO ()
main = printLn (count (copies 3 2))
