-- SPDX-License-Identifier: 0BSD
module Restore
import Sequence

partial
countBad : List a -> Nat
countBad [] = Z
countBad (_ :: xs) = S (countBad xs)

-- A carrier identity with an untrusted index: it runs as an ordinary function.
total
restore : (xs : List a) -> Packet a (countBad xs)
restore [] = Empty
restore (x :: xs) = Cons x (restore xs)

main : IO ()
main = printLn (forget (restore [True, False]))
