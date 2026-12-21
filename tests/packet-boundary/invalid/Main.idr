-- SPDX-License-Identifier: 0BSD
module Main
import Sequence

partial
countBad : List a -> Nat
countBad [] = Z
countBad (_ :: xs) = S (countBad xs)

-- The body looks like a carrier identity, but its declared index is untrusted.
total
restore : (xs : List a) -> Packet a (countBad xs)
restore [] = Empty
restore (x :: xs) = Cons x (restore xs)

main : IO ()
main = printLn (forget (restore [True, False]))
