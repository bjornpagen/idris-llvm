-- SPDX-License-Identifier: 0BSD
module Main

import Sequence

%default covering

boom : Nat -> Nat
boom n = div n 0

-- Extra runtime argument `boom` with side-effecting/crashing evaluation: MUST NOT be elided.
copyWithBoom : (extra : Nat) -> Packet a n -> List a
copyWithBoom _ Empty = []
copyWithBoom extra (Cons x xs) = x :: copyWithBoom extra xs

main : IO ()
main = printLn (copyWithBoom (boom 1) (remember [True, False]))
