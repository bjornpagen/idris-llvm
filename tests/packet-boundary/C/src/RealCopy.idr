-- SPDX-License-Identifier: 0BSD
module RealCopy

import Sequence

%default total

-- Genuine reversal traversal over a certified family: MUST NOT be elided.
realCopyAcc : Packet a n -> List a -> List a
realCopyAcc Empty acc = acc
realCopyAcc (Cons x xs) acc = realCopyAcc xs (x :: acc)

realCopy : Packet a n -> List a
realCopy xs = realCopyAcc xs []

main : IO ()
main = printLn (realCopy (remember [True, False, False]))
