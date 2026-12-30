-- stdin:
-- expect-stdout: 5\n
module Main

-- Two functions given, erased, the proof that one tag is in a list of
-- 2^64 cells (`Listed`), each passing it to the other and nowhere else.
-- Neither reads it, each only because the other does not: the one fact a
-- reading of both together finds. Reading the proof would write out every
-- cell of the list.

import Prelude
import Data.List.Elem
import Listed

mutual
  ping : (0 p : Elem Tagged (doubled 64)) -> Nat -> Nat
  ping p Z = 0
  ping p (S k) = S (pong p k)

  pong : (0 p : Elem Tagged (doubled 64)) -> Nat -> Nat
  pong p Z = 0
  pong p (S k) = S (ping p k)

main : IO ()
main = printLn (ping (inDoubled 64) 5)
