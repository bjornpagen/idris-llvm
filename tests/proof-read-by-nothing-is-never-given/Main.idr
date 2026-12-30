-- stdin:
-- expect-stdout: [0, 1, 2]\n
module Main

-- A recursion given, erased, the proof that one tag is in a list of 2^64
-- cells (`Listed`), which it only passes on: to itself, through an erased
-- function, and into a field of a value no type names, as the frontend's
-- own `Growth.Graph.level` passes its walk's proof. `Elem` numbers its
-- values by no index of its type, so a reading of the proof reads its
-- value, which names the list. Nothing reads the proof, so no call gives
-- it anything and nothing reads its value; reading it would write out
-- every cell of the list, and the compile would never end.

import Prelude
import Data.List.Elem
import Listed

-- The proof again, through an erased function.
0 still : Elem x xs -> Elem x xs
still e = e

-- A step left, with the proof it was taken under, which no type names.
data Step : Type where
  Took : (0 _ : Elem Tagged (doubled 64)) -> Nat -> Step

left : Step -> Nat
left (Took _ n) = n

steps : (0 p : Elem Tagged (doubled 64)) -> Nat -> List Step -> List Step
steps p Z acc = acc
steps p (S k) acc = steps (still p) k (Took p k :: acc)

main : IO ()
main = printLn (map left (steps (inDoubled 64) 3 []))
