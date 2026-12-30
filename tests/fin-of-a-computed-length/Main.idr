-- expect-stdout: ne\neq\nne\neq\n
module Main

import Prelude
import Data.Fin
import Data.List
import Decidable.Equality

%default total

-- Positions in a list a record holds, and in a list a function computes,
-- compared by `decEq` at `Fin (length l.items)` and at
-- `Fin (length (reverse xs))`. The length is a computation on a run-time
-- value, so the type is `Fin` of a length no instance fixes, and the
-- program fixes its one choice: `DecEq (Fin _)`. It compiles, and each
-- comparison says what upstream's `decEq` says of the two positions.

record Box (a : Type) where
  constructor MkBox
  items : List a

sameIn : {a : Type} -> (l : Box a) -> Fin (length l.items) -> Fin (length l.items) -> Bool
sameIn l i j = case decEq i j of
  Yes _ => True
  No _ => False

sameReversed : {a : Type} -> (xs : List a) -> Fin (length (reverse xs)) -> Fin (length (reverse xs)) -> Bool
sameReversed xs i j = case decEq i j of
  Yes _ => True
  No _ => False

answer : Bool -> String
answer True = "eq"
answer False = "ne"

main : IO ()
main = do
  putStrLn (answer (sameIn (MkBox [1, 2, 3]) (the (Fin 3) 1) 2))
  putStrLn (answer (sameIn (MkBox [1, 2, 3]) (the (Fin 3) 2) 2))
  putStrLn (answer (sameReversed [1, 2, 3] (the (Fin 3) 0) 1))
  putStrLn (answer (sameReversed [1, 2, 3] (the (Fin 3) 0) 0))
