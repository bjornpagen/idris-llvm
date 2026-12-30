-- stdin: A
-- expect-stdout: 65\n
module Main

-- A family indexed by a type, matched at an instance whose index is
-- `Nat`: `U`'s equation puts `Q` there, and two type constructors clash
-- as two data constructors do, so in `run`'s instance at `Nat` the arm of
-- `U` does not exist. Its body builds a `Box Q`, which no `Box Nat` is.

import Prelude

data Q = MkQ Nat

data D : Type -> Type where
  W : D a
  U : Nat -> D Q

data Box : Type -> Type where
  MkBox : a -> Box a

run : D a -> (Nat -> Box a) -> Box a
run W k = k 0
run (U n) k = MkBox (MkQ n)

main : IO ()
main = do
  c <- getChar
  case run W (\x => MkBox (x + cast (ord c))) of
    MkBox n => printLn n
