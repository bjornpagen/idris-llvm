-- stdin:
-- expect-stdout: ok\n
module Main

-- An erased (`0`) function whose clause unifies an index (`n = S k`, or `n = 0`)
-- and calls a local `where` helper matching on a constructor indexed by `n`:
-- unification fills the constructor's erased index from the enclosing `let`,
-- binding no new name, so coverage must not fabricate an unreachable split on
-- that unified index against the helper's abstracted signature.

import Prelude

%default total

data Box : Nat -> Type where
  MkBox : {0 k : Nat} -> Box (S k)
  Empty : Box 0

data Wrap : Nat -> Type where
  MkWrap : {0 n : Nat} -> Wrap n

0 checkBox : Box n -> Nat
checkBox MkBox = g MkWrap
  where
    g : Wrap n -> Nat
    g MkWrap = 1
checkBox Empty = h MkWrap
  where
    h : Wrap n -> Nat
    h MkWrap = 0

0 boxNonZero : (b : Box (S k)) -> checkBox b = 1
boxNonZero MkBox = Refl

0 boxZero : (b : Box 0) -> checkBox b = 0
boxZero Empty = Refl

main : IO ()
main = do
  let 0 p1 = boxNonZero (MkBox {k = 3})
  let 0 p2 = boxZero Empty
  putStrLn "ok"
