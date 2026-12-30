-- expect-stdout: 3\n
module Main

import Prelude
import Data.Nat

-- `count`'s proof is `within`, stuck on the runtime `k`, so the frontend
-- reads it as an index at the sorts of `within`'s binders at its
-- arguments, and `w`'s sort is the family `Mark (List Bits16)`, which
-- nothing the program runs makes or names: the growth check bounds it
-- through the proof, which runs nowhere.
data Mark : Type -> Type where
  Marked : a -> Mark a

0 within : (0 w : Mark a) -> (k : Nat) -> LTE k k
within w Z = LTEZero
within w (S k) = LTESucc (within w k)

count : (k : Nat) -> (0 _ : LTE k k) -> Nat
count k _ = k

counted : Nat -> Nat
counted k = count k (within (Marked (the (List Bits16) [])) k)

main : IO ()
main = printLn (counted 3)
