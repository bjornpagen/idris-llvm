-- expect-stdout: 4\n
module Main

import Prelude
import Data.Nat

-- `count`'s proof is `within`, stuck on the runtime `k`, so the frontend
-- reads it as an index at the sorts of `within`'s binders at its
-- arguments: `s`'s is the family `Scoped`, and registering it reads its
-- index, a `List Nat`, and its constructor, whose erased field is a
-- `Witness (List Bits32)`, families nothing the program runs makes or
-- names: the growth check bounds them through the proof, which runs
-- nowhere.
data Witness : Type -> Type where
  Seen : a -> Witness a

data Scoped : List Nat -> Type where
  Here : (0 w : Witness (List Bits32)) -> Scoped xs

0 within : (k : Nat) -> (0 s : Scoped [k]) -> LTE k k
within Z s = LTEZero
within (S j) s = LTESucc (within j (Here (Seen [])))

count : (k : Nat) -> (0 _ : LTE k k) -> Nat
count k _ = k

counted : Nat -> Nat
counted k = count k (within k (Here (Seen [])))

main : IO ()
main = printLn (counted 4)
