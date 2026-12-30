-- stdin: 4
-- expect-stdout: 9\n
module Main

-- A closure a value's field holds (`MkBuilder f`), its type over the
-- constructor's binder (`Vect o Nat`) and the value at a type that fixes
-- it (`Builder 1`): applied to its first argument, it gives a closure
-- whose input is at the index the value's type fixes, which the dialect
-- infers from the field's type; that closure takes its next argument at
-- that index, as the field read's did.

import Prelude
import Data.Vect

data Builder : Nat -> Type where
  MkBuilder : (List Nat -> Vect o Nat -> Nat) -> Builder o

data Prim : Type where
  Op : Builder 1 -> Prim

run : Prim -> List Nat -> Nat -> Nat
run (Op b) xs t = case b of
  MkBuilder f => f xs [t]

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  printLn (run (Op (MkBuilder (\ys, [v] => sum ys + v))) [n, n] 1)
