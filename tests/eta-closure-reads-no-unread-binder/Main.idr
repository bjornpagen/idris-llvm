-- expect-stdout: 1\n
module Main

-- A function given unapplied to `pass`, `pick`, whose erased binder's
-- domain names a list of 2^64 + 1 values, nothing or the tag of width 64
-- listed 2^64 times: `(0 _ : Elem x Listed.values)`. Idris checks it
-- reading no cell of the list. The function given whole is eta-expanded
-- to a closure of its binders; pick reads its proof by nothing, so the
-- closure binds nothing for it, its type unread, and the call gives pick
-- nothing there. Reading that binder's type would write out every cell,
-- and the compile would never end. Growth reads the type argument in its
-- keying form, the erased domain unread.

import Prelude
import Data.List.Elem
import Listed

0 justIn : Elem x xs -> Elem (Just x) (map Just xs)
justIn Here = Here
justIn (There e) = There (justIn e)

Finite (Maybe (Tag 64)) where
  values = Nothing :: map Just (values {a = Tag 64})
  complete Nothing = Here
  complete (Just t) = There (justIn (complete {a = Tag 64} t))

pass : a -> a
pass x = x

pick : (x : Maybe (Tag 64)) -> (0 _ : Elem x Listed.values) -> Nat
pick Nothing _ = 0
pick (Just _) _ = 1

main : IO ()
main = printLn ((pass pick) (Just Tagged) (complete (Just Tagged)))
