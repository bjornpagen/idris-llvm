-- stdin: 4
-- expect-stdout: 12\n
module Main

-- A closure over an erased binder (`{0 s : List Bool} -> ...`), held by a
-- family that keys it as its type parameter (`Maybe`), read from it and
-- taken by a case on another value (`let Yes same = ... | No _ => ...`),
-- whose block takes it at its type as written: the ghost its binder is
-- has one sort, a list of booleans, however the type is read, so the
-- closure moves from the field into the block as it is.

import Prelude
import Data.Vect
import Decidable.Equality

data Tagged : List Bool -> Type where
  TNil : Tagged []
  TCons : Nat -> Tagged s -> Tagged (b :: s)

count : Tagged s -> Nat
count TNil = 0
count (TCons n t) = n + count t

record St (a : Type) where
  constructor MkSt
  runSt : Nat -> (Nat, a)

Functor St where
  map f (MkSt g) = MkSt (\n => let (m, x) = g n in (m, f x))

Applicative St where
  pure x = MkSt (\n => (n, x))
  MkSt f <*> MkSt g = MkSt (\n => let (m, h) = f n; (k, x) = g m in (k, h x))

Monad St where
  MkSt g >>= f = MkSt (\n => let (m, x) = g n in runSt (f x) m)

tick : St Nat
tick = MkSt (\n => (S n, n))

counter : Nat -> Maybe ({0 s : List Bool} -> Vect 2 (Tagged s) -> Nat)
counter Z = Nothing
counter (S k) = Just (\[a, b] => count a + count b + k)

twice : ({0 s : List Bool} -> Vect 2 (Tagged s) -> Nat) -> Nat -> Nat
twice f t = f [TCons {b = True} t TNil, TCons {b = True} 1 TNil] + f [TNil, TNil]

use : Nat -> St Nat
use k = do
  let Just f = counter k
    | Nothing => pure 0
  t <- tick
  let Yes same = decEq t (S k)
    | No _ => pure (f [TNil, TNil])
  pure (twice f t)

main : IO ()
main = do
  c <- getChar
  printLn (snd (runSt (use (cast (ord c - ord '0'))) 5))
