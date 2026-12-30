-- stdin: 4
-- expect-stdout: 0\n0\n15\n3\n5\n8\n
module Main

-- A field's type names a function of its constructor's erased argument
-- (`Vect (length g) Nat`), which no instance of the declaration may hold
-- as a symbol applied to constructors (`length []`, which the checker
-- computes): the index is a binder of its own, stated by each
-- construction from the normal form of its arguments' (`0` at `g = []`,
-- `3` at `g = [1, 2, 3]`, a symbol over the site's own local where `g` is
-- one), so a value built at a closed index has the type the program's
-- types say, and a match anywhere reads the field it holds. An index the
-- type a constructor returns names as such a function of a field
-- (`U (length xs)`) is that binder too, which a match reads off the
-- value's type and the field is a field alone.

import Prelude
import Data.Vect

data T : List Nat -> Type where
  MkT : Vect (length g) Nat -> T g

sumT : T g -> Nat
sumT (MkT xs) = sum xs

lengthT : T g -> Nat
lengthT (MkT xs) = length xs

none : T []
none = MkT []

three : Nat -> T [1, 2, 3]
three n = MkT [n, n + 1, n + 2]

wrap : (xs : List Nat) -> Vect (length xs) Nat -> T xs
wrap _ v = MkT v

data U : Nat -> Type where
  MkU : (xs : List Nat) -> U (length xs)

sumU : U k -> Nat
sumU (MkU xs) = sum xs

two : Nat -> U 2
two n = MkU [n, n]

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  printLn (sumT none)
  printLn (lengthT none)
  printLn (sumT (three n))
  printLn (lengthT (three n))
  printLn (sumT (wrap [n, n] [n, 1]))
  printLn (sumU (two n))
