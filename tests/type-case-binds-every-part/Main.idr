-- expect-stdout: 1\n2\n1\n2\n1\n2\n2\n1\n
module Main

-- A type taken at quantity many is known to its instance in every part, so
-- a type case binds each part at its value: a type a subset (`viaArg`) or
-- a list (`viaList`) is of; the index of a family indexed by a type
-- (`viaIndex`, at a natural's index and a string's); Subset's predicate,
-- which types only an erased field, at two predicates, one giving a
-- natural and one a string (`viaPred`); and the subset passed whole to
-- another type case that reads the predicate (`viaWhole`). Were a part a
-- ghost of the instance, as an index its key erased would be, `kindOf`
-- would be matched on a type no key fixes.

import Prelude
import Data.DPair

kindOf : Type -> Nat
kindOf Nat = 1
kindOf String = 2
kindOf _ = 0

viaArg : Type -> Nat
viaArg (Subset a p) = kindOf a
viaArg _ = 0

viaList : Type -> Nat
viaList (List a) = kindOf a
viaList _ = 0

data T : Type -> Type where
  MkNat : T Nat
  MkString : T String

viaIndex : Type -> Nat
viaIndex (T a) = kindOf a
viaIndex _ = 0

viaPred : Type -> Nat
viaPred (Subset Nat p) = kindOf (p 0)
viaPred _ = 0

viaWhole : Type -> Nat
viaWhole (Subset Nat p) = viaPred (Subset Nat p)
viaWhole _ = 0

Naturals : Nat -> Type
Naturals _ = Nat

Strings : Nat -> Type
Strings _ = String

main : IO ()
main = do
  printLn (viaArg (Subset Nat (\_ => String)))
  printLn (viaList (List String))
  printLn (viaIndex (T Nat))
  printLn (viaIndex (T String))
  printLn (viaPred (Subset Nat Naturals))
  printLn (viaPred (Subset Nat Strings))
  printLn (viaWhole (Subset Nat Strings))
  printLn (viaWhole (Subset Nat Naturals))
