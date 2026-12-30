-- case: empty		[0, 1]\n[""]\n
-- case: three	abc\n	[3, 1]\n["abc"]\n
module Main

-- A family indexed by a type, one constructor's equation an indexed
-- family applied to a list, and the index used for a value's type: the
-- facts a table holds of a type, each a map to a value of that type.

import Prelude

data Kind = KA | KB Nat

data TyAt : List Kind -> Type where
  IntT : TyAt g
  DataT : Nat -> TyAt g
  FunT : TyAt (KA :: g) -> TyAt g

Ty : Type
Ty = TyAt []

record Table where
  constructor MkTable
  cores : List (Nat, Ty)
  names : List (Nat, String)

data Fact : Type -> Type where
  CoreType : Fact Ty
  Name : Fact String

factsOf : Fact t -> Table -> List (Nat, t)
factsOf CoreType tt = tt.cores
factsOf Name tt = tt.names

size : Ty -> Nat
size IntT = 1
size (DataT n) = n
size (FunT t) = 1

main : IO ()
main = do
  x <- getLine
  let tt = MkTable [(0, DataT (length x)), (1, IntT)] [(0, x)]
  printLn (map (size . snd) (factsOf CoreType tt))
  printLn (map snd (factsOf Name tt))
