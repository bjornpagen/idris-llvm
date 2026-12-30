-- case: empty		(0, (1, (0, 0)))\n
-- case: three	abc\n	(0, (4, (0, 3)))\n
module Main

-- Erased binders whose domains name a type through an alias: `TH`'s `rs`
-- is `List Address`, and `THL`'s is `LList Address`, a list whose
-- constructors hide their binders behind `-@`, so Idris finds no parameter
-- of it. Each domain's parameters are what its instance is keyed by, read
-- in normal form, so each binder is of the instance its type is
-- everywhere else: the index of `All Tag` and of `AllL Tag`, at `Fin 4`'s
-- bound.

import Prelude
import Data.Fin
import Data.List.Quantifiers
import Linear.List
import Linear.Notation

Address : Type
Address = Fin 4

data Tag : Address -> Type where
  MkTag : {0 a : Address} -> Nat -> Tag a

data AllL : (a -> Type) -> LList a -> Type where
  NilL : AllL p []
  ConsL : (x : a) -> p x -> AllL p xs -> AllL p (x :: xs)

data Heads : List (Fin 4) -> Type where
  TH : All Tag rs -> Heads rs

data HeadsL : LList (Fin 4) -> Type where
  THL : AllL Tag rs -> HeadsL rs

tags : All Tag rs -> Nat
tags [] = 0
tags (MkTag n :: ts) = n + tags ts

tagsL : AllL Tag rs -> Nat
tagsL NilL = 0
tagsL (ConsL _ (MkTag n) ts) = n + tagsL ts

heads : Heads rs -> Nat
heads (TH ts) = tags ts

headsL : HeadsL rs -> Nat
headsL (THL ts) = tagsL ts

main : IO ()
main = do
  x <- getLine
  let n = length x
  printLn (heads (TH []), heads (TH [MkTag n, MkTag 1] {rs = [FZ, FS FZ]}), headsL (THL NilL), headsL (THL (ConsL FZ (MkTag n) NilL) {rs = [FZ]}))
