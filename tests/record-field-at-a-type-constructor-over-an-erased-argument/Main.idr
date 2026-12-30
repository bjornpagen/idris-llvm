-- case: empty		0\n
-- case: three	abc\n	6\n
module Main

-- A record whose field's type is indexed by a type, built where that type
-- is a type constructor applied to an erased argument: `limit` builds a
-- `Reading (Quoted vars)` whose `depth` is an `UpTo`, a `Depth (Quoted
-- vars)`. The field's type the record's declaration gives there and the
-- type the value is written at are one type, a `Quoted` over an argument
-- nothing fixes.

import Prelude

data Quoted : List Nat -> Type where
  Within : Nat -> Quoted vars

data Depth : Type -> Type where
  Whole : Depth answer
  UpTo : Nat -> Depth (Quoted vars)

record Reading answer where
  constructor MkReading
  label : Nat
  depth : Depth answer

limit : {0 vars : List Nat} -> Nat -> Reading (Quoted vars)
limit k = MkReading k (UpTo k)

steps : Reading a -> Nat
steps r = case r.depth of
  Whole => r.label
  UpTo k => k + r.label

main : IO ()
main = do
  s <- getLine
  printLn (steps (limit {vars = []} (length s)))
