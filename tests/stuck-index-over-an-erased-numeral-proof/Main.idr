-- expect-stdout: 3\n
module Main

import Prelude

-- An index stuck on an erased numeral's proof, as Normal.putFor rebuilds a
-- variable from the proof a match bound: the checker's IsVar over any
-- element type, and Var, a record whose number is an implicit field and
-- whose name and proof are erased. At `MkVar (Later q)` the variable's
-- number is a symbol stuck on `q`, whose sort is a natural's and whose
-- type is IsVar's; the symbol takes `q` at its own type.

data IsVar : a -> Nat -> List a -> Type where
  First : IsVar n Z (n :: ns)
  Later : IsVar n i ns -> IsVar n (S i) (m :: ns)

record Var {0 a : Type} (vars : List a) where
  constructor MkVar
  {varIdx : Nat}
  {0 varNm : a}
  0 varPrf : IsVar varNm varIdx vars

data Name = UN String | MN String Int

data Puts : List Name -> Type where
  NoneP : Puts []
  Put : Nat -> Puts vs -> Puts (x :: vs)

putFor : Puts us -> Var us -> Nat
putFor NoneP (MkVar p) impossible
putFor (Put v _) (MkVar First) = v
putFor (Put _ ps) (MkVar (Later q)) = putFor ps (MkVar q)

main : IO ()
main = printLn (putFor {us = [UN "a", UN "b", MN "c" 0]} (Put 1 (Put 2 (Put 3 NoneP))) (MkVar (Later (Later First))))
