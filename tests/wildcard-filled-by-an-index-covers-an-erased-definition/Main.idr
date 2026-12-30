-- expect-stdout: 2\n
module Main

import Prelude
import Data.Vect
import Data.Fin

-- An erased definition whose clause matches `Field {}` beside `PastField`,
-- whose index fixes Field's dependent pair to `(vs ** t)`: the wildcards the
-- clause writes are left to unification, so what unification puts in them
-- (the pair, and its type argument) is no pattern the clause tests, and the
-- clause covers the case. argsAtScopes is covering and the program runs.
-- (The front end's own Translate.Cases.argsAtScopes, on these types.)
data Normal : List Nat -> Type where
  MkNormal : Normal vs

data Erasure : List Nat -> Type where
  Binds : Nat -> Nat -> Erasure gs
  Unfixed : Nat -> Erasure gs
  Unread : Erasure gs

data ArgKind : List Nat -> Type where
  Param : Nat -> ArgKind gs
  ErasedArg : Erasure gs -> ArgKind gs
  Field : Nat -> (vs ** Normal vs) -> Maybe (Fin (length gs)) -> ArgKind gs

data FieldScopes : {0 gs : List Nat} -> (bound : Nat) -> List (ArgKind gs) -> Type where
  ScopesEnd : FieldScopes bound []
  PastParam : {0 gs : List Nat} -> {0 p : Nat} -> {0 as : List (ArgKind gs)} ->
              FieldScopes (S bound) as -> FieldScopes bound (Param p :: as)
  PastErased : {0 gs : List Nat} -> {0 j : Erasure gs} -> {0 as : List (ArgKind gs)} ->
               FieldScopes (S bound) as -> FieldScopes bound (ErasedArg j :: as)
  PastField : {0 gs : List Nat} -> {0 i : Nat} -> {0 vs : List Nat} -> {0 t : Normal vs} ->
              {0 b : Maybe (Fin (length gs))} -> {0 as : List (ArgKind gs)} ->
              (0 _ : length vs = bound) -> FieldScopes (S bound) as -> FieldScopes bound (Field i (vs ** t) b :: as)

argsAt : (as : List (ArgKind gs)) -> Vect (length as) Nat -> List (ArgKind gs)
argsAt [] [] = []
argsAt (a@(Param {}) :: as) (_ :: qs) = a :: argsAt as qs
argsAt (a@(ErasedArg (Binds _ _)) :: as) (_ :: qs) = a :: argsAt as qs
argsAt (ErasedArg (Unfixed _) :: as) (q :: qs) = ErasedArg (Unfixed q) :: argsAt as qs
argsAt (a@(ErasedArg Unread) :: as) (_ :: qs) = a :: argsAt as qs
argsAt (a@(Field {}) :: as) (_ :: qs) = a :: argsAt as qs

0 argsAtScopes : (as : List (ArgKind gs)) -> (qs : Vect (length as) Nat) -> FieldScopes b as -> FieldScopes b (argsAt as qs)
argsAtScopes [] [] ScopesEnd = ScopesEnd
argsAtScopes (Param {} :: as) (_ :: qs) (PastParam sc) = PastParam (argsAtScopes as qs sc)
argsAtScopes (ErasedArg (Binds _ _) :: as) (_ :: qs) (PastErased sc) = PastErased (argsAtScopes as qs sc)
argsAtScopes (ErasedArg (Unfixed _) :: as) (_ :: qs) (PastErased sc) = PastErased (argsAtScopes as qs sc)
argsAtScopes (ErasedArg Unread :: as) (_ :: qs) (PastErased sc) = PastErased (argsAtScopes as qs sc)
argsAtScopes (Field {} :: as) (_ :: qs) (PastField scope sc) = PastField scope (argsAtScopes as qs sc)

main : IO ()
main = printLn (length (argsAt (the (List (ArgKind [])) [Param 0, Field 1 ([] ** MkNormal) Nothing]) [5, 6]))
