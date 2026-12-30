-- case: empty		Nothing\nJust 4\nNothing\n
-- case: three	abc\n	Just 3\nJust 4\nNothing\n
module Main

-- A view of a runtime term indexed by that term, matched in a `with`
-- block whose clauses also match the term's own shape, two levels deep:
-- one view constructor fixes the shape by its index, over erased parts of
-- its own; the other's erased index is the term itself, and Idris's tree
-- takes that index apart under it, which is the term, a runtime value.

import Prelude

data Kind = Func | DataCon Nat Nat

data Tm : List Nat -> Type where
  Ref : (fc : Nat) -> Kind -> String -> Tm vs
  App : (fc : Nat) -> Tm vs -> Tm vs -> Tm vs
  Prim : (fc : Nat) -> Integer -> Tm vs

data Natural : Nat -> Tm vs -> Type where
  HeldCount : (fc : Nat) -> (n : String) -> (i : Integer) -> (0 _ : (i >= 1) = True) ->
              Natural ctx (App fc (Ref rfc Func n) (Prim pfc i))
  AsWritten : Natural ctx t

heldIn : (ctx : Nat) -> (fc : Nat) -> (n : String) -> (i : Integer) -> Natural ctx (App fc (Ref rfc Func n) (Prim pfc i))
heldIn ctx fc n i with (i >= 1) proof positive
  heldIn ctx fc n i | True = HeldCount fc n i positive
  heldIn ctx fc n i | False = AsWritten

naturalView : (ctx : Nat) -> (t : Tm vs) -> Natural ctx t
naturalView ctx (App fc (Ref rfc Func n) (Prim pfc i)) = heldIn ctx fc n i
naturalView ctx t = AsWritten

successorRun : (ctx : Nat) -> (t : Tm vs) -> Maybe Nat
successorRun ctx t with (naturalView ctx t)
  successorRun ctx (App _ (Ref _ Func _) (Prim _ _)) | HeldCount fc _ i positive = Just (cast i)
  successorRun ctx (App _ f@(Ref _ (DataCon _ _) s) a) | AsWritten = Just (length s)
  successorRun ctx _ | AsWritten = Nothing

main : IO ()
main = do
  x <- getLine
  let n = cast (length x)
  printLn (successorRun {vs = []} 0 (App 0 (Ref 1 Func "make") (Prim 2 n)))
  printLn (successorRun {vs = []} 0 (App 0 (Ref 1 (DataCon 1 1) "succ") (Prim 2 n)))
  printLn (successorRun {vs = []} 0 (Prim 3 n))
