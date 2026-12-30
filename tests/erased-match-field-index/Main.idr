-- case: one-false	x\n\n	30\n
-- case: one-true	x\ny\n	20\n
-- case: zero	\n\n	10\n
module Main

import Prelude

-- An erased proof a constructor holds, matched under the match on the
-- runtime field that decides it: the tree tests MkBox's `i` and then
-- `p`, beside a default for the clauses after. Under `Z` the type `p`'s
-- binder declares, `IsV i [1, 2]` closed over what the match on `i` found,
-- is built with `First` alone, so the match takes `First` with no runtime
-- test; under `S` the tree names `Later` alone. Nothing here reads the
-- type the tree records at the match. The box is read off stdin, so no
-- call's argument is known.

data IsV : Nat -> List Nat -> Type where
  First : (tag : Nat) -> IsV Z (x :: xs)
  Later : IsV i xs -> IsV (S i) (x :: xs)

data Box : Type where
  MkBox : {i : Nat} -> (0 p : IsV i [1, 2]) -> Box

pick : Box -> Bool -> Nat
pick (MkBox (First t)) b = 10
pick (MkBox _) True = 20
pick (MkBox (Later _)) False = 30

isV : (i : Nat) -> (xs : List Nat) -> Maybe (IsV i xs)
isV Z (_ :: _) = Just (First 0)
isV (S k) (_ :: ys) = Later <$> isV k ys
isV _ [] = Nothing

main : IO ()
main = do
  first <- getLine
  second <- getLine
  let k = length first
  case isV k [1, 2] of
    Just p => printLn (pick (MkBox {i = k} p) (second /= ""))
    Nothing => printLn 0
