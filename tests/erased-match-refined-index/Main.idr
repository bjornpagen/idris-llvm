-- case: four	xxxx\n	out of range\n
-- case: one	x\n	[1, 9, 3]\n[1]\n
-- case: zero		[9, 2, 3]\n[9]\n
module Main

import Prelude

-- An erased proof whose constructor a runtime index fixes (the shape of
-- the checker's `updateLocal`): the tree matches the runtime index first,
-- and under each of its alternatives the proof, whose type the index's
-- constructor refined, beside a default for the last clause. Under `Z`
-- only `First` builds a proof of the refined type, under `S` only
-- `Later`, so each match takes that constructor's alternative and never
-- the default. The index is read off stdin.

%default total

data IsV : Nat -> List Nat -> Type where
  First : IsV Z (x :: xs)
  Later : IsV i xs -> IsV (S i) (x :: xs)

-- The list with its element at `i` replaced by `v`; one too short is
-- unchanged.
update : (i : Nat) -> (0 p : IsV i xs) -> List Nat -> Nat -> List Nat
update Z First (_ :: ys) v = v :: ys
update (S k) (Later p) (y :: ys) v = y :: update k p ys v
update _ _ ys v = ys

isV : (i : Nat) -> (xs : List Nat) -> Maybe (IsV i xs)
isV Z (_ :: _) = Just First
isV (S k) (_ :: ys) = Later <$> isV k ys
isV _ [] = Nothing

-- The element at the input's length replaced, in the list and in one cut
-- after its first element.
main : IO ()
main = do
  line <- getLine
  let i = length line
  let xs = [1, 2, 3]
  case isV i xs of
    Just p => do
      printLn (update i p xs 9)
      printLn (update i p [1] 9)
    Nothing => putStrLn "out of range"
