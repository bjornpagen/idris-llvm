-- stdin:
-- expect-stdout: prefix:True\nprefix:False\nfacts:2\nrec:True\n
module Main

-- Exercises:
-- 1. Dropping unused Refl-unified variable aliases around DecEq in recursive helpers
--    (prevents infinite specialization in `decPrefix`-style proofs).
-- 2. Nested DPair lambda masking idempotence + STerm alias + type-function relevance
--    with stuck `map DPair.fst` indices.

import Decidable.Equality
import Prelude

%default total

data Col : Nat -> Type where
  MkCol : Nat -> Col n

decCol : (a : Col n) -> (b : Col n) -> Dec (a = b)
decCol (MkCol x) (MkCol y) = case decEq x y of
  Yes Refl => Yes Refl
  No contra => No (\Refl => contra Refl)

data Prefix : List (Col n) -> List (Col n) -> Type where
  PNil : Prefix [] ys
  PCons : Prefix xs ys -> Prefix (x :: xs) (x :: ys)

decPrefix : (xs : List (Col n)) -> (ys : List (Col n)) -> Dec (Prefix xs ys)
decPrefix [] _ = Yes PNil
decPrefix (_ :: _) [] = No (\case PNil impossible; PCons _ impossible)
decPrefix (x :: xs) (y :: ys) = case decCol x y of
  No contra => No (\case PCons _ => contra Refl)
  Yes Refl => case decPrefix xs ys of
    Yes p => Yes (PCons p)
    No contra => No (\case PCons p => contra p)

SourceOf : Nat -> Type
SourceOf n = (k : Nat ** Col k)

OneFacts : List Nat -> Type
OneFacts _ = Int

RecBounded : List Nat -> Type
RecBounded [] = ()
RecBounded (_ :: xs) = (Int, RecBounded xs)

data Holds : Type -> Type where
  Holding : (0 _ : p) -> Holds p

checkRec : (xs : List Nat) -> Maybe (Holds (RecBounded xs))
checkRec [] = Just (Holding ())
checkRec (_ :: xs) = case checkRec xs of
  Nothing => Nothing
  Just (Holding r) => Just (Holding (0, r))

data ParamFacts : List Nat -> Type where
  MkFacts : (xs : List (k : Nat ** (c : Col k ** Int))) ->
            OneFacts (map DPair.fst xs) ->
            ParamFacts (map DPair.fst xs)

readFacts : {0 ks : List Nat} -> ParamFacts ks -> Int
readFacts (MkFacts xs n) = n + cast (length xs)

main : IO ()
main = do
  let c1 : Col 1 = MkCol 1
      c2 : Col 1 = MkCol 2
      ok1 = case decPrefix [c1] [c1, c2] of Yes _ => True; No _ => False
      ok2 = case decPrefix [c2] [c1, c2] of Yes _ => True; No _ => False
      pf : ParamFacts [1, 2] = MkFacts [(1 ** (MkCol 1 ** 10)), (2 ** (MkCol 2 ** 20))] 0
      okRec = case checkRec [1, 2] of Just (Holding _) => True; Nothing => False
  putStrLn ("prefix:" ++ show ok1)
  putStrLn ("prefix:" ++ show ok2)
  putStrLn ("facts:" ++ show (readFacts pf))
  putStrLn ("rec:" ++ show okRec)
