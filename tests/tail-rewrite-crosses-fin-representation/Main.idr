-- case: one	1\n	1\n1:true\n1:true\n1:true\n1:true\n1\nTrue\n
-- case: zero	0\n	0\n0:false\n0:false\n0:false\n0:false\n0\nTrue\n
module Main

-- Trusted total equality rewrites in tail position whose source and target
-- cross distinct `Fin` representations (`Fin (plus (S Z) (S Z))` lowered to
-- `TBig` vs `Fin (S (S Z))` lowered to `TFin 2`), alongside same-width tail
-- controls. Tail lowering must defer every rewrite head (`Builtin.replace`
-- and `Builtin.rewrite__impl`) to transport coercion rather than emitting a
-- direct monomorphic call when the proof is trusted.

import Prelude
import Data.Fin
import Data.List.Views

%default total

narrowEq : plus (S Z) (S Z) = S (S Z)
narrowEq = Refl

widenEq : S (S Z) = plus (S Z) (S Z)
widenEq = Refl

sameBigEq : plus (S Z) (S Z) = plus (S Z) (S Z)
sameBigEq = Refl

sameFinEq : S (S Z) = S (S Z)
sameFinEq = Refl

mkBigFin : Bool -> Fin (plus (S Z) (S Z))
mkBigFin False = FZ
mkBigFin True  = FS FZ

mkFixedFin : Bool -> Fin (S (S Z))
mkFixedFin False = FZ
mkFixedFin True  = FS FZ

showBigPair : (Fin (plus (S Z) (S Z)), Bool) -> String
showBigPair (i, b) = show (finToNat i) ++ ":" ++ (if b then "true" else "false")

showFixedPair : (Fin (S (S Z)), Bool) -> String
showFixedPair (i, b) = show (finToNat i) ++ ":" ++ (if b then "true" else "false")

sameFinTail : Fin (S (S Z)) -> Fin (S (S Z))
sameFinTail x = replace {p = Fin} sameFinEq x

samePairTail : (Fin (plus (S Z) (S Z)), Bool) -> (Fin (plus (S Z) (S Z)), Bool)
samePairTail x = replace {p = \n => (Fin n, Bool)} sameBigEq x

narrowPairReplaceTail : (Fin (plus (S Z) (S Z)), Bool) -> (Fin (S (S Z)), Bool)
narrowPairReplaceTail x = replace {p = \n => (Fin n, Bool)} narrowEq x

narrowPairRewriteTail : (Fin (plus (S Z) (S Z)), Bool) -> (Fin (S (S Z)), Bool)
narrowPairRewriteTail x = rewrite sym narrowEq in x

widenPairReplaceTail : (Fin (S (S Z)), Bool) -> (Fin (plus (S Z) (S Z)), Bool)
widenPairReplaceTail x = replace {p = \n => (Fin n, Bool)} widenEq x

narrowClosReplaceTail : (Fin (plus (S Z) (S Z)) -> Nat) -> (Fin (S (S Z)) -> Nat)
narrowClosReplaceTail f = replace {p = \n => Fin n -> Nat} narrowEq f

-- The index is rebuilt by append, but every stored element keeps its bound.
backwards : {0 xs : List (Fin 2)} -> Data.List.Views.SnocList xs -> List Nat
backwards Empty = []
backwards (Snoc x _ rest) = finToNat x :: backwards rest

main : IO ()
main = do
  c <- getChar
  let flag = c == '1'
  let bigVal = mkBigFin flag
  let finVal = mkFixedFin flag
  putStrLn (show (finToNat (sameFinTail finVal)))
  putStrLn (showBigPair (samePairTail (bigVal, flag)))
  putStrLn (showFixedPair (narrowPairReplaceTail (bigVal, flag)))
  putStrLn (showFixedPair (narrowPairRewriteTail (bigVal, flag)))
  putStrLn (showBigPair (widenPairReplaceTail (finVal, flag)))
  putStrLn (show (narrowClosReplaceTail finToNat finVal))
  let rows : List (List (Fin 2)) = [[], [finVal], [finVal, FZ], [finVal, FS FZ]]
  printLn (all (\xs => backwards (snocList xs) == reverse (map finToNat xs)) rows)
