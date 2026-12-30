-- case: three	3\n	2\n1\n
-- case: two	2\n	1\n0\n
-- case: zero	0\n	0\n5\n
module Main

-- One monad's bind at one key, `(>>=)` at `Subset (Fin n) P` with
-- `P = \i => IsSucc (index i ws)`, reached from two binds whose
-- predicates Idris normalises apart: `weighted w` over a variable leaves
-- `weightsOf' w` stuck, and `weighted (MkWeights (2 :: ...))` reduces it to
-- the vector. Each key cuts the values its predicate names, so the two
-- keys read one predicate as two symbols of their own; a callee's
-- signature states none of them, so the closure each caller gives the
-- implementation's bind is of the type the callee takes. Each line is the
-- option a draw at the input picked.
--
-- A fuzzer found it: the frontend's module was refused at the Monad
-- Gen implementation, a closure cast between two keys' symbols.

import Prelude
import Control.Relation
import Data.DPair
import Data.Fin
import Data.Vect
import Data.Nat

record G a where
  constructor MkG
  run : Nat -> (a, Nat)

Functor G where
  map f (MkG g) = MkG (\t => let (x, t') = g t in (f x, t'))

Applicative G where
  pure x = MkG (\t => (x, t))
  MkG f <*> MkG g = MkG (\t => let (h, t1) = f t; (x, t2) = g t1 in (h x, t2))

Monad G where
  MkG g >>= k = MkG (\t => let (x, t1) = g t; MkG h = k x in h t1)

weightSum : Vect n Nat -> Nat
weightSum [] = 0
weightSum (w :: ws) = w + weightSum ws

data Weights : Nat -> Type where
  MkWeights : (ws : Vect n Nat) -> {auto 0 nonzero : IsSucc (weightSum ws)} -> Weights n

weightsOf' : Weights n -> Vect n Nat
weightsOf' (MkWeights ws) = ws

0 above : LTE (S k) w -> IsSucc w
above (LTESucc _) = ItIsSucc

mutual
  pickIn : (ws : Vect n Nat) -> Fin (weightSum ws) -> Subset (Fin n) (\i => IsSucc (index i ws))
  pickIn [] FZ impossible
  pickIn [] (FS _) impossible
  pickIn (w :: ws) r = pickFrom w ws reflexive r

  pickFrom : (u : Nat) -> {0 w : Nat} -> (ws : Vect n Nat) -> (0 _ : LTE u w) ->
             Fin (u + weightSum ws) -> Subset (Fin (S n)) (\i => IsSucc (index i (w :: ws)))
  pickFrom Z ws _ r = let Element i positive = pickIn ws r in Element (FS i) positive
  pickFrom (S _) _ left FZ = Element FZ (above left)
  pickFrom (S u) ws left (FS r) = pickFrom u ws (lteSuccLeft left) r

draw : (n : Nat) -> {auto 0 ok : IsSucc n} -> G (Fin n)
draw (S k) = MkG (\t => (restrict k (natToInteger t), t + 1))

weighted : (w : Weights n) -> G (Subset (Fin n) (\i => IsSucc (index i (weightsOf' w))))
weighted (MkWeights ws) = pickIn ws <$> draw (weightSum ws)

pickedWith : Weights n -> G Integer
pickedWith w = do
  i <- weighted w
  pure (natToInteger (finToNat i.fst))

fixedLiteral : Integer -> List Integer -> G Integer
fixedLiteral k small =
  let vs = Vect.fromList small
  in do i <- weighted (MkWeights (2 :: map (const 1) vs))
        case i.fst of
          FZ => pure k
          FS j => pure (natToInteger (finToNat j))

main : IO ()
main = do
  input <- getLine
  let t : Nat = cast input
  printLn (fst ((pickedWith (MkWeights [1, 2, 3])).run t))
  printLn (fst ((fixedLiteral 5 [7, 8]).run t))
