-- case: empty		[1, 1, 1, 1, 1, 1, 0, 1]\n[]\n
-- case: one	a\n	[3, 3, 3, 3, 3, 3, 1, 1]\n[]\n
-- case: two	ab\n	[4, 4, 4, 4, 4, 4, 2, 1]\n[]\n
module Main

import Data.Fin
import Data.Vect

%default total

-- Dependent Vect (S k) refinement meeting open Fin (S k) joins across
-- map, case, Fin 2, four neighbors, reversed sums, aliases, and erased force.

try : Nat -> Either Nat Nat
try Z = Left 0
try n = Right n

pickMap : Vect (S k) Nat -> Either Nat (Fin (S k), Nat)
pickMap [s] = map (\bs => (FZ, bs)) (try s)
pickMap (_ :: t :: rest) = case pickMap (t :: rest) of Left e => Left e; Right (j, v) => Right (FS j, v)

pickCase : Vect (S k) Nat -> Either Nat (Fin (S k), Nat)
pickCase [s] = case try s of Left e => Left e; Right v => Right (FZ, v)
pickCase (_ :: t :: rest) = case pickCase (t :: rest) of Left e => Left e; Right (j, v) => Right (FS j, v)

pickTwo : Vect (S k) Nat -> Either Nat (Fin (S k), Nat)
pickTwo [s] = map (\bs => (FZ, bs)) (try s)
pickTwo [_, t] = map (\bs => (FS FZ, bs)) (try t)
pickTwo (_ :: t :: u :: rest) = map (\(j, v) => (FS j, v)) (pickTwo (t :: u :: rest))

pickRev : Vect (S k) Nat -> Either (Fin (S k), Nat) Nat
pickRev [s] = case try s of Left e => Right e; Right v => Left (FZ, v)
pickRev (_ :: t :: rest) = case pickRev (t :: rest) of Left (j, v) => Left (FS j, v); Right e => Right e

pickAlias : Either Nat (Fin 1, Nat) -> Vect (S k) Nat -> Either Nat (Fin (S k), Nat)
pickAlias c [_] = c
pickAlias c (_ :: t :: rest) = map (\(j, v) => (FS j, v)) (pickAlias c (t :: rest))

narrow1 : Vect (S k) Nat -> Either Nat (Fin (S k), Nat) -> Either Nat (Fin 1, Nat)
narrow1 [_] r = r
narrow1 _ _ = Left 0

pickNat : Vect (S k) Nat -> Either Nat (Nat, Nat)
pickNat [s] = map (\bs => (Z, bs)) (try s)
pickNat (_ :: t :: rest) = map (\(j, v) => (S j, v)) (pickNat (t :: rest))

pickPair : Vect (S k) Nat -> (Fin (S k), Nat)
pickPair [s] = (FZ, s)
pickPair (_ :: t :: rest) = let (j, v) = pickPair (t :: rest) in (FS j, v)

pickBare : Vect (S k) Nat -> Fin (S k)
pickBare [_] = FZ
pickBare (_ :: t :: rest) = FS (pickBare (t :: rest))

pickUnref : Vect (S k) Nat -> (Fin (S k), Nat)
pickUnref (s :: _) = (FZ, s)

data Forced : Nat -> Type where
  FZ0 : Forced Z
  FS0 : Forced (S n)

readForced : (n : Nat) -> (0 _ : Forced n) -> Nat
readForced Z FZ0 = 1
readForced (S _) FS0 = 2
readForced _ _ = 99

score : Either Nat (Fin n, Nat) -> Nat
score = either (const 0) (\(j, v) => finToNat j + v)

scoreRev : Either (Fin n, Nat) Nat -> Nat
scoreRev = either (\(j, v) => finToNat j + v) (const 0)

checkLen : Nat -> Nat -> Bool
checkLen h n =
  let v = h :: replicate n 2
      e = case n of Z => if h == 0 then 0 else h; S k => S k + 2
      c : Either Nat (Fin 1, Nat) = if h == 0 then Left 0 else Right (FZ, h)
      p = pickPair v; u = pickUnref v
  in score (pickMap v) == e && score (pickCase v) == e && score (pickTwo v) == e && scoreRev (pickRev v) == e
     && score (pickAlias c v) + score c == (if h == 0 then 0 else (n + h) + h)
     && (if n == 0 then score (narrow1 v (pickMap v)) == e else True)
     && either (const 0) (uncurry (+)) (pickNat v) == e && finToNat (fst p) + snd p == (if n == 0 then h else n + 2)
     && finToNat (pickBare v) == n && finToNat (fst u) + snd u == h
     && readForced n (case n of Z => FZ0; S _ => FS0) == (if n == 0 then 1 else 2)

runLine : List Nat -> List Nat
runLine xs =
  let v = fromList (1 :: xs); p = pickPair v; u = pickUnref v
  in [score (pickMap v), score (pickCase v), score (pickTwo v), scoreRev (pickRev v),
      either (const 0) (uncurry (+)) (pickNat v), finToNat (fst p) + snd p, finToNat (pickBare v), finToNat (fst u) + snd u]

main : IO ()
main = do
  line <- getLine
  printLn (runLine (map (const 2) (unpack line)))
  printLn (filter (\(h, k) => not (checkLen h k)) (the (List (Nat, Nat)) [(h, k) | h <- [0, 1, 5], k <- [0..8]]))
