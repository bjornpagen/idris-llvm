-- expect-stdout: []\n[]\n
module Main

import Data.Fin

%default total

-- Reducing Fin (S n) to Fin n rejects just the last inhabitant.
-- Distinguish that refusal from failing to construct the input.
valid : (n, i : Nat) -> Maybe (Fin n) -> Bool
valid n i Nothing = i == n
valid n i (Just k) = i < n && finToNat k == i

dynamic : Nat -> Nat -> Bool
dynamic n i = case natToFin i (S n) of
  Nothing => i > n
  Just k => valid n i (strengthen k)

-- Check the empty type, a singleton and a narrowing across a word boundary,
-- and the number below, within a byte and across its boundary.
fixed : Nat -> Bool
fixed i = empty && single && byte && below3 && below257
  where
    empty : Bool
    empty = case natToFin i 1 of
      Nothing => i > 0
      Just k => valid 0 i (strengthen k)
    single : Bool
    single = case natToFin i 2 of
      Nothing => i > 1
      Just k => valid 1 i (strengthen k)
    byte : Bool
    byte = case natToFin i 257 of
      Nothing => i > 256
      Just k => valid 256 i (strengthen k)
    below3 : Bool
    below3 = case natToFin i 3 of
      Nothing => i > 2
      Just FZ => i == 0
      Just (FS k) => S (finToNat k) == i
    below257 : Bool
    below257 = case natToFin i 257 of
      Nothing => i > 256
      Just FZ => i == 0
      Just (FS k) => S (finToNat k) == i

main : IO ()
main = do
  let indices = the (List Nat) [0..257]
  printLn (filter (not . fixed) indices)
  printLn (filter (\(n, i) => not (dynamic n i))
                  [(n, i) | n <- [0, 1, 2, 254, 255, 256], i <- indices])
