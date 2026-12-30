-- stdin: 1\n
-- expect-stdout: 9\n
module Main

import Prelude
import Data.DPair

-- A function and its eta-expansion are one index: Idris solves the
-- implicit `q` of `mapE step` as `\y => dec y`, where `use`'s type names
-- `dec` itself, and its conversion takes the two as one.

data Tag = A | B

record ByE (decodedBy : Nat -> Tag) where
  constructor MkByE
  vals : List Nat

mapE : {0 q, p : Nat -> Tag} -> ((x : Nat) -> Subset Nat (\y => q y = p x)) -> ByE p -> ByE q
mapE f (MkByE vs) = MkByE (map (\x => fst (f x)) vs)

dec : Nat -> Tag
dec _ = A

step : (x : Nat) -> Subset Nat (\y => dec y = dec x)
step x = Element (S x) Refl

use : ByE Main.dec -> Nat
use (MkByE vs) = sum vs

main : IO ()
main = do
  n <- getLine
  let b = mapE step (MkByE {decodedBy = dec} [cast n, 2, 3])
  printLn (use b)
