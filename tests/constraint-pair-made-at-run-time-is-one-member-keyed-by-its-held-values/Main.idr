-- case: empty		([Just v0, Nothing], \\t3/1)\n
-- case: three	abc\n	([Just v0, Nothing], \\t3/4)\n
module Main

-- A pair of two implementations, a tuple of constraints, one of them an
-- implementation over a scope that takes the scope at run time, so the
-- pair is made at run time: Idris builds the tuple with the pair's
-- constructor, which makes one member of the pair's choice keyed by the
-- values it holds, as the implementation over the scope alone is, and the
-- pair's own implementation takes it apart by the pair's projections.

import Prelude

data Var : List Nat -> Type where
  MkVar : Nat -> Var vs

data Tm : List Nat -> Type where
  V : Nat -> Tm vs
  L : Tm (0 :: vs) -> Tm vs

Show (Var vs) where
  show (MkVar n) = "v" ++ show n

{vs : _} -> Show (Tm vs) where
  show (V n) = "t" ++ show n ++ "/" ++ show (length vs)
  show (L b) = "\\" ++ show b

describe : {vs : List Nat} -> List (Maybe (Var vs)) -> Tm vs -> String
describe xs t = show (xs, t)

main : IO ()
main = do
  x <- getLine
  putStrLn (describe {vs = map (const 0) (unpack x)} [Just (MkVar 0), Nothing] (L (V 3)))
