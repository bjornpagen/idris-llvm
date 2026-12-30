-- case: empty		([Just v0, Nothing], T2)\n([Nothing, Just v1], \\t3/1)\n
-- case: three	abc\n	([Just v0, Nothing], T2)\n([Nothing, Just v1], \\t3/4)\n
module Main

-- Two pairs of implementations in one program: one the program fixes
-- (each implementation takes nothing at run time), and one made at run time
-- (one implementation takes its scope at run time).

import Prelude

data Var : List Nat -> Type where
  MkVar : Nat -> Var vs

data Tm : List Nat -> Type where
  V : Nat -> Tm vs
  L : Tm (0 :: vs) -> Tm vs

data Ty : List Nat -> Type where
  TV : Nat -> Ty vs

Show (Var vs) where
  show (MkVar n) = "v" ++ show n

Show (Ty vs) where
  show (TV n) = "T" ++ show n

{vs : _} -> Show (Tm vs) where
  show (V n) = "t" ++ show n ++ "/" ++ show (length vs)
  show (L b) = "\\" ++ show b

fixedPair : {vs : List Nat} -> List (Maybe (Var vs)) -> Ty vs -> String
fixedPair xs t = show (xs, t)

madePair : {vs : List Nat} -> List (Maybe (Var vs)) -> Tm vs -> String
madePair xs t = show (xs, t)

main : IO ()
main = do
  x <- getLine
  let vs = map (const 0) (unpack x)
  putStrLn (fixedPair {vs} [Just (MkVar 0), Nothing] (TV 2))
  putStrLn (madePair {vs} [Nothing, Just (MkVar 1)] (L (V 3)))
