-- expect-stdout: 42\n5\n6\n12\n9\n(6, 6)\n9\n
module Main

import Prelude
import Data.Vect

-- Records whose field's type is computed from an erased parameter of
-- their type, as the frontend's cut keeps a stuck form only where its walk
-- asks for one (`Translate.Cut.CutArg`, `Translate.Closed.CutNormal`): the field is a `Maybe Int` where
-- the keeping is `Keeps` and nothing where it is `Drops`. Each keeping the
-- program gives lays the record out at what the field's type reduces to
-- there, and every function generic in the keeping, given a value of
-- `Keeper kp` that fixes it, is the function at each keeping it is given.

data Keeping = Keeps | Drops

KeptOf : Keeping -> Type -> Type
KeptOf Keeps a = Maybe a
KeptOf Drops _ = ()

data Keeper : Keeping -> Type where
  KeepingIt : Keeper Keeps
  DroppingIt : Keeper Drops

keptBy : Keeper kp -> Lazy (Maybe a) -> KeptOf kp a
keptBy KeepingIt s = s
keptBy DroppingIt _ = ()

record Arg (kp : Keeping) where
  constructor MkArg
  written : Int
  kept : KeptOf kp Int

argOf : Keeper kp -> Int -> Arg kp
argOf k n = MkArg n (keptBy k (Just (n * 2)))

keptValue : Arg Keeps -> Int
keptValue a = case a.kept of
  Just v => v
  Nothing => a.written

-- Every argument's written value, at whatever keeping.
writtens : List (Arg kp) -> Int
writtens [] = 0
writtens (a :: as) = a.written + writtens as

-- An argument for each number, at the keeping given.
argsOf : Keeper kp -> List Int -> List (Arg kp)
argsOf k [] = []
argsOf k (n :: ns) = argOf k n :: argsOf k ns

-- Values of a length, an erased fact of them, and what was kept beside
-- them at the keeping, as the cut's normal form holds the facts of how it
-- was cut, the term in normal form, and its stuck form where its keeping
-- keeps one (`Translate.Closed.CutNormal`).
record Normalised (kp : Keeping) (n : Nat) where
  constructor MkNormalised
  0 short : LTE n 3
  values : Vect n Int
  kept : KeptOf kp Int

-- The values with their sum kept, at the keeping given, in a computation.
normalised : Keeper kp -> (xs : Vect n Int) -> {auto 0 short : LTE n 3} -> IO (Normalised kp n)
normalised k xs = pure (MkNormalised short xs (keptBy k (Just (sum xs))))

orZero : Maybe Int -> Int
orZero (Just v) = v
orZero Nothing = 0

main : IO ()
main = do
  printLn (keptValue (argOf KeepingIt 21))
  printLn (argOf DroppingIt 5).written
  printLn (writtens (argsOf KeepingIt [1, 2, 3]))
  printLn (sum (map keptValue (argsOf KeepingIt [1, 2, 3])))
  printLn (writtens (argsOf DroppingIt [4, 5]))
  m <- normalised KeepingIt [1, 2, 3]
  printLn (orZero m.kept, sum m.values)
  d <- normalised DroppingIt [4, 5]
  printLn (sum d.values)
