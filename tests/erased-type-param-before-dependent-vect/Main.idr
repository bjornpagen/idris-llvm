-- stdin: x\n
-- expect-stdout: u:x\ns:1-9\n
module Main

-- An erased type parameter of a polymorphic constructor (`List.(::)`, `MkPair`)
-- is a non-splitting `VarClause` whose `varRule` refines the element column's
-- type immediately. Keeping it in place lets coverage split the element before
-- a later dependent `Vect` indexed by a function of that element.

import Data.String
import Data.Vect
import Prelude

%default total

data SrfFn = SrfUnnest | SrfSeries

srfArity : SrfFn -> Nat
srfArity SrfUnnest = 1
srfArity SrfSeries = 2

srfsArityList : List (SrfFn, String) -> Nat
srfsArityList [] = Z
srfsArityList ((f, _) :: fs) = srfArity f + srfsArityList fs

calls : (fs : List (SrfFn, String)) -> Vect (srfsArityList fs) String -> List String
calls [] [] = []
calls ((SrfUnnest, tag) :: fs) (x :: xs) = (tag ++ ":" ++ x) :: calls fs xs
calls ((SrfSeries, tag) :: fs) (l :: h :: xs) = (tag ++ ":" ++ l ++ "-" ++ h) :: calls fs xs

main : IO ()
main = do
  c <- getChar
  let s = singleton c
  let out = calls [(SrfUnnest, "u"), (SrfSeries, "s")] [s, "1", "9"]
  traverse_ putStrLn out
