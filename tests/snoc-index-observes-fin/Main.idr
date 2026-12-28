-- expect: type
-- message: destination Fin bound
module Main

import Data.Fin

-- The child forwards xs, but the live cursor observes its length. The
-- destination bound cannot be recovered from an open append equation.
data Marked : List a -> Type where
  Start : Marked []
  Push : (x : a) -> (xs : List a) -> Fin (S (length xs)) -> Marked xs -> Marked (xs ++ [x])

partial
claim : (xs, ys : List Int) -> xs = ys
claim xs ys = claim xs ys

retag : (xs, ys : List Int) -> Marked xs -> Marked ys
retag xs ys row = replace {p = Marked} (claim xs ys) row

cursor : {0 xs : List Int} -> Marked xs -> Nat
cursor Start = Z
cursor (Push _ _ i _) = finToNat i

main : IO ()
main = do
  x <- ord <$> getChar
  let row = Push x [x] (FS FZ) (Push x [] FZ Start)
  printLn (cursor (retag [x, x] [x] row))
