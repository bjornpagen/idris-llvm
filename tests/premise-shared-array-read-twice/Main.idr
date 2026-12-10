module Main

-- An array rewritten to a length an unproved equation of lengths gives,
-- shared and read at two places: each read takes the array at the bare
-- type upstream's ops take, through the one presumption the array's
-- length rests on, so the array is held once however many read it; a read
-- past the array it really is ends the run with the premise's crash.

import Prelude
import Array

claim : (n, m : Nat) -> n = m
claim n m = claim n m

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

forged : {k : Nat} -> Vector k Int -> Vector 3 Int
forged ys = rewrite claim 3 k in ys

main : IO ()
main = do
  k <- readNat
  let ys = forged (fill ([<] :< k) (the Int 10))
  printLn (ys !! ([<] :< 0) + ys !! ([<] :< 2))
