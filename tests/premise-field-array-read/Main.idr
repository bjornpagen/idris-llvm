module Main

-- A record holding an array, rewritten to a length an unproved equation of
-- lengths gives: the array read out of it is derived from the presumption,
-- so it is presumed in turn, and read at the bare type upstream's ops take
-- through that presumption, never off it; a read past the array it really
-- is ends the run with the premise's crash.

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

record Box (n : Nat) where
  constructor MkBox
  items : Vector n Int

boxed : {k : Nat} -> Box k -> Box 3
boxed b = rewrite claim 3 k in b

main : IO ()
main = do
  k <- readNat
  let b = boxed (MkBox (fill ([<] :< k) (the Int 10)))
  printLn (b.items !! ([<] :< 2))
