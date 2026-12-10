module Main

-- A match on an unproved erased equality whose region applies a case
-- block, a local definition the frontend would make a join point outside
-- the region: no jump leaves the region, so the block is applied as a
-- value, its ghosts presumed, and what it gives leaves presumed; a read
-- past the one cell the vector holds ends with the premise's crash, where
-- today it reads past it.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

pick : Bool -> (0 prf : n = 3) -> Vect n Int -> Vect 3 Int
pick b Refl v = case b of
  True => v
  False => reverse v

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  k <- readNat
  let v = pick (k /= 1) (claim 1 3) [4]
  case k of
    0 => printLn (index 0 v)
    _ => printLn (index 2 v)
