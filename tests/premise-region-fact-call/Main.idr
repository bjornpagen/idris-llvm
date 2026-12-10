module Main

-- A rewrite by an unproved equation of a call whose arguments are all
-- facts (`rewrite claim n 5 in fill 9`): what the call gives is stated at
-- the length the rewrite presumes, so it leaves the region presumed, and a
-- read past the five cells it really holds ends with the premise's crash,
-- where today it reads past them. The call is a local definition's, of the
-- vector's type: Idris's checker elaborating the rewrite against
-- `replicate 5 9` itself never returns.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

fivesOf : (n : Nat) -> Vect n Int
fivesOf n = rewrite claim n 5 in fill 9
  where
    fill : Int -> Vect 5 Int
    fill x = replicate 5 x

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
  let v = fivesOf 8
  case k of
    0 => printLn (index 1 v)
    _ => printLn (index 7 v)
