module Main

import Prelude
import Linear.Notation
import Data.So
import Array
import Linear.Vec

%default total

peek : {n : Nat} -> (1 _ : Vec n Int) -> Nat -> Res Int (const (Vec n Int))
peek a i = case choose (i < n) of
  Left inside => Vec.read a (natToFinLt i @{inside})
  Right _ => -1 # a

put : {n : Nat} -> (1 _ : Vec n Int) -> Nat -> Int -> Vec n Int
put a i x = case choose (i < n) of
  Left inside => Vec.write a (natToFinLt i @{inside}) x
  Right _ => a

-- Two reads agree before a write, even if another index was observed
-- in between. The write can alias the first index.
window : {n : Nat} -> (1 _ : Vec n Int) -> Nat -> Nat -> !* (Int, Int, Int, Int)
window a i j =
  let x # b = peek a i
      y # c = peek b j
      z # d = peek c i
      t # e = peek (put d j (y + 8)) i
      MkBang _ = Vec.freeze e
  in MkBang (x, y, z, t)

main : IO ()
main = do
  n <- getLine
  i <- getLine
  j <- getLine
  let v = withVec (cast n) (the Int 3) (\a => window (put a 1 7) (cast i) (cast j))
  printLn (unrestricted v)
