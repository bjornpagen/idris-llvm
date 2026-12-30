-- stdin: 3\n
-- expect-stdout: 3\n
module Main

import Prelude
import Data.Fin

-- A field whose type holds no reference, read through its projection: the
-- projection gives it at its result's view, `Fin ?`, a reindex of words
-- that hold no reference, which is static data and stands at the once its
-- result asks with no cast between.

capacity : Nat -> Nat
capacity n = power 2 n

Address : Type
Address = Fin (capacity 8)

record Placement where
  constructor MkPlacement
  index : Int
  address : Address

placed : Int -> Placement
placed i = MkPlacement i (restrict (capacity 8 `minus` 1) (cast i))

main : IO ()
main = do
  n <- getLine
  let p = placed (cast n)
  printLn (finToNat p.address)
