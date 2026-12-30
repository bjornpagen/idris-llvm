-- stdin: 1\n
-- expect-stdout: 3\n
module Main

import Prelude
import Data.DPair

-- A predicate written through a type alias and through what the alias
-- unfolds to is one index: `cellsFrom`'s signature gives `Unrec`'s
-- predicate over `List Nat`, the case block its `if` is lifted to over
-- `List Addr`, one type once `Addr` is unfolded.

Addr : Type
Addr = Nat

data T = Leaf Nat | Field Nat T

recs : T -> List Addr
recs (Leaf _) = []
recs (Field _ t) = recs t

record Rebuilt where
  constructor MkRebuilt
  template : T
  0 unrec : recs template = []

record Level where
  constructor MkLevel
  taken : Nat
  leaf : Nat

Unrec : Type
Unrec = Subset T (\t => recs t = [])

cellsFrom : (part : Unrec) -> Level -> Maybe Rebuilt -> (c : Nat) -> List Nat -> List Unrec
cellsFrom part l inner c [] = []
cellsFrom part l inner c (_ :: fs) =
  (if c == l.taken then onward inner else Element (Field c part.fst) part.snd) :: cellsFrom part l inner (S c) fs
  where
    onward : Maybe Rebuilt -> Unrec
    onward (Just r) = Element r.template r.unrec
    onward Nothing = Element (Leaf l.leaf) Refl

main : IO ()
main = do
  n <- getLine
  let cs = cellsFrom (Element (Leaf (cast n)) Refl) (MkLevel 1 2) Nothing 0 [1, 2, 3]
  printLn (length cs)
