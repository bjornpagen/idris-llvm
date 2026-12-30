-- stdin:
-- expect-stdout: 0\n
module Main

-- A walk given, erased, a listing of 2^64 cells (`Listed`) through an
-- erased `let`, as the frontend's own `nodesFromMain` gives its walk the
-- listing of every address. The walk only passes the listing on, to
-- itself, so nothing reads it. The empty list the let's body builds
-- (`[<]`) keeps Idris's metavariable for its element type, applied to
-- every variable in scope, the let's among them; the solution reads none
-- of them, so nothing reads the let's variable either: the let's value is
-- never formed, which would write out every cell of the listing, and the
-- compile would never end.

import Prelude
import Data.Fin
import Listed

record Found (k : Nat) where
  constructor MkFound
  done : SnocList (Fin (S k))

count : SnocList a -> Nat
count [<] = 0
count (sx :< _) = S (count sx)

walk : (0 names : Listing) -> Nat -> Found k -> Found k
walk names Z found = found
walk names (S j) found = walk names j found

walkAll : Nat -> Nat
walkAll n = let 0 names = listing in case walk names n (MkFound {k = 3} [<]) of
  MkFound d => count d

main : IO ()
main = printLn (walkAll 3)
