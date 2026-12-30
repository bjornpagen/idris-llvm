-- stdin:
-- expect-stdout: 3\n
module Main

-- A walk given, erased, a listing of 2^64 cells (`Listed`) through an
-- erased `let`, as the frontend's own `nodesFromMain` gives its walk the
-- listing of every address. The walk only passes the listing on, to
-- itself, so nothing reads it, and nothing reads the let's variable
-- either: the let's value is never formed, which would write out every
-- cell of the listing, and the compile would never end.

import Prelude
import Listed

walk : (0 names : Listing) -> Nat -> Nat
walk names Z = 0
walk names (S k) = S (walk names k)

walkAll : Nat -> Nat
walkAll n = let 0 names = listing in walk names n

main : IO ()
main = printLn (walkAll 3)
