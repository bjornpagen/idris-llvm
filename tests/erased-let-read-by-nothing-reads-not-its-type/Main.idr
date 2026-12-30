-- stdin:
-- expect-stdout: 6\n
module Main

-- A walk given, erased, a listing of 2^64 cells through an erased `let`,
-- as the frontend's own `nodesFromMain` gives its walk the listing of
-- every address, with an erased accessibility proof whose type names the
-- listing (`Room`), as the frontend's `under` takes `acc`. The walk takes
-- the proof apart as `acc@(Access rec)`, which Idris writes as an erased
-- `let` of `acc` at that type, and passes `acc` on to itself, so nothing
-- reads it: nothing of that let is read, not even its type, so nothing
-- reads the listing, and the outer let's value is never formed, which
-- would write out every cell of the listing.

import Prelude
import Control.WellFounded
import Data.Nat
import Listed

0 Room : Listing -> Nat -> Nat
Room names n = n

walk : (0 names : Listing) -> (n : Nat) -> List Nat -> (0 acc : Accessible LT (Room names n)) -> Nat
walk names n [] acc = 0
walk names n (c :: cs) acc@(Access rec) = c + walk names n cs acc

walkAll : Nat -> Nat
walkAll k = let 0 names = listing in walk names 5 [k, 1, 2] (sizeAccessible _)

main : IO ()
main = printLn (walkAll 3)
