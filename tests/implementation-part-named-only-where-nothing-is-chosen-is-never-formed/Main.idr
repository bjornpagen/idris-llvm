-- stdin: abc\n
-- expect-stdout: 3\n
module Main

-- An implementation made by a definition given, erased, a listing of 2^64
-- cells (`Listed`) that names a run-time value of the caller (`listingOf
-- x`), whose type names the listing only where nothing is chosen:
-- `Marked`'s `l` types only an erased field. So no key holds the listing,
-- nothing forms it, which would write out every cell, and the compile ends
-- at once.

import Prelude
import Listed

record Marked (l : Listing) where
  constructor MkMarked
  n : Nat
  0 same : l = l

interface Count a where
  count : a -> Nat

[marked] Count (Marked l) where
  count m = m.n

listingOf : Nat -> Listing
listingOf _ = listing

counted : Nat -> Nat
counted x = count @{marked {l = listingOf x}} (MkMarked {l = listingOf x} x Refl)

main : IO ()
main = do
  line <- getLine
  printLn (counted (length line))
