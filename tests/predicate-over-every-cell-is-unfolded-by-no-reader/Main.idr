-- stdin:
-- expect-stdout: 1\n
module Main

-- Subset's predicate is a position no runtime field reads: it types the
-- proof alone. Here it is a named definition over a listing of 2^64
-- cells (`Listed.doubled 64`), so a reader that unfolded it would write
-- every cell out and the compile would never end. The predicate keys
-- nothing and chooses nothing, so no reader of a type, an argument's
-- canonical form or a site's reading unfolds it; the program builds one
-- subset and takes it apart.

import Prelude
import Data.DPair
import Data.List.Elem
import Listed

0 Inside : Tag -> Type
Inside x = Elem x (doubled 64)

one : Subset Tag Inside -> Nat
one (Element _ _) = 1

main : IO ()
main = printLn (one (Element Tagged (complete Tagged)))
