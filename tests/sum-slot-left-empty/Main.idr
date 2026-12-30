-- case: empty	0\n	empty\n
-- case: held	21\n	42\n
-- case: other	1\n	other\n
module Main

import Prelude

-- A sum held in place, one constructor of which holds an Integer: the
-- others leave that word empty, and a value of them dies as any other
-- does, its words each counted as their slot's kind says. So the empty
-- word is a word of its slot's kind that holds nothing: a big's small 0,
-- never the null word, which a big's count reads as a bignum's address.
-- The line read picks the constructor, so no fold knows which one dies.
data Slot = Empty | Other | Held Integer

slot : Int -> Slot
slot 0 = Empty
slot 1 = Other
slot k = Held (cast k)

describe : Slot -> String
describe Empty = "empty"
describe Other = "other"
describe (Held n) = show (n * 2)

main : IO ()
main = do
  line <- getLine
  putStrLn (describe (slot (cast line)))
