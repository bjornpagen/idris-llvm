-- stdin: 3\n0\n
-- expect-stdout: [2, 2, 1, 0]\n([1], 2)\n[5, 5]\n([3, 7], 5)\n
module Main

-- The near miss of parameter-with-a-copied-part-is-not-raised: the same
-- rounds over the same boxes, but no part of the box is copied while the
-- box lives. The shelf takes the box's level, a word, and the branch that
-- builds a fresh box leaves the old items with the old box, which dies
-- there. Main passes boxes it builds from what it reads, their items and
-- their level, so no box rounds is given is a constant an unrolled round
-- could make static data; nothing else holds them, and so do both
-- branches, whose fresh box is made of the level read, so exclusivity
-- reads the parameter in a context that takes it exclusive, and with no
-- reference taken of any of its cells, the box is unshared there: its
-- claim is raised, and the items die with it uncounted. Main calls rounds
-- from two places, so it stays a function whose parameter exclusivity
-- reads by calling context, rather than a loop of main's; the count, the
-- level and the items are words, so nothing else is counted in rounds.

import Prelude

record Box where
  constructor MkBox
  items : List Int
  level : Int

rounds : Int -> Box -> List Int -> (List Int, Box)
rounds k b shelf =
  if k <= 0 then (shelf, b) else
  let l = level b
      shelf' = l :: shelf
  in if l > 1
       then rounds (k - 1) b shelf'
       else rounds (k - 1) (MkBox [l] (l + 1)) shelf'

main : IO ()
main = do
  line <- getLine
  let v : Int = cast line
  start <- getLine
  let l : Int = cast start
  let (shelf, b) = rounds 4 (MkBox [v] l) []
  printLn shelf
  printLn (items b, level b)
  let (shelf2, b2) = rounds 2 (MkBox [v, v + 4] (l + 5)) []
  printLn shelf2
  printLn (items b2, level b2)
