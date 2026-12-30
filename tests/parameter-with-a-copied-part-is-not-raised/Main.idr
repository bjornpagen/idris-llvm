-- stdin: 3\n
-- expect-stdout: [[1, 0, 3], [1, 0, 3], [0, 3], [3]]\n([1, 0, 3], 2)\n[[3, 7], [3, 7]]\n([3, 7], 5)\n
module Main

-- A parameter whose part is copied keeps no claim. `rounds` takes a box
-- and puts its items on a shelf each round; while the box is small it goes
-- on with a fresh box one item longer, and once it is not it goes on with
-- the same box. So in that branch the items, a part of the box, move into
-- the shelf while the box itself is passed on whole: the box lives on, and
-- the items take a reference of their own, a copy of a part of the box.
-- Main passes boxes it builds from what it reads, which nothing else
-- holds, and so does the other branch, so exclusivity reads the parameter
-- in a context that takes it exclusive; but a box one of whose parts was
-- copied is shared there too: its claim is never raised, and the copy
-- stays one of a part that claims nothing. The shelf holds the same items
-- twice. Main calls rounds from two places, so it stays a function whose
-- parameter exclusivity reads by calling context, rather than a loop of
-- main's; the count, the level and the items are words, so nothing but
-- the copy shares the box. Its near miss, parameter-whose-part-moves-is-
-- raised, makes the same calls with the same boxes and holds that their
-- claim is raised there, so this program's context is one that would.

import Prelude

record Box where
  constructor MkBox
  items : List Int
  level : Int

rounds : Int -> Box -> List (List Int) -> (List (List Int), Box)
rounds k b shelf =
  if k <= 0 then (shelf, b) else
  let shelf' = items b :: shelf
  in if level b > 1
       then rounds (k - 1) b shelf'
       else rounds (k - 1) (MkBox (level b :: items b) (level b + 1)) shelf'

main : IO ()
main = do
  line <- getLine
  let v : Int = cast line
  let (shelf, b) = rounds 4 (MkBox [v] 0) []
  printLn shelf
  printLn (items b, level b)
  let (shelf2, b2) = rounds 2 (MkBox [v, v + 4] 5) []
  printLn shelf2
  printLn (items b2, level b2)
