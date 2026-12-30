-- expect-stdout: True\nTrue\n
module Main

-- A site's erased field `max e end` at the pair's Ord names the pair's
-- implementation, which growth reads there for its binders alone, at a node
-- no code is given to. An implementation's fields are its code's, written
-- where a visit reads its code: at that node they are not, so nothing the
-- order of List1 reads of the pair's superclass (its field 1) comes back
-- into the dictionaries the node is given, as the frontend's own widened
-- locations and List1 keys did.

import Prelude
import Data.List1

data Box = MkBox (Int, Int) | NoBox

data Site : Box -> Type where
  Here : {0 e : (Int, Int)} -> Site (MkBox e)
  Away : Site b

widen : (Int, Int) -> Box -> Box
widen end (MkBox e) = MkBox (max e end)
widen end NoBox = NoBox

widened : (end : (Int, Int)) -> (b : Box) -> Site b -> Site (widen end b)
widened end _ Here = Here
widened end _ Away = Away

isHere : Site b -> Bool
isHere Here = True
isHere Away = False

smaller : List1 (Int, Int) -> List1 (Int, Int) -> Bool
smaller x y = x < y

main : IO ()
main = do
  printLn (isHere (widened (1, 2) (MkBox (3, 4)) Here))
  printLn (smaller ((1, 2) ::: []) ((1, 3) ::: []))
