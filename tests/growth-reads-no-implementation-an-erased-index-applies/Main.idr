-- expect-stdout: True\n(5, 0)\n
module Main

-- A site's box fixed by the site's constructor, and a site widened to the
-- box `widen` makes, as the frontend widens a definition's location to the
-- last place its clauses reach: the constructor's erased field is then
-- `max e end` at the pair's `Ord`, an index whose normal form applies the
-- pair's implementation. Nothing runs that index, so growth reads what it
-- names for its binders' types alone; the code that runs `widen` enters
-- the pair's implementation at the dictionaries it is given.

import Prelude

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

ends : Box -> (Int, Int)
ends (MkBox e) = e
ends NoBox = (0, 0)

main : IO ()
main = do
  printLn (isHere (widened (1, 2) (MkBox (3, 4)) Here))
  printLn (ends (widen (5, 0) (MkBox (3, 4))))
