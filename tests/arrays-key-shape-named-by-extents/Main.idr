-- expect-stdout: 9\n20\n12\n15\n6\n
module Main

import Prelude
import Array

-- An array one axis longer than the extents a function is given, of a
-- shape its type names only through `Extents f`: the instance is keyed by
-- the rank of `f`, so each call's array has its type. `widened` builds it
-- directly, and `rows` in a case block of its own. `cells` recurs on the
-- extents, each call at a shape the match binds, whose rank no call fixes
-- and no array needs.

widened : Extents f -> Int -> Int
widened fe s = sum (tabulate (fe :< 2) (\(_ :< j) => s + cast (finToNat j)))

rows : Extents f -> Int -> Int
rows fe s = case s of
  0 => 0
  _ => sum (tabulate (fe :< 3) (\_ => s))

cells : Extents f -> Int
cells [<] = 1
cells (fe :< n) = cells fe * cast n

main : IO ()
main = do
  printLn (widened [<3] 1)
  printLn (widened [<2, 2] 2)
  printLn (rows [<4] 1)
  printLn (rows [<] 5)
  printLn (cells [<2, 3])
