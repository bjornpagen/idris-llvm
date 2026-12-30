-- expect-stdout: (False, 'c')\n(False, 'c')\n
module Main

-- A pair shown twice: each printLn's call is copied for the shape it
-- passes, a closure whose captures reach the place a crash in the show
-- would report at, a constant the key holds as it holds any other, and
-- the two calls' keys differ only in that place, so one copy serves both
-- and each call passes its own. The copy makes the place again where its
-- key holds it, and each call makes its place again where it passes one:
-- a place is a constant the dialect makes again from its value, as every
-- constant a key or a lift holds is.

import Prelude

main : IO ()
main = do
  printLn (False, 'c')
  printLn (False, 'c')
