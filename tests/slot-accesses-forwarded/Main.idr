-- case: 0	0\n	(-1, (0, 5))\n0!?\n
-- case: 7	7\n	(34, (21, 12))\n7!?\n
module Main

-- Accesses of one slot of an array of mutable memory in one function, with
-- only computation between, the world passed by hand as base's own array
-- code passes it, so no IO action's closure stands between them: a read
-- right after a write of its slot, which is the value written; a write
-- right after a write nothing read, which goes; a read still used after the
-- write right after it, whose later uses take what the write gives back;
-- and a string read, appended to and written back, rebuilt in its place.
-- Where memory becomes explicit each access is related once to the one
-- before it (forwarded or moved out, before references
-- are counted). What the program prints is what each access means; every
-- value is computed from the input, so no fold answers a read.

import Prelude
import Data.IOArray.Prims

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

-- Slot 0 written with n, read, written twice, read; slot 1 read, then
-- written, what it held still used.
words : ArrayData Int -> Int -> PrimIO Int
words a n w =
  let MkIORes _ w = prim__arraySet a 0 n w
      MkIORes x w = prim__arrayGet a 0 w
      MkIORes _ w = prim__arraySet a 0 (x * 2) w
      MkIORes _ w = prim__arraySet a 0 (x * 3) w
      MkIORes y w = prim__arrayGet a 0 w
      MkIORes p w = prim__arrayGet a 1 w
      MkIORes _ w = prim__arraySet a 1 (n + 5) w
  in MkIORes (x + y + p) w

-- The string slot 0 holds, with `s` after it.
grow : ArrayData String -> String -> PrimIO ()
grow a s w =
  let MkIORes t w = prim__arrayGet a 0 w
  in prim__arraySet a 0 (t ++ s) w

main : IO ()
main = do
  n <- readInt
  a <- primIO (prim__newArray 2 (n - 1))
  r <- primIO (words a n)
  s0 <- primIO (prim__arrayGet a 0)
  s1 <- primIO (prim__arrayGet a 1)
  printLn (r, s0, s1)
  b <- primIO (prim__newArray 1 (show n))
  primIO (grow b "!")
  primIO (grow b "?")
  t <- primIO (prim__arrayGet b 0)
  putStrLn t
