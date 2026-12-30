-- stdin: pin\n
-- expect-stdout: pin! [1, 2, 3]\npin! 6\n
module Main

-- A value made fresh, which nothing else holds, is put into an IORef and
-- read back twice. Its own reference moves into the IORef's one slot, so
-- nothing gives the value up while the slot holds it, whatever its type
-- claims of its sharing: a claim says the value was unshared, and the slot
-- now holds it. The checked runtime every program test runs on ends the
-- run as an internal error at a count on a freed cell, and at exit counts
-- every cell still held; each read gives the value back whole.

import Prelude
import Data.IORef

record Named where
  constructor MkNamed
  name : String
  marks : List Int

fresh : String -> Named
fresh w = MkNamed (w ++ "!") [1, 2, 3]

main : IO ()
main = do
  w <- getLine
  ref <- newIORef (fresh w)
  MkNamed n ms <- readIORef ref
  putStrLn (n ++ " " ++ show ms)
  MkNamed m ks <- readIORef ref
  putStrLn (m ++ " " ++ show (sum ks))
