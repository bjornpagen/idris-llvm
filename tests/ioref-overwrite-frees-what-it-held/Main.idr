-- expect-stdout: s1000\n
module Main

-- An IORef holding the one reference to a fresh string is written over a
-- thousand times, each time with another fresh string. Each write gives
-- back what the IORef held, and its drop frees it, so the run ends with no
-- cell held, which the checked runtime every program test runs on states
-- at exit (a cell kept, or freed twice, ends the run as an internal
-- error); the last string written is the one read back.

import Prelude
import Data.IORef

fresh : Int -> String
fresh k = "s" ++ show k

overwrite : IORef String -> Int -> IO ()
overwrite ref k =
  if k > 1000
    then pure ()
    else do
      writeIORef ref (fresh k)
      overwrite ref (k + 1)

main : IO ()
main = do
  ref <- newIORef (fresh 0)
  overwrite ref 1
  s <- readIORef ref
  putStrLn s
