-- expect: cycle, line 24
-- message: Main.Need
module Main

import Prelude
import Data.IORef

-- A value computed on its first demand, its cell holding what its
-- computation is: still to run, or run, with the value it gave. A
-- computation is a closure, which holds what it captures, and the second
-- one here captures the first value on demand, whose cell is of the same
-- type. An IORef is a cell written after it is made, so by its type this
-- cell can hold a computation that holds the cell: a knot that counting
-- would never free, and the type is refused. Base's newIORef makes the
-- IORef, so the refusal is at the first place in the source that builds a
-- value of a type on the cycle: the pending computation onDemand makes.
data Need a = Pending (() -> IO a) | Ran a

record OnDemand a where
  constructor Cell
  need : IORef (Need a)

onDemand : IO a -> IO (OnDemand a)
onDemand act = Cell <$> newIORef (Pending (\_ => act))

demand : OnDemand a -> IO a
demand d = do
  Pending act <- readIORef d.need
    | Ran given => pure given
  given <- act ()
  writeIORef d.need (Ran given)
  pure given

main : IO ()
main = do
  base <- onDemand (do putStrLn "computed once"; pure (the Int 20))
  next <- onDemand (do n <- demand base; pure (n + 1))
  printLn !(demand next)
  printLn !(demand base)
