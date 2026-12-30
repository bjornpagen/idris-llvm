-- expect-stdout: computed once\n21\n20\n
module Main

import Prelude
import Data.IORef

-- The refused program with the knot cut: the cell holds the value alone,
-- and the computation that gives it is held beside the cell, by the
-- record, which nothing writes after it is made. The cell's type reaches
-- only what the value does, an Int, so no cell can hold itself. Each
-- computation runs at most once, on its first demand.
record OnDemand a where
  constructor Cell
  given : IORef (Maybe a)
  computation : () -> IO a

onDemand : IO a -> IO (OnDemand a)
onDemand act = (\cell => Cell cell (\_ => act)) <$> newIORef Nothing

demand : OnDemand a -> IO a
demand d = do
  Nothing <- readIORef d.given
    | Just given => pure given
  given <- d.computation ()
  writeIORef d.given (Just given)
  pure given

main : IO ()
main = do
  base <- onDemand (do putStrLn "computed once"; pure (the Int 20))
  next <- onDemand (do n <- demand base; pure (n + 1))
  printLn !(demand next)
  printLn !(demand base)
