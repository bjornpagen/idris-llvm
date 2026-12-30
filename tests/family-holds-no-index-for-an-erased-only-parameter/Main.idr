-- case: 0	0\n	0\n
-- case: 5	5\n	5\n
module Main

-- A parameter that types only an erased argument chooses nothing, so its
-- family holds no index for it: `Ref`'s label types only the erased `x`.
-- The value `MkRef` builds and the one `pure`'s signature states are then
-- of one type, however each reading writes the label (here the universe,
-- which the key of `pure`'s instance writes whole and a constructor's
-- reading does not write at all); were the label an index, the two would
-- be two indices and the module would not verify.

import Prelude
import Data.IORef

data Ref : (l : label) -> Type -> Type where
  MkRef : IORef a -> Ref x a

newRef : (x : label) -> t -> IO (Ref x t)
newRef x val = do
  ref <- newIORef val
  pure (MkRef ref)

data Ctxt : Type where

get : (0 x : label) -> Ref x a -> IO a
get x (MkRef ref) = readIORef ref

main : IO ()
main = do
  line <- getLine
  r <- newRef Ctxt (the Nat (cast line))
  v <- get Ctxt r
  printLn v
