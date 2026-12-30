-- case: no-input		0\n[]\n[]\n[]\n[]\n[]\n
-- case: two	ab\n	2\n[2, 2]\n[195, 197]\n[195, 197]\n[-1, 197]\n[195, 197]\n
module Main

-- A value array whose elements are IORefs: the array holds each IORef as
-- its reference to mutable memory, the dual of an IORef holding a value
-- array as its buffer. `fill` makes every element the one IORef, so a
-- write through each element is read through the IORef itself and through
-- every element; `fromList` makes each element the IORef the list holds
-- there, so a write through an element is read through it and through the
-- list; `map` gives an array of the same IORefs, so a write through it is
-- read through the first; `update` gives an array with a fresh IORef in
-- one place, leaving the array it was made of as it was. The checked
-- runtime every program test runs on ends the run as an internal error at
-- a cell kept at exit or freed twice. Every extent is the length of the
-- line read, so the arrays are empty where the line is.

import Prelude
import Array
import Data.Fin
import Data.IORef

-- `step` at each position below `n`, in order.
positions : (n : Nat) -> (Fin n -> IO ()) -> IO ()
positions n step = go n
  where
    go : Nat -> IO ()
    go Z = pure ()
    go (S left) = do
      case natToFin (minus n (S left)) n of
        Just i => step i
        Nothing => pure ()
      go left

-- What each element holds, in order, read through the array.
contents : Array s (IORef Int) -> IO (List Int)
contents refs = traverse readIORef (toList refs)

main : IO ()
main = do
  line <- getLine
  let n = length line
  shared <- newIORef 0
  let same = fill [<n] shared
  positions n (\i => modifyIORef (same !! [<i]) (+ 1))
  printLn !(readIORef shared)
  printLn !(contents same)
  refs <- traverse (\c => newIORef (ord c)) (unpack line)
  let each = fromList refs
      again = map id each
  positions (length refs) (\i => modifyIORef (each !! [<i]) (* 2))
  positions (length refs) (\i => modifyIORef (again !! [<i]) (+ 1))
  printLn !(contents each)
  printLn !(traverse readIORef refs)
  fresh <- newIORef (-1)
  let one = case natToFin 0 (length refs) of
              Just i => update each [<i] fresh
              Nothing => each
  printLn !(contents one)
  printLn !(contents each)
