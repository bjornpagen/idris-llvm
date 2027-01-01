-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
module Main

import Data.IOArray
import Data.IORef

-- A functor that ignores its function and changes a visible payload.
data Count a = Seen Int

Functor Count where
  map _ (Seen n) = Seen (n + 3)

step : IORef Int -> IO Int
step r = do
  n <- readIORef r
  printLn n
  writeIORef r (n + 1)
  pure n

-- Constructing the function can fail before the action starts.
make : Int -> Int -> Int
make n = if 10 `div` n == 5 then (+ 100) else (+ 200)

-- Running the function can also fail even if its result is discarded.
discard : Int -> ()
discard n = if 12 `div` n == 1 then () else ()

walk : IORef Int -> Nat -> IO ()
walk r Z = pure ()
walk r (S k) = do
  ignore (step r)
  walk r k

main : IO ()
main = do
  c <- getChar
  let n = ord c - ord '0'
  r <- newIORef n
  let saved = map (+ 10) (step r)
  case c of
    '0' => map (make n) (step r) >>= printLn
    '1' => do a <- saved
              b <- saved
              printLn (a + b)
    '2' => map (make n) (step r) >>= printLn
    '3' => ignore (map discard (step r))
    '4' => walk r 2
    '5' => do let Seen x = map (make (n - 4)) (Seen n)
              printLn x
    '6' => do ignore (step r)
              printLn (1 `div` (n - 6))
    '7' => map (\x => discard (x - 7)) (step r)
    '8' => do arr <- the (IO (IOArray Int)) (newArray 1)
              ignore (writeArray arr 0 n)
              b <- map not (writeArray arr 1 0)
              printLn b
              printLn !(readArray arr 0)
    'A' => do x <- map (make (n - 17)) (step r)
              printLn x
    'B' => do x <- map (make (n - 16)) (step r)
              printLn x
    _ => pure ()
  printLn !(readIORef r)
