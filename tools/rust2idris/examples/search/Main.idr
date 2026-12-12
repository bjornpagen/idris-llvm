-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Data.Buffer
import Data.Fin
import Data.String
import Rust.Search
import System
import System.File.Buffer

%default total

search : {n : Nat} -> SizedBuffer n -> IO ()
search bytes = do
  Right hit <- findByte 0 bytes | Left e => die (show e)
  case hit of
    Nothing => putStrLn "no zero byte"
    Just i => putStrLn ("first zero at " ++ show (width (before bytes i)) ++ " of " ++ show n)

main : IO ()
main = do
  _ :: file :: args <- getArgs | _ => die "usage: first-zero PATH [BYTES]"
  True <- verifyLoadedContract | False => die "Rust binding mismatch"
  Right buf <- createBufferFromFile file | Left _ => die "cannot read input"
  (n ** bytes) <- measure buf
  case args of
    [] => search bytes
    [arg] => do
      Just k <- pure (parsePositive {a = Nat} arg) | Nothing => die "invalid prefix length"
      Right view <- takePrefix bytes k | Left e => die (show e)
      Just window <- pure view | Nothing => die "prefix exceeds file length"
      search (windowBytes window)
    _ => die "usage: first-zero PATH [BYTES]"
