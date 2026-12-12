-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Data.Buffer
import Data.Fin
import Rust.Search
import System
import System.File.Buffer

%default total

main : IO ()
main = do
  [_, file] <- getArgs | _ => die "usage: first-zero PATH"
  True <- verifyLoadedContract | False => die "Rust binding mismatch"
  Right buf <- createBufferFromFile file | Left _ => die "cannot read input"
  (n ** bytes) <- measure buf
  Right hit <- findByte 0 bytes | Left e => die (show e)
  case hit of
    Nothing => putStrLn "no zero byte"
    Just i => do
      let prefixBytes = before bytes i
      putStrLn ("first zero at " ++ show (width prefixBytes) ++ " of " ++ show n)
