-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Data.Buffer
import Data.Fin
import Rust.Finder
import System
import System.File.Buffer

%default total

readBytes : String -> IO (n ** SizedBuffer n)
readBytes path = do
  Right buf <- createBufferFromFile path | Left _ => die ("cannot read " ++ path)
  measure buf

position : Either BoundaryError (Maybe (Fin n)) -> Either BoundaryError String
position = map (maybe "absent" (show . finToNat))

main : IO ()
main = do
  [_, first, second] <- getArgs | _ => die "usage: find-zero FIRST SECOND"
  True <- verifyLoadedContract | False => die "Rust binding mismatch"
  (_ ** a) <- readBytes first
  (_ ** b) <- readBytes second
  Right result <- withFinder 0 (\h =>
    locate h a (\x, h1 =>
      locate h1 b (\y, h2 =>
        hitCount h2 (\count, h3 =>
          finishFinder h3 (position x, position y, count)))))
    | Left e => die (show e)
  let (x, y, count) = result
  Right u <- pure x | Left e => die (show e)
  Right v <- pure y | Left e => die (show e)
  Right k <- pure count | Left e => die (show e)
  putStrLn (u ++ ", " ++ v ++ " (matches = " ++ show k ++ ")")
