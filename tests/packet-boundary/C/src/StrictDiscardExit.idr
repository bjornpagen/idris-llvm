-- SPDX-License-Identifier: 0BSD
module StrictDiscardExit

import System
import System.File

%default covering

exitNine : IO Int
exitNine = do
  putStrLn "first-exit"
  ignore (fflush stdout)
  exitWith (ExitFailure 9)

discardThenZero : Int -> IO ()
discardThenZero _ = putStrLn "unreachable-after-exit"

main : IO ()
main = do
  x <- exitNine
  discardThenZero x
