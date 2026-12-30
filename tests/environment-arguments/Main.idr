-- expect-stdout: 1\nTrue\n(Just "1", Just "1")\nTrue\nNothing\nTrue\nJust "1"\nTrue\nJust "3"\nTrue\nJust ""\nTrue\nNothing\n
module Main

-- The process's arguments and environment, through base's System. The
-- harness passes no argument, so the arguments are the program's path
-- alone: their number is printed, never the path, which is where the
-- harness put the program. A variable the program sets reads back, twice,
-- each read a string the runtime keeps until the next environment
-- operation; a name the program unsets reads as Nothing, whether it was
-- set or not. Setting a set name without overwriting keeps its value, and
-- with it replaces it; a value may be empty. No value of the
-- host's environment is printed, and the program ends with no live cell.

import Prelude
import System

main : IO ()
main = do
  args <- getArgs
  printLn (length args)
  printLn !(setEnv "IDRIS_LLVM_T" "1" True)
  first <- getEnv "IDRIS_LLVM_T"
  second <- getEnv "IDRIS_LLVM_T"
  printLn (first, second)
  printLn !(unsetEnv "IDRIS_LLVM_T_UNSET")
  printLn !(getEnv "IDRIS_LLVM_T_UNSET")
  printLn !(setEnv "IDRIS_LLVM_T" "2" False)
  printLn !(getEnv "IDRIS_LLVM_T")
  printLn !(setEnv "IDRIS_LLVM_T" "3" True)
  printLn !(getEnv "IDRIS_LLVM_T")
  printLn !(setEnv "IDRIS_LLVM_T_EMPTY" "" True)
  printLn !(getEnv "IDRIS_LLVM_T_EMPTY")
  printLn !(unsetEnv "IDRIS_LLVM_T")
  printLn !(getEnv "IDRIS_LLVM_T")
