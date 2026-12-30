-- expect-stdout: 4\n
module Main

import Prelude
import M

-- `h` runs four rounds from `Int`, its keys made in a module other than
-- the one that defines it: the program compiles, and prints the rounds.

main : IO ()
main = printLn (h Int 3 4)
