-- expect-stdout: 42\n
module Main

import Prelude
import Data.Evil

main : IO ()
main = printLn (double 21)
