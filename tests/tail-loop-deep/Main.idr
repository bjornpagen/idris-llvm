-- expect-stdout: 5000000050000000\n
module Main

import Prelude
import Prog

main : IO ()
main = printLn Prog.result
