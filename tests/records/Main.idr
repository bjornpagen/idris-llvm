-- expect-stdout: 1406\n
module Main

import Prelude
import Prog

main : IO ()
main = printLn Prog.result
