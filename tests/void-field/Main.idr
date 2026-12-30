-- expect-stdout: 3\n
module Main

import Prelude
import Prog

main : IO ()
main = printLn Prog.result
