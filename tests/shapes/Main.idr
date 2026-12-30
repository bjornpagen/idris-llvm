-- expect-stdout: 12042\n
module Main

import Prelude
import Prog

main : IO ()
main = printLn Prog.result
