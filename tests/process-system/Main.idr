-- expect: process, line 11
-- message: System.system
module Main

import Prelude
import System

-- System.system is refused. The supported pipe API collects the child
-- process output and exit status through System.run.
shell : IO Int
shell = system "true"

main : IO ()
main = printLn !shell
