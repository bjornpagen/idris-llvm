-- expect: elaboration, line 6
-- message: Main:6:16--6:17
module Main
import Prelude

-- A comment â‚¬ ÿþ
main : IO ()
main = printLn 1
