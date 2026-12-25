-- expect: elaboration, line 9
-- message: Main:9:9--9:10
module Main
import Prelude

-- Two literals of one bad byte each would both be read as U+FFFD, and be
-- proved equal, so a file that is not UTF-8 is refused at its first bad byte.

same : "ÿ" = "þ"
same = Refl

main : IO ()
main = printLn 1
