-- case: 0	0\n	Left 0\n
-- case: 1	1\n	Right [2, 4]\n
-- case: 5	5\n	Right [10, 4]\n
-- case: minus-1	-1\n	Left (-1)\n
module Main
import Prelude

main : IO ()
main = do
  line <- getLine
  printLn (the (Either Int (List Int)) (for [cast line, 2] (\x => if x > 0 then Right (x * 2) else Left x)))
