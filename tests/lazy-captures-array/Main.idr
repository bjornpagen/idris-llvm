-- case: 1	1	10\n20\n60\n
-- case: 5	5	10\n4\n12\n
module Main

-- Suspensions that capture a value array. The second action of `>>` is
-- `Lazy`, and `late` is a delayed Int forced twice, so each is a cell that
-- holds the array as its buffer, and `late`'s force moves it out of the
-- cell; each label's code takes it as the array it is. Each divides by
-- the input, so each may crash, and each stays a suspension until it is
-- forced.

import Prelude
import Array

main : IO ()
main = do
  c <- getChar
  let k = cast {to = Int} (ord c - 48)
  let v = the (Vector 3 Int) (fromList [10, 20, 30])
  let late = the (Lazy Int) (Delay ((v !! [<2]) `div` k))
  printLn (v !! [<0])
  printLn ((v !! [<1]) `div` k)
  printLn (force late + force late)
