-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
-- stdin: A
-- expect-stdout: 196\n
-- The result transfers an exclusive box, even when its child is shared.
module Main

import Data.IORef

data Child = NilC | ChildC Int Child
data Box = B Int Child
data Result = R Int Box

stepBox : (1 _ : Box) -> Box
stepBox (B n c) = B (n+1) c

use : (1 _ : Result) -> Box
use (R x b) = stepBox b

totalOf : Child -> Int
totalOf NilC = 0
totalOf (ChildC a b) = a + totalOf b

value : Box -> Int
value (B n c) = n + totalOf c

main : IO ()
main = do
  k <- getChar
  let n : Int = ord k
  ref <- newIORef NilC
  let c = ChildC n NilC
  let result = use (R n (B n c))
  writeIORef ref c
  printLn (value result + totalOf c)
