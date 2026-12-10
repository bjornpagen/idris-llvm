module Main

import Prelude

-- Text written into one builder across calls that run on frames: a call
-- of a function's own cycle that returns to it keeps what follows it on
-- idr-frames' stack, and the cycle's writer gives the builder it was
-- passed back through its base frame's slot. render writes ")" after its
-- own call; a tree's show recurses through the list's show, each
-- element's call taking the builder and returning to the writes after it.
-- Small and deep, each text is its levels' pieces in order.

data T = Leaf Int | Node (List T)

covering
Show T where
  show (Leaf n) = show n
  show (Node ts) = "Node " ++ show ts

grow : Nat -> T
grow Z = Leaf 0
grow (S k) = Node [grow k, Leaf 1]

render : Nat -> String
render Z = "."
render (S k) = "(" ++ render k ++ ")"

main : IO ()
main = do
  line <- getLine
  let n = integerToNat (cast line)
  printLn (grow n)
  putStrLn (render n)
