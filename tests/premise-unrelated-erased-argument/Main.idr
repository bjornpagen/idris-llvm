module Main
import Prelude
import Data.IOArray.Prims

-- The erased labels say nothing about the index.
labels : List String
labels = labels

position : (0 tags : List String) -> Int -> Int
position _ index = index

main : IO ()
main = do
  raw <- getLine
  let n = the Int (cast raw)
  a <- primIO (prim__newArray n (the Int 7))
  printLn !(primIO (prim__arrayGet a (position labels n)))
