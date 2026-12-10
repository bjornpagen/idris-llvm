module Main

-- A tree whose every node holds its one child in both of its fields: each
-- node is one cell two fields reference, so the release of its holder gives
-- up both references and frees it once, after the second. Built n deep and
-- dropped, it runs under the checked runtime, which ends a run that touches
-- a freed cell or returns with one still held; so the program prints its
-- depth and returns.

import Prelude

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

data Twice = Leaf | Node Twice Twice Int

build : Int -> Twice -> Twice
build 0 t = t
build n t = build (n - 1) (Node t t n)

depth : Twice -> Int -> Int
depth Leaf acc = acc
depth (Node l _ _) acc = depth l (acc + 1)

main : IO ()
main = do
  n <- readInt
  printLn (depth (build n Leaf) 0)
