-- stdin: 5\n
-- expect-stdout: 26\n
module Main
data Box = MkBox Int Int | MkEmpty Int
bumpBox : (1 _ : Box) -> Box
bumpBox (MkBox a b) = MkBox (a + 1) b
bumpBox (MkEmpty a) = MkEmpty (a + 1)
readBox : Box -> Int
readBox (MkBox a b) = a + b
readBox (MkEmpty a) = a
main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  printLn (readBox (if n > 0 then bumpBox (MkBox n 20) else MkBox 0 0))
