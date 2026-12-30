-- stdin: 5\n
-- expect-stdout: 26\n
module Main
data IList = INil | ICons Int IList
data Box = MkBox Int IList
bumpBoxNested : (1 _ : Box) -> Box
bumpBoxNested (MkBox t (ICons x xs)) = MkBox t (ICons (x + 1) xs)
bumpBoxNested (MkBox t INil) = MkBox t INil
sumI : IList -> Int
sumI INil = 0
sumI (ICons x xs) = x + sumI xs
main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  let MkBox _ ys = bumpBoxNested (MkBox 1 (ICons n (ICons 20 INil)))
  printLn (sumI ys)
