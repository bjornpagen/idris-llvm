-- case: 0	0	220\n420\n1860\n
-- case: 3	3	370\n555\n2250\n
-- case: 9	9	778\n879\n3138\n
module Main

-- Lists, each bound by a `let` and read only inside closures. The
-- suspension's body reads its list twice and runs once, at the first of
-- two forces. The closure's body reads its list once and runs at each of
-- two calls, so it reads the list every time. The last closure builds and
-- forces a suspension of its list at each of its two calls. Every sum is
-- of the whole list.

import Prelude

build : Int -> List Int -> List Int
build 0 acc = acc
build n acc = build (n - 1) (n :: acc)

sumOnto : List Int -> Int -> Int
sumOnto [] acc = acc
sumOnto (x :: xs) acc = sumOnto xs (acc + x)

forcedTwice : Lazy Int -> Int
forcedTwice later = force later + force later

calledTwice : (Int -> Int) -> Int -> Int
calledTwice f k = f 0 + f k

main : IO ()
main = do
  c <- getChar
  let k : Int = cast (ord c - ord '0')
  let xs = build (10 + k) []
  let ys = build (20 + k) []
  let zs = build (30 + k) []
  printLn (forcedTwice (Delay (sumOnto xs 0 + sumOnto xs k)))
  printLn (calledTwice (\acc => sumOnto ys acc) k)
  printLn (calledTwice (\acc => forcedTwice (Delay (sumOnto zs acc))) k)
