-- case: 0	0\n	(0, 0)\n
-- case: 3	3\n	(5, 6)\n
-- case: 6	6\n	(42, 21)\n
module Main

import Prelude

data WList = WNil | WCons Int WList

buildW : Int -> WList -> WList
buildW n acc = if n <= 0 then acc else buildW (n - 1) (WCons n acc)

zipBump : WList -> (1 _ : WList) -> Bool -> WList
zipBump WNil ys _ = ys
zipBump (WCons _ _) WNil _ = WNil
zipBump (WCons a as) (WCons y ys) b =
  if b then WCons (a + y) (zipBump as ys b) else ys

sumW : Int -> WList -> Int
sumW acc WNil = acc
sumW acc (WCons x xs) = sumW (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  let other = buildW n WNil
  let res = zipBump other (buildW n WNil) (c > '4')
  printLn (sumW 0 res, sumW 0 other)
