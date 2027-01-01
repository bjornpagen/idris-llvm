-- case: 0	0	220\n420\n1860\n730\n
-- case: 3	3	370\n555\n2250\n1486\n
-- case: 9	9	778\n879\n3138\n1405\n
module Main

-- Lists, each bound by a `let` and read only inside closures. The
-- suspension's body reads its list twice and runs once, at the first of
-- two forces. The closure's body reads its list once and runs at each of
-- two calls, so it reads the list every time. The third closure builds and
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

-- Pass two lists through a closure, then a single list through another.
-- At 3 the first closure has two references to one list. Calling each
-- closure twice must leave every list intact through the second use.
both : Bool -> (Nat -> List (List Int)) -> Nat -> List (List Int)
both _ f Z = f 0
both keep f (S k) = if keep then f 0 ++ f k else f k

pair : Bool -> Nat -> List Int -> List Int -> List (List Int)
pair _ Z xs ys = [xs, ys]
pair keep (S k) xs ys = both keep (\j => pair keep j xs ys) k

one : Bool -> (Nat -> List (List Int)) -> Nat -> List (List Int)
one _ f Z = f 0
one keep f (S k) = if keep then f k ++ f 0 else f k

single : Bool -> Nat -> List Int -> List (List Int)
single _ Z xs = [xs]
single keep (S k) xs = one keep (\j => single keep j xs) k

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
  let keep = k == 3
  let rows = pair keep 2 xs (if keep then xs else ys) ++ single keep 2 zs
  printLn (sum (map (\row => sumOnto row 0) rows))
