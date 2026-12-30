-- case: 0	0	[1, 1, 1, 1, 1]\n
-- case: 4	4	[5, 13, 21, 29, 37]\n
-- case: no-input		[208, 622, 1036, 1450, 1864]\n
module Main

-- A top-level value that holds functions: a list of partial applications,
-- made by mapping over a filtered range. The program applies each to a
-- number it reads at run time.

import Prelude

scale : Int -> Int -> Int
scale k x = k * x + 1

odds : List Int
odds = filter (\k => k `mod` 2 == 1) [1 .. 9]

scalers : List (Int -> Int)
scalers = map scale odds

applyAll : List (Int -> Int) -> Int -> List Int
applyAll [] x = []
applyAll (f :: fs) x = f x :: applyAll fs x

main : IO ()
main = do
  c <- getChar
  printLn (applyAll scalers (cast (ord c - ord '0')))
