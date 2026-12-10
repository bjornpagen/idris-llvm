module Main

import Prelude

-- A record is held in place while what it keeps there fits the shape
-- budget, spread over the cell that holds it, and is a cell of its own past
-- it. Two such cells, each in a list as long as the input digit says (none
-- for 0): S, a record of 257 strings, is past the budget, so a cell of its
-- own, and R holds two; M holds 18 L, each a record of 15 strings within
-- the budget, so held in place, and M's cell holds their 270 strings; H
-- holds 16 M. Each list's last string is read back from its first cell,
-- and every cell is freed by its type's release.

data S = MkS String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String String

data R = MkR S S

data TF = EF | NF R TF

half : String -> S
half s = MkS s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s

mk : String -> R
mk s = MkR (half s) (half (s ++ "!"))

buildF : Int -> String -> TF
buildF k s = if k <= 0 then EF else NF (mk s) (buildF (k - 1) s)

countF : TF -> Int
countF EF = 0
countF (NF _ t) = 1 + countF t

lastOf : TF -> String
lastOf EF = ""
lastOf (NF (MkR _ (MkS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x)) _) = x

data L = MkL String String String String String String String String String String String String String String String

data M = MkM L L L L L L L L L L L L L L L L L L

data H = MkH M M M M M M M M M M M M M M M M

data TN = EN | NN H TN

leaf : String -> L
leaf s = MkL s s s s s s s s s s s s s s s

mid : String -> String -> M
mid s e = MkM (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf s) (leaf e)

high : String -> H
high s = MkH (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s s) (mid s (s ++ "?"))

buildN : Int -> String -> TN
buildN k s = if k <= 0 then EN else NN (high s) (buildN (k - 1) s)

countN : TN -> Int
countN EN = 0
countN (NN _ t) = 1 + countN t

deepest : TN -> String
deepest EN = ""
deepest (NN (MkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (MkM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (MkL _ _ _ _ _ _ _ _ _ _ _ _ _ _ x))) _) = x

main : IO ()
main = do
  c <- getChar
  let k = ord c - 48
  let s = the String (cast c)
  let flat = buildF k s
  printLn (countF flat + countF flat)
  putStrLn (lastOf flat)
  let nested = buildN k s
  printLn (countN nested + countN nested)
  putStrLn (deepest nested)
