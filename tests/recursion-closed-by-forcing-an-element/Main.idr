module Main

-- `scan` calls `allOf`, and `allOf` forces an element that is itself a `scan`:
-- a cycle that only the force closes.

allOf : List (Lazy Bool) -> Bool
allOf [] = True
allOf (b :: bs) = if b then allOf bs else False

lower : Char -> Bool
lower c = allOf [Delay (c >= 'a'), Delay (c <= 'z')]

scan : List Char -> Nat -> Bool
scan cs Z = True
scan [] (S k) = True
scan (c :: cs) (S k) = if lower c then scan cs k else False

word : String -> Bool
word s = allOf [Delay (s /= ""), Delay (scan (unpack s) (length s))]

main : IO ()
main = do
  s <- getLine
  printLn (word s)
