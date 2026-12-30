-- expect-stdout: (True, False)\nTrue\n(True, (True, False))\n(True, False)\n(True, (True, False))\n(LT, (GT, EQ))\n(True, False)\n(True, False)\n(9, "apple")\n(GT, LT)\n(GT, EQ)\n[GT, EQ, LT]\n(True, False)\n(GT, GT)\n(GT, True)\n(4, 'z')\n[5, 4, 3, 1, 1]\n(True, (True, False))\n(LT, (EQ, GT))\n(False, (True, (True, False)))\nhearts diamonds\nclubs diamonds hearts spades\nspades hearts diamonds clubs\n(True, (True, (GT, GT)))\n("1.0", ("nan", False))\n(LT, (LT, (GT, True)))\n(GT, (LT, (LT, 127)))\n
module Main

-- Every run-time export of Prelude.EqOrd across prelude types, Suit (MkEq/MkOrd), Reverse, and IEEE edges.

import Prelude

data Suit = Clubs | Diamonds | Hearts | Spades

rank : Suit -> Int
rank Clubs = 0
rank Diamonds = 1
rank Hearts = 2
rank Spades = 3

showSuit : Suit -> String
showSuit Clubs = "clubs"
showSuit Diamonds = "diamonds"
showSuit Hearts = "hearts"
showSuit Spades = "spades"

showSuits : List Suit -> String
showSuits [] = ""
showSuits [s] = showSuit s
showSuits (s :: ss) = showSuit s ++ " " ++ showSuits ss

suitEq : Eq Suit
suitEq = MkEq (\x, y => rank x == rank y) (\x, y => rank x /= rank y)

suitOrd : Ord Suit
suitOrd = MkOrd @{suitEq} (\x, y => compare (rank x) (rank y)) (\x, y => rank x < rank y)
  (\x, y => rank x > rank y) (\x, y => rank x <= rank y) (\x, y => rank x >= rank y)
  (\x, y => if rank x >= rank y then x else y) (\x, y => if rank x <= rank y then x else y)

insert : Ord a => a -> List a -> List a
insert x [] = [x]
insert x (y :: ys) = if x <= y then x :: y :: ys else y :: insert x ys

sort : Ord a => List a -> List a
sort [] = []
sort (x :: xs) = insert x (sort xs)

main : IO ()
main = do
  printLn (the Int 3 == 3, the Int 3 /= 3)
  printLn (the Integer 12345678901234567890 == 12345678901234567890)
  printLn ('a' /= 'b', "idris" == "idris", "idris" == "mlir")
  printLn (the Double 0.5 == 0.5, the Bits8 255 /= 255)
  printLn (() == (), True /= False, (the Int 1, 'x') == (1, 'y'))
  printLn (compare (the Int 1) 2, compare "b" "a", compare 'c' 'c')
  printLn (the Integer 2 < 3, the Double 2.5 > 3.0)
  printLn (the Int64 (-1) <= -1, the Bits8 7 >= 8)
  printLn (max (the Int 4) 9, min "pear" "apple")
  printLn (compare (the Int 1, "b") (1, "a"), compare False True)
  printLn (compareInteger 10 (-10), compareInteger 7 7)
  printLn (map contra [LT, EQ, GT])
  printLn (LT == contra GT, EQ /= EQ)
  printLn (comparing rank Spades Clubs, comparing snd (the Int 1, 'z') (2, 'a'))
  printLn (compare @{Reverse} (the Int 1) 2, the Int 1 < 2)
  printLn (max @{Reverse} (the Int 4) 9, min @{Reverse} 'a' 'z')
  printLn (sort @{Reverse} (the (List Int) [3, 1, 4, 1, 5]))
  printLn ((==) @{suitEq} Hearts Hearts, (/=) @{suitEq} Clubs Spades, (==) @{suitEq} Clubs Spades)
  printLn (compare @{suitOrd} Diamonds Hearts, compare @{suitOrd} Spades Spades, compare @{suitOrd} Spades Clubs)
  printLn ((<) @{suitOrd} Spades Clubs, (>) @{suitOrd} Spades Clubs, (<=) @{suitOrd} Hearts Hearts, (>=) @{suitOrd} Clubs Diamonds)
  putStrLn (showSuit (max @{suitOrd} Clubs Hearts) ++ " " ++ showSuit (min @{suitOrd} Spades Diamonds))
  putStrLn (showSuits (sort @{suitOrd} [Spades, Clubs, Hearts, Diamonds]))
  putStrLn (showSuits (sort @{Reverse @{suitOrd}} [Spades, Clubs, Hearts, Diamonds]))
  printLn (the Double 0.0 == -0.0, the Double (0.0 / 0.0) /= 0.0 / 0.0, compare (the Double (0.0 / 0.0)) 1.0, compare 1.0 (the Double (0.0 / 0.0)))
  printLn (show (max (the Double (0.0 / 0.0)) 1.0), show (max 1.0 (the Double (0.0 / 0.0))), the Double (0.0 / 0.0) <= 0.0 / 0.0)
  printLn (compare "" "a", compare "a" "ab", compare "\233" "z", "" == "")
  printLn (compare (the Bits64 18446744073709551615) 0, compare (the Int (-9223372036854775808)) 9223372036854775807,
           compare (the Integer (-4611686018427387905)) (-4611686018427387904), max (the Int8 (-128)) 127)