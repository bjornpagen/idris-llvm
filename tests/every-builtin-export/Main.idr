-- expect-stdout: (1, "one")\n(2, "three")\n('f', 4)\nTrue\n(7, "seven")\n(7, "seven")\n11\n(8, "eight")\n42\n'c'\n2.5\n"literal"\n9\n19\n10\n
module Main

-- Every run-time export of Builtin (pairs, dependent pairs, Unit, laziness, literal defaults, transport).

import Prelude

data Box : Nat -> Type where
  MkBox : Int -> Box n

unbox : Box n -> Int
unbox (MkBox x) = x

rewriteBox : (0 prf : x = y) -> Box y -> Box x
rewriteBox prf b = rewrite prf in b

rewriteBox' : (0 prf : x = y) -> (1 _ : Box y) -> Box x
rewriteBox' prf = rewrite__impl Box prf

transport : (0 prf : a = b) -> (1 _ : a) -> b
transport prf = replace {p = id} prf

sumLPair : LPair Int Int -> Int
sumLPair (a # b) = a + b

resValue : Res Int (const String) -> (Int, String)
resValue (n # s) = (n, s)

dependent : DPair Int (const String)
dependent = MkDPair 7 "seven"

lazyInt : Lazy Int
lazyInt = delay (6 * 7)

main : IO ()
main = do
  printLn (MkPair (the Int 1) "one")
  printLn (fst (the (Int, String) (2, "two")), snd (the (Int, String) (3, "three")))
  printLn (swap (the (Int, Char) (4, 'f')))
  printLn (MkUnit == ())
  printLn (fst dependent, snd dependent)
  printLn (dependent .fst, dependent .snd)
  printLn (sumLPair (5 # 6))
  printLn (resValue (8 # "eight"))
  printLn (force lazyInt)
  printLn (the Char (fromChar @{defaultChar} 'c'))
  printLn (the Double (fromDouble @{defaultDouble} 2.5))
  printLn (the String (fromString @{defaultString} "literal"))
  printLn (unbox (rewriteBox (the (3 = 3) Refl) (MkBox 9)))
  printLn (unbox (rewriteBox' (the (4 = 4) Refl) (MkBox 19)))
  printLn (transport (the (Int = Int) Refl) 10)