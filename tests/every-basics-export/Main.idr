-- expect-stdout: 42\n3\n42\n-3\n2\n2\n3\n5\n7\n11\n(7, 7)\n9\n8\n1\n(False, True)\nTrue\n(False, True)\n((False, (False, (False, True))), (False, (True, (True, True))))\n(False, (True, (True, 1)))\n5\n2\n3\n
module Main

-- Every run-time export of Prelude.Basics, with lazy short-circuiting checked via boom.

import Prelude

inc : Int -> Int
inc x = x + 1

addPair : (Int, Int) -> Int
addPair (a, b) = a + b

snocLength : SnocList Int -> Int
snocLength Lin = 0
snocLength (sx :< _) = 1 + snocLength sx

listLength : List Int -> Int
listLength Nil = 0
listLength (_ :: xs) = 1 + listLength xs

twice : ((Int -> Int) -> Int -> Int) -> Int
twice app = app inc (app inc 1)

partial
boom : Int -> Bool
boom 0 = True

partial
main : IO ()
main = do
  printLn (inc $ 41)
  printLn (twice ($))
  printLn ((inc . inc) 40)
  printLn ((negate .: (+)) 1 2)
  printLn (inc <| 1)
  printLn (1 |> inc)
  printLn (apply inc 2)
  printLn (const (the Int 5) 'x')
  printLn (curry addPair 3 4)
  printLn (uncurry (+) (the Int 5, the Int 6))
  printLn (dup (the Int 7))
  printLn (flip (-) (the Int 1) 10)
  printLn (id (the Int 8))
  printLn (ifThenElse True (the Int 1) 2)
  printLn (intToBool 0, intToBool 3)
  printLn (not False)
  printLn (True && False, False || True)
  printLn ((False && False, False && True, True && False, True && True), (False || False, False || True, True || False, True || True))
  printLn (False && boom 1, True || boom 1, ifThenElse False (boom 1) True, ifThenElse True (the Int 1) (if boom 1 then 2 else 3))
  printLn (on (+) inc 1 2)
  printLn (listLength (1 :: 2 :: Nil))
  printLn (snocLength (Lin :< 1 :< 2 :< 3))