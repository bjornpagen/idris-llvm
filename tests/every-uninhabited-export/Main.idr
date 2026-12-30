-- expect-stdout: 42\nvoid kept out\nTrue\nYes No No Yes\n42\nnothing stuck\nnever refuted\n
module Main

-- Every run-time export of Prelude.Uninhabited (Void, True = False, False = True, Never, Stuck).

import Prelude

spaced : List String -> String
spaced [] = ""
spaced [s] = s
spaced (s :: ss) = s ++ " " ++ spaced ss

data Never : Type where
Uninhabited Never where uninhabited n impossible

record Stuck where
  constructor MkStuck
  stuck : Void

stuckUninhabited : Uninhabited Stuck
stuckUninhabited = MkUninhabited stuck

fromVoid : Either Void Int -> Int
fromVoid (Left v) = absurd v
fromVoid (Right n) = n

viaVoid : Either Void String -> String
viaVoid (Left v) = void v
viaVoid (Right s) = s

viaUninhabited : Either Void Bool -> Bool
viaUninhabited (Left v) = void (uninhabited v)
viaUninhabited (Right b) = b

decBool : (a, b : Bool) -> Dec (a = b)
decBool True True = Yes Refl
decBool False False = Yes Refl
decBool True False = No uninhabited
decBool False True = No absurd

showDec : Dec p -> String
showDec (Yes _) = "Yes"
showDec (No _) = "No"

counted : List (Either Never Int) -> Int
counted [] = 0
counted (Left n :: _) = absurd n
counted (Right k :: rest) = k + counted rest

unstuck : Maybe Stuck -> String
unstuck Nothing = "nothing stuck"
unstuck (Just s) = absurd @{stuckUninhabited} s

refuted : Maybe Never -> String
refuted Nothing = "never refuted"
refuted (Just n) = void (uninhabited n)

main : IO ()
main = do
  printLn (fromVoid (Right 42))
  putStrLn (viaVoid (Right "void kept out"))
  printLn (viaUninhabited (Right True))
  putStrLn (spaced [showDec (decBool a b) | a <- [False, True], b <- [False, True]])
  printLn (counted [Right 1, Right 2, Right 39])
  putStrLn (unstuck Nothing)
  putStrLn (refuted Nothing)