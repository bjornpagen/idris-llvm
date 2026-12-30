-- expect-stdout: empty\nnon-empty abc\nempty\nnon-empty xy\n
module Main

-- A with-block over a view of strings, whose clause for the empty string
-- writes the literal "" the view's index forces. Coverage finds the
-- literal's other strings under the empty view impossible: the candidate
-- it checks, the empty view at a string it leaves to unification, is the
-- clause's own case once unification puts "" there. Both shapes: the
-- view's argument named, and written as a wildcard.

import Prelude

data StrV : String -> Type where
  Empty : StrV ""
  NonEmpty : (s : String) -> StrV s

strV : (s : String) -> StrV s
strV "" = Empty
strV s = NonEmpty s

total
describe : String -> String
describe s with (strV s)
  describe "" | Empty = "empty"
  describe s | NonEmpty s = "non-empty " ++ s

total
describeWild : String -> String
describeWild s with (strV s)
  describeWild "" | Empty = "empty"
  describeWild s | NonEmpty _ = "non-empty " ++ s

main : IO ()
main = do
  putStrLn (describe "")
  putStrLn (describe "abc")
  putStrLn (describeWild "")
  putStrLn (describeWild "xy")
