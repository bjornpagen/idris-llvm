-- expect: elaboration
-- message: a key needs at least one column
module Main

import Language.Reflection

%language ElabReflection

%macro
firstColumn : List String -> Elab String
firstColumn [] = fail "a key needs at least one column"
firstColumn (name :: _) = pure name

main : IO ()
main = putStrLn (firstColumn [])
