-- expect-stdout: pure macro ok\n
module Main

import Prelude
import Language.Reflection

%language ElabReflection
%default total

%macro
runPure : Elab ()
runPure = pure ()

main : IO ()
main = let () = runPure in putStrLn "pure macro ok"
