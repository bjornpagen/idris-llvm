module Main

-- A function that passes itself a value it builds and a literal: its
-- parameter takes the weaker hold of the two, counted, and the literal, static
-- data, enters it at a hold the parameter admits already. Taking the function
-- up decides its parameter once: only a call that enters a parameter at a
-- hold below its own decides it again, so a hold the parameter admits leaves
-- the decisions done, and the program compiles. The calls are not tail
-- calls, so they stay calls.

import Prelude

f : String -> Nat -> String
f s Z = s
f s (S k) = f (s ++ "x") k ++ f "lit" k

main : IO ()
main = do
  line <- getLine
  putStrLn (f line (cast (length line)))
