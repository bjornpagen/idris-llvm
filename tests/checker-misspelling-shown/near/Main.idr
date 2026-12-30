-- expect-stdout: 5\n
module Main
import Prelude

-- The refused program with the name spelled as defined.

main : IO ()
main = do
  putStrLn (show (the Nat 5))
