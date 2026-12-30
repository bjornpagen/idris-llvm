-- stdin: abc\n
-- expect-stdout: abc\n
module Main

import Prelude
import Data.Maybe

-- A family a function is given and hands on, as it was given, to another
-- that applies it to a run-time value: what lands where it was given lands
-- where it is handed on, so a closed lambda stays closed there and its
-- applications are bounded by it.
first : {0 v : Nat -> Type} -> (n : Nat) -> v n -> Maybe (v n)
first n x = Just x

handed : {0 v : Nat -> Type} -> (n : Nat) -> v n -> Maybe (v n)
handed n x = first {v} n x

main : IO ()
main = do
  line <- getLine
  putStrLn (fromMaybe "none" (handed {v = \_ => String} (length line) line))
