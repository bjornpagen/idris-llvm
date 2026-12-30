-- stdin:
-- expect-stdout: same\ndiffer\n
module Main

import Prelude
import Decidable.Equality

-- Nat's decEq rebuilds its proof with `cong S`, whose function is a
-- quantity-0 argument: a ghost of a function type. What Idris erased is no
-- value of the module, so it reaches no closure past the higher stage,
-- and each decision prints.
--
-- The self compile found it: every decEq on a natural.
main : IO ()
main = do
  case decEq (the Nat 3) 3 of
    Yes _ => putStrLn "same"
    No _ => putStrLn "differ"
  case decEq (the Nat 3) 4 of
    Yes _ => putStrLn "same"
    No _ => putStrLn "differ"
