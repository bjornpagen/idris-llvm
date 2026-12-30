-- stdin:
-- expect-stdout: 9\n
module Main

-- A partial application given an erased proof its definition reads by
-- nothing (`step n prf`, `step` never reading `prf`), as the frontend's
-- own growth graph passes its local position readers, each closing over
-- an erased proof whose type is the whole site list. The proof is bound
-- as nothing, its type unread, so the only family that type names
-- (`All` of an equation, which no value of the program has) is never
-- registered, and no type is read for a binder that nothing reads.

import Prelude
import Data.List.Quantifiers

step : (n : Nat) -> (0 prf : All (\x => x = x) [n]) -> Nat -> Nat
step n _ x = n + x

shifted : (n : Nat) -> (0 prf : All (\x => x = x) [n]) -> List Nat -> List Nat
shifted n prf xs = map (step n prf) xs

main : IO ()
main = printLn (sum (shifted 1 [Refl] [1, 2, 3]))
