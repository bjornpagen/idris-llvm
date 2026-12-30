-- case: differ	b	differ\ndiffer\n
-- case: same	a	same\nsame\n
module Main

-- Equality decided at `Fin 18446744073709551616`, base's `DecEq (Fin n)`
-- at a bound of 2^64, and at `Int`, in one program: the checker builds the
-- case trees of that implementation's clauses with the bound a closed
-- natural of 2^64 among their patterns, which a pattern holds by its
-- count.

import Prelude
import Data.Fin
import Decidable.Equality

Address : Type
Address = Fin 18446744073709551616

data Heading = HeadedBy Address | Headless

sameHeading : (x, y : Heading) -> Dec (x = y)
sameHeading Headless Headless = Yes Refl
sameHeading (HeadedBy a) (HeadedBy b) = case decEq a b of
  Yes Refl => Yes Refl
  No ne => No (\Refl => ne Refl)
sameHeading Headless (HeadedBy _) = No (\case Refl impossible)
sameHeading (HeadedBy _) Headless = No (\case Refl impossible)

sameCount : (x, y : Int) -> Dec (x = y)
sameCount = decEq

verdict : Dec p -> String
verdict (Yes _) = "same"
verdict (No _) = "differ"

main : IO ()
main = do
  c <- getChar
  let a = the Address (if c == 'a' then 1 else 2)
  putStrLn (verdict (sameHeading (HeadedBy a) (HeadedBy 1)))
  putStrLn (verdict (sameCount (cast (ord c)) 97))
