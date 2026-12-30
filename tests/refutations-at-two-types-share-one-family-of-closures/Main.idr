-- stdin: 2
-- expect-stdout: 1\n
module Main

import Prelude
import Data.Fin
import Decidable.Equality

-- Refutations of equalities on naturals and on finite numbers, which
-- decEq builds by its congruences, are closures of one function type
-- (`x = y -> Void`), so one family declares them all. Each label keeps the
-- formed type its type states (`Fin (S _)`), whose argument stays open:
-- a refutation on naturals is matched against the labels on naturals
-- alone.
refuted : Dec (x = y) -> Nat
refuted (Yes _) = 1
refuted (No contra) = 0

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  let a = refuted (decEq (S n) (S 2))
  let b = refuted (decEq (FS (the (Fin 4) (restrict 3 (cast n)))) (FS 1))
  printLn (a + b)
