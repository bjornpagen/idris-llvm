-- expect-stdout: checked\n
module Main

import Prelude
import Data.Vect
import Marker
import Contracts
import CaseBlock

-- Coverage of the imported erased proofs needs the determining arguments
-- split before the indices. Here the length fixes the outer constructor
-- before the pair can be checked, but says nothing about the first element.
0 Payload : Vect n Bool -> Type
Payload [] = Nat
Payload (_ :: _) = (Nat, Nat)

firstOf : {n : Nat} -> {0 xs : Vect n Bool} -> Payload xs -> Nat
firstOf {xs = _ :: _} (x, _) = x
firstOf _ = 0

failing "Erased argument"
  firstTrue : {n : Nat} -> {0 xs : Vect n Bool} -> Payload xs -> Nat
  firstTrue {xs = True :: _} (x, _) = x
  firstTrue _ = 0

main : IO ()
main = putStrLn "checked"
