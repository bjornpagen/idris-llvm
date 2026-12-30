-- stdin:
-- expect-stdout: 1\n
module Main

-- An interface whose methods Idris erases, as the frontend's own `Finite`
-- is, and an implementation whose erased `complete` has a type naming a
-- list of 2^64 headings: one for each address below a capacity doubled 64
-- times. What Idris erased is no value of the module, so the frontend
-- normalises no erased definition's type; the normal form of this one
-- would unfold the list, and the compile would never end.

import Prelude
import Data.Fin
import Data.List.Elem

capacity : Nat -> Nat
capacity Z = 1
capacity (S d) = 2 * capacity d

Address : Type
Address = Fin (capacity 64)

interface Finite a where
  0 values : List a
  0 complete : (x : a) -> Elem x values

allBelow : (n : Nat) -> List (Fin n)
allBelow Z = []
allBelow (S n) = FZ :: map FS (allBelow n)

0 below : (i : Fin n) -> Elem i (allBelow n)
below FZ = Here
below (FS i) = There (elemMap FS (below i))

{n : Nat} -> Finite (Fin n) where
  values = allBelow n
  complete = below

data Heading = Headless | HeadedBy Address

Finite Heading where
  values = Headless :: map HeadedBy (values {a = Address})
  complete Headless = Here
  complete (HeadedBy a) = There (elemMap HeadedBy (complete a))

-- A heading as it is, with the erased proof that it is listed.
listed : Finite a => (x : a) -> (0 _ : Elem x Main.values) -> a
listed x _ = x

number : Heading -> Nat
number Headless = 0
number (HeadedBy a) = S (finToNat a)

main : IO ()
main = printLn (number (listed (HeadedBy FZ) (complete (HeadedBy FZ))))
