-- expect-stdout: checked\n
module Main

-- A family whose one field is a proof into a listing of 2^40 zeros, in a
-- module whose definitions are all total, so the type is checked strictly
-- positive: no field names `Inside` but at its own result, and the
-- listing, of naturals, names nothing a type is built of. The check asks
-- only whether the name occurs, so it reads no cell of the listing, and
-- the type is checked in time and memory independent of the listing's
-- length.

import Prelude
import Data.List
import Data.List.Elem

%default total

data Inside : Nat -> Type where
  MkInside : Elem x (replicate 1099511627776 0) -> Inside x

-- The suspended listing shares the environment containing Captured,
-- but reads no slot from it. Forcing the tail would enumerate all cells.
listing : Type -> Type
listing _ = Elem Z (replicate 1099511627776 Z)

data Captured : Type where
  MkCaptured : listing Captured -> Captured

-- The middle slot is read under one binder. Choosing either neighbor
-- would lose the negative occurrence.
through : Type -> Type -> Type -> Type
through _ a _ = (Nat -> a) -> Nat

failing "not strictly positive"
  data Bad : Type where
    MkBad : through Nat Bad Nat -> Bad

main : IO ()
main = putStrLn "checked"
