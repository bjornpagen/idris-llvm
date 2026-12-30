-- case: no-input		Just 0\n
-- case: three	abc\n	Just 3\n
module Main

-- A scope's types under a binder whose kind its match refines, given as a
-- closure over `Elem`. The kind is erased, and the term written for it
-- calls a definition Idris does not prove ends (`loop`) under one that
-- ignores it (`always`): it reduces where it is checked, but states
-- nothing, so the closure `letTypes` gives is presumed at its kind. The
-- closure applied to `Here` is cast to its type at the kind the term
-- reduces to; a presumption states indices alone, so the closure is cast
-- as it is and what the cast gives is presumed in turn at its own type,
-- never presumed at another closure's. What it gives at `Here`, the
-- length of the line read, prints.
--
-- The self host found it: the frontend's Term.letTypes.

import Prelude
import Data.List.Elem

data Kind = Val | World

data Bind : Kind -> Type where
  Checked : Nat -> Bind Val
  OfWorld : Bind World

Types : List Kind -> Type
Types s = Elem Val s -> Maybe Nat

under : Maybe Nat -> Types s -> Types (Val :: s)
under t sc Here = t
under t sc (There e) = sc e

worldTypes : Types s -> Types (World :: s)
worldTypes sc (There e) = sc e

letTypes : Types s -> Bind k -> Types (k :: s)
letTypes scope (Checked n) = under (Just n) scope
letTypes scope OfWorld = worldTypes scope

covering
loop : Nat -> Kind
loop n = loop (S n)

always : Kind -> Kind
always _ = Val

covering
main : IO ()
main = do
  line <- getLine
  let ty = letTypes {s = []} {k = always (loop 0)} (\_ => Nothing) (Checked (length line))
  printLn (ty Here)
