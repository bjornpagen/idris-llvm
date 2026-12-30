-- case: blue	other\n	2\n
-- case: green	g\n	1\n
-- case: red	r\n	0\n
module Main

-- `complete`'s type is indexed by the record's earlier field `every`,
-- through `forget`: the field's type is a function family at an index
-- computed from another field, and the closure written for it, made a sum
-- by idr-defunctionalize, fills it. Each colour's position in `every` is
-- read off the proof the closure gives.
--
-- The self host found it: every `Closed` of the dialect's specification
-- (compiler/spec, Spec/Core/Enums.idr) was refused at its construction,
-- the closure's index unknown where the field's was a stuck application.

import Prelude
import Data.List
import Data.List.Elem
import Data.List1

data Color = Red | Green | Blue

record Closed (a : Type) where
  constructor MkClosed
  every : List1 a
  complete : (x : a) -> Elem x (forget every)

colors : Closed Color
colors = MkClosed
  { every = Red ::: [Green, Blue]
  , complete = \case
      Red => Here
      Green => There Here
      Blue => There (There Here)
  }

position : Elem x xs -> Nat
position Here = 0
position (There e) = S (position e)

main : IO ()
main = do
  input <- getLine
  let c = case input of
            "r" => Red
            "g" => Green
            _ => Blue
  printLn (position (colors.complete c))
