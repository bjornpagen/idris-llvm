-- expect-stdout: 7\n
module Main

-- A selector of type families, matched at each family it is called at:
-- `get` is translated once per family `f`, a type family being keyed
-- statically. At f = Alias, the alternative of SBox, whose constructor
-- fixes f to Box, would take x : Alias [] = Maybe (Box []) apart as a
-- Box; at f = Box, the alternative of SAlias would pass x : Box [] where
-- a Maybe goes. The family's index does not tell Box from Alias, a
-- function, but x's type does: each constructor's equation is false at
-- the other instance, so its alternative does not exist there.

import Prelude

data Box : List () -> Type where
  MkBox : Int -> Box vs

Alias : List () -> Type
Alias vs = Maybe (Box vs)

data Sel : (List () -> Type) -> Type where
  SBox : Sel Box
  SAlias : Sel Alias

get : Sel f -> f [] -> Int
get SBox (MkBox n) = n
get SAlias m = maybe 0 (\(MkBox n) => n) m

main : IO ()
main = printLn (get SBox (MkBox 3) + get SAlias (Just (MkBox 4)))
