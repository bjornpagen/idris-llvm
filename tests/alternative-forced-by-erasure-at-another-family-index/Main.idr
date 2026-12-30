-- expect-stdout: 7\n
module Main

-- An erased selector of type families, its constructor forced by a
-- runtime tag: `get` is translated once per family `f`, a type family
-- being keyed statically, and its tree takes the erased selector apart by
-- the tag's alternative. At f = Alias, SBox's alternative, whose
-- constructor fixes f to Box, would pass x : Alias [] = Maybe (Box []) to
-- unbox; at f = Box, SAlias's would pass x : Box [] where a Maybe goes.
-- x's type tells the families apart: each constructor's equation is false
-- at the other instance, so no value takes its alternative there.

import Prelude

data Box : List () -> Type where
  MkBox : Int -> Box vs

Alias : List () -> Type
Alias vs = Maybe (Box vs)

data Tag = TB | TA

data Sel : Tag -> (List () -> Type) -> Type where
  SBox : Sel TB Box
  SAlias : Sel TA Alias

unbox : Box [] -> Int
unbox (MkBox n) = n

get : (t : Tag) -> (0 s : Sel t f) -> f [] -> Int
get TB SBox x = unbox x
get TA SAlias m = maybe 0 unbox m

main : IO ()
main = printLn (get TB SBox (MkBox 3) + get TA SAlias (Just (MkBox 4)))
