-- stdin: abc\n
-- expect-stdout: True\n
module Main

import Data.List

-- A scope may change under a branch, but this leaf stores only its value.
data Payload : List Int -> Type where
  Item : Int -> Payload xs

mutual
  data Tree : (List Int -> Type) -> List Int -> Type where
    Leaf : t xs -> Tree t xs
    Branch : List (Arm t xs) -> Tree t xs

  data Arm : (List Int -> Type) -> List Int -> Type where
    Under : (ns : List Int) -> Tree t (ns ++ xs) -> Arm t xs

regroup : (xs, ys, zs : List Int) ->
          Tree Payload (xs ++ (ys ++ zs)) -> Tree Payload ((xs ++ ys) ++ zs)
regroup xs ys zs tree = replace {p = Tree Payload} (appendAssociative xs ys zs) tree

preserves : (List Int, List Int, List Int) -> Bool
preserves (xs, ys, zs) =
  let n : Int = cast (length ys) in
  case regroup xs ys zs (Branch [Under xs (Leaf (Item n)), Under zs (Leaf (Item (n + 1)))]) of
    Branch [Under left (Leaf (Item a)), Under right (Leaf (Item b))] =>
      left == xs && right == zs && a == n && b == n + 1
    _ => False

main : IO ()
main = do
  input <- getLine
  let rows = [[], [0], map ord (unpack input)]
  printLn (all preserves [(x, y, z) | x <- rows, y <- rows, z <- rows])
