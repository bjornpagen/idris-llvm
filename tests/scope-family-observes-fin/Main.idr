-- expect: type
-- message: destination Fin bound
module Main

import Data.Fin

data Plain : List Int -> Type where
  Item : Int -> Plain xs

data Cursor : List Int -> Type where
  At : Fin (S (length xs)) -> Cursor xs

data Tree : (List Int -> Type) -> List Int -> Type where
  Leaf : t xs -> Tree t xs
  Under : (ns : List Int) -> Tree t (ns ++ xs) -> Tree t xs

partial
claim : (xs, ys : List Int) -> xs = ys
claim xs ys = claim xs ys

retag : {0 t : List Int -> Type} -> (xs, ys : List Int) -> Tree t xs -> Tree t ys
retag xs ys tree = replace {p = Tree t} (claim xs ys) tree

main : IO ()
main = do
  x <- ord <$> getChar
  -- A successful specialization for Plain cannot license Cursor's bound.
  let Leaf (Item n) = retag {t = Plain} [x, x] [x] (Leaf (Item x)) | _ => pure ()
  let cursor : Tree Cursor [n, n] = Leaf (At (FS (FS FZ)))
  let Leaf (At i) = retag {t = Cursor} [n, n] [n] cursor | _ => pure ()
  printLn (finToNat i)
