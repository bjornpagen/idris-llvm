module Main

-- The partial index has no normal form. It is erased, while the unused
-- ordinary argument must still be evaluated.
partial
spin : Int -> Int
spin n = spin n

data Stamp : Int -> Type where
  Stamped : Stamp i

keep : (t : Type) -> t -> Int -> Int
keep _ _ _ = 7

partial
main : IO ()
main = do
  input <- getLine
  let d = the Int (cast input)
  printLn (keep (Stamp (spin 1)) Stamped (prim__div_Int 12 d))
