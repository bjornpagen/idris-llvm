module Main

-- The index is erased. The closure only forwards x around the loop,
-- but computing the argument must still divide before entry.
partial
spin : Int -> Int
spin n = spin n

data Stamp : Int -> Type where
  Stamped : Stamp i

go : Nat -> Int -> Int
go Z _ = 7
go (S n) y = (\() => go n y) ()

keep : (t : Type) -> t -> Int -> Int
keep _ _ x = go 2 x

partial
main : IO ()
main = do
  input <- getLine
  let d = the Int (cast input)
  printLn (keep (Stamp (spin 1)) Stamped (prim__div_Int 12 d))
