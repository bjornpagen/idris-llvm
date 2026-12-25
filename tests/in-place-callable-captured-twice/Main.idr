-- expect: uniqueness
-- message: a copy may survive
module Main
data Cells = End | Cell Int Cells

bump : (1 xs : Cells) -> Cells
bump End = End
bump (Cell n xs) = Cell (n + 1) (bump xs)

once : (1 f : Int -> Cells) -> Int
once f = case f 1 of
  End => 0
  Cell n _ => n

main : IO ()
main = do
  c <- getChar
  let xs = Cell (ord c) End
      f = \i => if i == 1 then bump xs else End
  printLn (once f)
  printLn (once f)
